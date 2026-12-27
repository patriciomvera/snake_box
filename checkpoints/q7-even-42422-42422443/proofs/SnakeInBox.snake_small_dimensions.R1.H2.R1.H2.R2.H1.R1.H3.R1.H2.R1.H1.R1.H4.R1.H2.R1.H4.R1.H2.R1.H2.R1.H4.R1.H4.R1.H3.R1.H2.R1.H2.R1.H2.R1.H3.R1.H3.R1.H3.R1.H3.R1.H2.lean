import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s25361 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135014318145765392) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 6862945485923151052828) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704738771141) (lf 111063492804644) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295481) (lf 882803388063301668) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 92368641532038) (lf 1008901984982138926) (lf 92368641532038) (lf 92368641532038)) (node (lf 532521) (lf 927833889731887144) (lf 532521) (lf 532521)) (node (lf 121510733455517) (lf 1062957277017636932) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056415) (lf 972886383109128242) (lf 2056415) (lf 2056415))) (node (node (lf 14161436819) (lf 119859854573658) (lf 14161436819) (lf 14161436819)) (node (lf 1532061) (lf 954868681635692608) (lf 1532061) (lf 1532061)) (node (lf 6778560549) (lf 8707610875103090622472) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 9003056064037875679324) (lf 3309863) (lf 3309863))) (node (node (lf 8117288054694580748428) (lf 1116971880479064080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906463885) (lf 990896930509520904) (lf 15906463885) (lf 15906463885)) (node (lf 16040714415) (lf 891789696731381772) (lf 16040714415) (lf 16040714415)) (lf 3539297))) (node (node (node (lf 1597579) (lf 13087146008) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 819740901605031964) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311441748119) (lf 122606687027238) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315284696) (lf 945864778902454308) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1155085) (lf 1008913531129298998) (lf 1155085) (lf 1155085)) (node (lf 16308986035) (lf 8043645202929371578414) (lf 16308986035) (lf 16308986035)) (node (lf 794719) (lf 122610043732050) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 129756868476984) (lf 8657838145) (lf 8657838145))) (node (node (lf 1677910035) (lf 864770297587499024) (lf 1677910035) (lf 1677910035)) (node (lf 1564847) (lf 8265123242996786741326) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 8117450172732132589576) (lf 15638257863) (lf 15638257863)) (lf 3391803)) (node (node (lf 1826967) (lf 837761893560287256) (lf 1826967) (lf 1826967)) (node (lf 8781650092016033906830) (lf 882810539720867852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 1062968268711362572) (lf 16443662547) (lf 16443662547)) (lf 3277173))) (node (node (node (lf 10000343173) (lf 1008913529384468508) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 8265123215508996046876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1117015867454570708) (lf 1062972119015325738) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16846119099) (lf 1062970465587003428) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956875) (lf 963877535526600768) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 9150422830154240180278) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272225) (lf 1062972122370768988) (lf 15101272225) (lf 15101272225)) (node (lf 3350935) (lf 8560280149878373056580) (lf 3350935) (lf 3350935))) (node (node (lf 10330428900450345598996) (lf 7084333429808762830864) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15369674949) (lf 1008923971792142422) (lf 15369674949) (lf 15369674949)) (node (lf 136904835915945) (lf 1062968268442927112) (lf 136904835915945) (lf 136904835915945)) (lf 3424585)) (node (node (lf 12953329821) (lf 100063074762776) (lf 12953329821) (lf 12953329821)) (node (lf 133605361361107) (lf 122605478903828) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114419) (lf 945837291111645204) (lf 16712114419) (lf 16712114419)) (lf 3539325))) (node (node (node (lf 11208351879) (lf 1116999921246863400) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 8264961092519480180776) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555817045) (lf 115461539381304) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549869) (lf 1062942977796014122) (lf 16980549869) (lf 16980549869))) (node (node (lf 10805715081) (lf 113262784806990) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023577) (lf 9298276005921082507318) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 7748299118475156291592) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 8117513259410799607882) (lf 3375389) (lf 3375389))) (node (node (lf 14698373275) (lf 8265006115321614434320) (lf 14698373275) (lf 14698373275)) (node (lf 180326886850568) (lf 1004384089891045384) (lf 180326886850568) (lf 180326886850568)) (node (lf 16040943787) (lf 1044912086343516172) (lf 16040943787) (lf 16040943787)) (lf 3408215)) (node (node (lf 88859811120682653817520134) (lf 981901273039798296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158293) (lf 1044957719029415956) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 1098997066267262996) (lf 8121147507) (lf 8121147507)) (lf 878297594512916496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214061027352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 8264898035527627112476) (lf 31338833174537) (lf 31338833174537)) (node (lf 134704470204565) (lf 14497079332) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164280) (lf 107756703383588) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5033271307) (lf 1116988376039227438) (lf 5033271307) (lf 5033271307)) (node (lf 925761) (lf 1008898683024703528) (lf 925761) (lf 925761)) (node (lf 15101305045) (lf 1004418178912763974) (lf 15101305045) (lf 15101305045)) (node (lf 1958111) (lf 118760409694264) (lf 1958111) (lf 1958111))) (node (node (lf 46731190542357) (lf 123156241973344) (lf 46731190542357) (lf 46731190542357)) (node (lf 2072769) (lf 963875880890449984) (lf 2072769) (lf 2072769)) (node (lf 16443613413) (lf 8117333079141820743688) (lf 16443613413) (lf 16443613413)) (lf 3162419)) (node (node (lf 188431) (lf 819740897712504856) (lf 188431) (lf 188431)) (node (lf 1941725) (lf 1098983321566609416) (lf 1941725) (lf 1941725)) (node (lf 8657969257) (lf 972885281047347212) (lf 8657969257) (lf 8657969257)) (lf 3309923))) (node (node (node (lf 1089541) (lf 783715955829489692) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 8265006121918684200988) (lf 127554691580040) (lf 127554691580040)) (node (lf 135804116164759) (lf 122610043371558) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 1062958370958917668) (lf 2056315) (lf 2056315))) (node (node (lf 9887580933094851559428) (lf 878307492936286266) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 9298023799943902789678) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843423) (lf 1044957723190165586) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 7453376426261984362564) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838659603) (lf 6420169578360718196752) (lf 5838659603) (lf 5838659603)) (node (lf 140750441922720) (lf 1117005965339525198) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781959) (lf 7453376393276635529224) (lf 16577781959) (lf 16577781959)) (lf 3350935)) (node (node (lf 1318945) (lf 92366493253656) (lf 1318945) (lf 1318945)) (node (lf 1843345) (lf 1004413776973873164) (lf 1843345) (lf 1843345)) (node (lf 16309182643) (lf 9003056020057410568204) (lf 16309182643) (lf 16309182643)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 878297596123529256) (lf 13221666949) (lf 13221666949)) (node (lf 2885984269) (lf 1008892085954936860) (lf 2885984269) (lf 2885984269)) (node (lf 51133398278219) (lf 945860937054306354) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 972870989140803622) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11745222795) (lf 105564055928896) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974220161190) (lf 7896071254737473241142) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942183) (lf 1099005860212703295) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 8117477228414757322822) (lf 3326221) (lf 3326221))) (node (node (lf 3959660571) (lf 9297942718657935556624) (lf 3959660571) (lf 3959660571)) (node (lf 5839118407) (lf 9298167939321234718810) (lf 5839118407) (lf 5839118407)) (node (lf 128108541542568) (lf 8707908112678497615880) (lf 128108541542568) (lf 128108541542568)) (lf 3260747)) (node (node (lf 15101075617) (lf 1008908577555300376) (lf 15101075617) (lf 15101075617)) (node (lf 133605092909203) (lf 122605479067668) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 7748515297854340235284) (lf 139104933028069) (lf 139104933028069)) (lf 3441023))) (node (node (node (lf 13356032135) (lf 837765199141748782) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260750) (lf 7084387486198430908456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 127556167467064) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 8707746001783609655338) (lf 1056891) (lf 1056891))) (node (node (lf 3422724115) (lf 981901280086278228) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 8043735281518988918842) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 747672307484622856) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 9003074068540780544074) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 927820695592353808) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081278475) (lf 1004396184519131144) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533805) (lf 8707610877302113878028) (lf 8389533805) (lf 8389533805)) (lf 3359067)) (node (node (lf 127005875314855) (lf 1008926169741606936) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135043605) (lf 105014500835364) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 91263223513124) (lf 7986667575) (lf 7986667575)) (lf 864780748316999696)))) (node (node (node (node (lf 1335429) (lf 107215269134360) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 7084333436405832597532) (lf 2751766537) (lf 2751766537)) (node (lf 9002984002601856041108) (lf 127556167467044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775554777) (lf 129749620293668) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5033517067) (lf 878304194132918326) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835161132302352) (lf 1134999473396514856) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 15101304989) (lf 1062972120894373958) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 909835981346619448) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182981046451145187332) (lf 1135030264486920288) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1564735) (lf 9150566950839874437184) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 882780298319167496) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 1319055) (lf 954848888546885656) (lf 1319055) (lf 1319055)) (node (lf 15906611341) (lf 105012755988492) (lf 15906611341) (lf 15906611341)) (node (lf 8255348851) (lf 9002893890470824935436) (lf 8255348851) (lf 8255348851)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 878304192388087836) (lf 4630585349) (lf 4630585349)) (node (lf 3959808043) (lf 9298086840443081441308) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061472918) (lf 1004410480452206634) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 990907372917112868) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537246853) (lf 963877535123947578) (lf 10537246853) (lf 10537246853)) (node (lf 16443138197) (lf 1008901981559586862) (lf 16443138197) (lf 16443138197)) (node (lf 1843297) (lf 122610312216668) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8560181070686570725444) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 6420223621556246741008) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 9150566961834990714964) (lf 614467) (lf 614467)) (node (lf 7584161895) (lf 8707754990291166740488) (lf 7584161895) (lf 7584161895)) (lf 3506497)) (node (node (lf 6509830173) (lf 837765192095219736) (lf 6509830173) (lf 6509830173)) (node (lf 63228026216531) (lf 122610043158540) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867109) (lf 945837291111481364) (lf 68727597867109) (lf 68727597867109)) (lf 3539321))) (node (node (node (lf 2617319431) (lf 878307491728326696) (lf 2617319431) (lf 2617319431)) (node (lf 892965) (lf 9298275991627431346204) (lf 892965) (lf 892965)) (node (lf 104576584825608357357895706) (lf 1044957721042681906) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619436) (lf 972885282792177702) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1140957193) (lf 1116999922857476160) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558569) (lf 9298023804341949300790) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 630578717038575624) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 8560235114981610897478) (lf 3277077) (lf 3277077))) (node (node (lf 6107389979) (lf 9150404794865009737744) (lf 6107389979) (lf 6107389979)) (node (lf 963883583311200390) (lf 9298276029010826690656) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 765688905285795852) (lf 1925227) (lf 1925227)) (lf 3457359)) (node (node (lf 1368227) (lf 927847081589604376) (lf 1368227) (lf 1368227)) (node (lf 8929206032956583854226) (lf 1004411578487455764) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114405) (lf 9002893894868871446548) (lf 16712114405) (lf 16712114405)) (lf 107214597963811))) (node (node (node (lf 2751668233) (lf 927837191689322542) (lf 2751668233) (lf 2751668233)) (node (lf 532527) (lf 7600923341861002149928) (lf 532527) (lf 532527)) (node (lf 68725987057693) (lf 134155384815672) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 8707755008982864412714) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10134659219) (lf 1135023667417153620) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 9150593969139103825978) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852597349) (lf 891787497707962376) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 9003002015344788996178) (lf 3178789) (lf 3178789))) (node (node (lf 10478164982626875817996) (lf 954842293356625936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478159274122) (lf 882810539452432392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 972870987395973132) (lf 1957999) (lf 1957999)) (lf 3539291)) (node (node (lf 8486322024707362447522) (lf 123152819290136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134704738771155) (lf 105015306240036) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130743) (lf 93462246801444) (lf 16712130743) (lf 16712130743)) (lf 954870333050617872)))) (node (node (node (node (lf 1335431) (lf 117660831105048) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 7084369465202851627036) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248672326) (lf 134153237332004) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641238745) (lf 990899676335603748) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11476787339) (lf 954863187500105782) (lf 11476787339) (lf 11476787339)) (node (lf 12550856883) (lf 7084387489496965791790) (lf 12550856883) (lf 12550856883)) (node (lf 139103053717661) (lf 1044957722653294666) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 118761349333048) (lf 8658034801) (lf 8658034801))) (node (node (lf 14295474325) (lf 1135043458626453624) (lf 14295474325) (lf 14295474325)) (node (lf 516143) (lf 1116998268758130752) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1044909887320424456) (lf 7047274535) (lf 7047274535)) (lf 3178809)) (node (node (lf 1269903) (lf 1116978477548142616) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 860280996711710732) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332403) (lf 8707754992490189996044) (lf 8255332403) (lf 8255332403)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 954870333855924252) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 9150539909450900865052) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 136904298930391) (lf 122610043404330) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315739) (lf 127557845188644) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301739535) (lf 1116999922454822970) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 9298276001523035996206) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 134154915668084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 8117513256112264724548) (lf 3285391) (lf 3285391))) (node (node (lf 31337759301653) (lf 756683909751963664) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 9298167936022699835476) (lf 1663171) (lf 1663171)) (node (lf 8121098345) (lf 8117513223126915891208) (lf 8121098345) (lf 8121098345)) (lf 3260741)) (node (node (lf 4362346513) (lf 1135002771930857496) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020455122562727954) (lf 1062972117002059788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798484) (lf 972868788909555732) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3391869))) (node (node (node (lf 9597689991) (lf 963862690173468712) (lf 9597689991) (lf 9597689991)) (node (lf 3154468903) (lf 783718701655769128) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029675162) (lf 122608700391480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 1098997067475222566) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731956873) (lf 963883583041880142) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136297) (lf 1008906379606097974) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925351) (lf 972854494452875272) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 8560280150977884684358) (lf 3424537) (lf 3424537))) (node (node (lf 12550627475) (lf 7600923328666862616592) (lf 12550627475) (lf 12550627475)) (node (lf 7047012421) (lf 127558314950719) (lf 7047012421) (lf 7047012421)) (node (lf 16040960235) (lf 909804095509135372) (lf 16040960235) (lf 16040960235)) (lf 3277139)) (node (node (lf 1368103) (lf 105560632983576) (lf 1368103) (lf 1368103)) (node (lf 64327672045651) (lf 118760074805268) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549845) (lf 972892978165727252) (lf 16980549845) (lf 16980549845)) (lf 878287698908119056))) (node (node (node (lf 756683911430455428) (lf 963865988708352046) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583686697) (lf 8265006128515753967656) (lf 7583686697) (lf 7583686697)) (node (lf 139103322218715) (lf 122610043617348) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 1062968270724628522) (lf 2105567) (lf 2105567))) (node (node (lf 12013723795) (lf 117660831318102) (lf 12013723795) (lf 12013723795)) (node (lf 16845856939) (lf 927847083871420480) (lf 16845856939) (lf 16845856939)) (node (lf 7315693637) (lf 1062924286098178056) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 1062977069904658536) (lf 3326245) (lf 3326245))) (node (node (lf 10805813389) (lf 981863891120898064) (lf 10805813389) (lf 10805813389)) (node (lf 1663117) (lf 945860934235734024) (lf 1663117) (lf 1663117)) (node (lf 7449927759) (lf 9002776796880513089548) (lf 7449927759) (lf 7449927759)) (lf 3440993)) (node (node (lf 1384489) (lf 138546787516440) (lf 1384489) (lf 1384489)) (node (lf 117112149942421) (lf 107764957872164) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 990885382684229668) (lf 16577781943) (lf 16577781943)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 155655) (lf 107212852920344) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 7084306414808068325404) (lf 3825541159) (lf 3825541159)) (node (lf 119311307415701) (lf 122609103093796) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306077753) (lf 891810587452260388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 92368641532036) (lf 1008913530592428078) (lf 92368641532036) (lf 92368641532036)) (node (lf 335889) (lf 963862686750916648) (lf 335889) (lf 335889)) (node (lf 16980353243) (lf 1062972120760156228) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 1062968271261499442) (lf 2056383) (lf 2056383))) (node (node (lf 7748434236364146507923) (lf 1117012562409111587) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2072763) (lf 9150539929242110165056) (lf 2072763) (lf 2072763)) (node (lf 15906709733) (lf 7231889363602151653384) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 9003074078436385194076) (lf 3326247) (lf 3326247))) (node (node (lf 270359) (lf 1134986279256981520) (lf 270359) (lf 270359)) (node (lf 1810629) (lf 1044940126038065160) (lf 1810629) (lf 1810629)) (node (lf 1076488969238724782) (lf 1044912086343680012) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3162467))) (node (node (node (lf 1335443) (lf 136352529055768) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 9297978754052024352796) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804250415303) (lf 1004410480183771174) (lf 135804250415303) (lf 135804250415303)) (node (lf 1121531563521933528) (lf 118760543928356) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1140957189) (lf 107214598438966) (lf 1140957189) (lf 1140957189)) (node (lf 16308920467) (lf 8265006131814288850990) (lf 16308920467) (lf 16308920467)) (node (lf 778331) (lf 990907379560972370) (lf 778331) (lf 778331)) (node (lf 17249050873) (lf 134154915053624) (lf 17249050873) (lf 17249050873))) (node (node (lf 1677910023) (lf 79172353589264) (lf 1677910023) (lf 1677910023)) (node (lf 1581121) (lf 9298140911126400680014) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 8560172030501967134728) (lf 15638257831) (lf 15638257831)) (lf 3440955)) (node (node (lf 1564815) (lf 864783491727163416) (lf 1564815) (lf 1564815)) (node (lf 1843407) (lf 1004410478438940684) (lf 1843407) (lf 1843407)) (node (lf 16443662515) (lf 8560280119092047478796) (lf 16443662515) (lf 16443662515)) (lf 3309941))) (node (node (node (lf 13221568645) (lf 107212853608476) (lf 13221568645) (lf 13221568645)) (node (lf 352293) (lf 981870488190664732) (lf 352293) (lf 352293)) (node (lf 136354006221012) (lf 122607492333618) (lf 136354006221012) (lf 136354006221012)) (node (lf 9298289549712696230074) (lf 1062977062656868388) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956871) (lf 981891934036115520) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 9297996782744185028662) (lf 135801968418983) (lf 135801968418983)) (node (lf 9445746397716005191840) (lf 1098999263142838335) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260681) (lf 9003002007648207601732) (lf 3260681) (lf 3260681))) (node (node (lf 10330428900450345598984) (lf 8264925050528321617936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 14295801989) (lf 1117010363386036310) (lf 14295801989) (lf 14295801989)) (node (lf 136904835899561) (lf 1098997065461956616) (lf 136904835899561) (lf 136904835899561)) (lf 3457353)) (node (node (lf 15100813469) (lf 1116992771199516696) (lf 15100813469) (lf 15100813469)) (node (lf 120410819158163) (lf 1004393986301149204) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 118757188370452) (lf 139104664576213) (lf 139104664576213)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 1135014319756378152) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 819747498674798632) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057755) (lf 122609640030264) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549853) (lf 7305793452179133595690) (lf 16980549853) (lf 16980549853))) (node (node (lf 720655664502898824) (lf 1117005970372755534) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279021593) (lf 8265006138411358617658) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 972858892499451912) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 1098997069891141706) (lf 3391773) (lf 3391773))) (node (node (lf 8043618171440365453450) (lf 864770300809052176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 180326886834184) (lf 105012487553032) (lf 180326886834184) (lf 180326886834184)) (node (lf 16846250155) (lf 1062926485121433612) (lf 16846250155) (lf 16846250155)) (lf 3424599)) (node (node (lf 100617059377319) (lf 1008922871206674456) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045637) (lf 1062972117538930708) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 8560280123490093989908) (lf 8121147495) (lf 8121147495)) (lf 819744752043212816)))) (node (node (node (node (lf 1106053) (lf 107214597963800) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 756690506821730332) (lf 57728185999399) (lf 57728185999399)) (node (lf 9003002018649834406084) (lf 14967046180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710259417144) (lf 108856349229092) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2885804043) (lf 1116999921649516590) (lf 2885804043) (lf 2885804043)) (node (lf 925713) (lf 9150593959243499175976) (lf 925713) (lf 925713)) (node (lf 139103322218709) (lf 122610043633734) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958079) (lf 990899676335603768) (lf 1958079) (lf 1958079))) (node (node (lf 10182981046451145187346) (lf 123158389456992) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16980123805) (lf 9150548936441364922432) (lf 16980123805) (lf 16980123805)) (node (lf 15906676933) (lf 8560054936911655288840) (lf 15906676933) (lf 15906676933)) (lf 3195187)) (node (node (lf 86441664369572614215221262) (lf 837755296490422296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1810573) (lf 1099000913752653832) (lf 1810573) (lf 1810573)) (node (lf 13577380161132323242088) (lf 8117450174931155845132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342691))) (node (node (node (lf 872488965) (lf 878297595318222876) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 864776897878818844) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061571270) (lf 1062954526560845862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 1098987168514752548) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940491) (lf 927843788759089210) (lf 9731940491) (lf 9731940491)) (node (lf 8929061901273685835922) (lf 8043735274921919152174) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 1062972121699680338) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 7748524331441874059332) (lf 17249018049) (lf 17249018049))) (node (node (lf 5838921751) (lf 7084252365015470014480) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 8043744303011894837332) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 7748524298456525225992) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 2214830105) (lf 1116985074618007576) (lf 2214830105) (lf 2214830105)) (node (lf 15034073232) (lf 945860934504169484) (lf 15034073232) (lf 15034073232)) (node (lf 9224480056519836713138) (lf 9003074034455920082956) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3424633))) (node (node (node (lf 882786900221427845) (lf 819747502097350696) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7315218469) (lf 9150593952646429409308) (lf 7315218469) (lf 7315218469)) (node (lf 67626206978123) (lf 1004418177570586674) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558109) (lf 882796790993584166) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 11745222791) (lf 105560633008192) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161174) (lf 8265006136212335362102) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942187) (lf 1099005865245966440) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 8560199086184591867974) (lf 3408145) (lf 3408145))) (node (node (lf 6107144219) (lf 7084369458605781860368) (lf 6107144219) (lf 6107144219)) (node (lf 5302181895) (lf 9298276025712291807322) (lf 5302181895) (lf 5302181895)) (node (lf 1117020816129425576) (lf 666609713080860684) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293515)) (node (node (lf 303139) (lf 102262098051096) (lf 303139) (lf 303139)) (node (lf 8929206034056162730178) (lf 882810540257738772) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 972885281584218132) (lf 139104933028053) (lf 139104933028053)) (lf 3506559))) (node (node (node (lf 1122313) (lf 878304193596047406) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 8264979106917989695528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 127558314950712) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 9002893906963499352106) (lf 1056887) (lf 1056887))) (node (node (lf 5570207763) (lf 1008922877850550356) (lf 5570207763) (lf 5570207763)) (node (lf 11584834533905444192282) (lf 8265123232001670463546) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1597603) (lf 765686706262540296) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 1044953874899468370) (lf 3440927) (lf 3440927))) (node (node (lf 10477894764999764770828) (lf 9150512881256066826256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12175328519691862294538) (lf 1004400582565707784) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 765688906225369100) (lf 16980484331) (lf 16980484331)) (lf 3391835)) (node (node (lf 100617059360903) (lf 119854284357656) (lf 100617059360903) (lf 100617059360903)) (node (lf 12544308438262509879316) (lf 122606686879780) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130803) (lf 118758396182564) (lf 16712130803) (lf 16712130803)) (lf 878307490117713936)))) (node (node (node (node (lf 1597573) (lf 113262784528408) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 783712104586002460) (lf 7046766629) (lf 7046766629)) (node (lf 9003002017000365523092) (lf 127558314950692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775456473) (lf 891820483057057828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9597722763) (lf 878307492667850806) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9298275998224501112872) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 1098987173548294214) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 945864778902454328) (lf 8658067569) (lf 8658067569))) (node (node (lf 117108525670547) (lf 136350381572208) (lf 117108525670547) (lf 117108525670547)) (node (lf 532543) (lf 1008911877164236864) (lf 532543) (lf 532543)) (node (lf 7449944167) (lf 891787497708126216) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 1564833) (lf 981870486713761816) (lf 1564833) (lf 1564833)) (node (lf 1062970471896088716) (lf 122604942032908) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679251) (lf 7748524300655548481548) (lf 7852679251) (lf 7852679251)) (lf 3375473))) (node (node (node (lf 1409392645) (lf 878307490923020316) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 8043735265026314502172) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798001593970114710) (lf 891817740988891178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 1044950569250865188) (lf 16980599019) (lf 16980599019))) (node (node (lf 702640716170477700) (lf 981891933633462330) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2007189) (lf 9150593962542034059310) (lf 2007189) (lf 2007189)) (node (lf 1585337444088922204) (lf 127558315868264) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3195139) (lf 8707755023276515573828) (lf 3195139) (lf 3195139))) (node (node (lf 14429642887) (lf 6862945479326081286160) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 9298140914424935563348) (lf 680003) (lf 680003)) (node (lf 8121032807) (lf 972888579313844232) (lf 8121032807) (lf 8121032807)) (lf 3522881)) (node (node (lf 2214797329) (lf 864786790262095896) (lf 2214797329) (lf 2214797329)) (node (lf 63228026183699) (lf 990896930777956364) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867093) (lf 118757188206612) (lf 68727597867093) (lf 68727597867093)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 927833893154439208) (lf 4764803079) (lf 4764803079)) (node (lf 892941) (lf 6715398561528040243240) (lf 892941) (lf 892941)) (node (lf 121510733439131) (lf 1062972119552196658) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619420) (lf 8707745999584586399782) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10035172900632860393480) (lf 1135014321366990912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 9298086854736732602422) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 6272523563778688778248) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 1044953874094161990) (lf 3293461) (lf 3293461))) (node (node (lf 10537361555) (lf 7084387473004291375120) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 1135043453861691504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742795) (lf 76969572335628) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 1400995) (lf 963875879145439256) (lf 1400995) (lf 1400995)) (node (lf 8929206034056095482002) (lf 1004413777510744084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114389) (lf 7748524305053594992660) (lf 16712114389) (lf 16712114389)) (lf 107215269134371))) (node (node (node (lf 79790579942186610048679940) (lf 927848737299611694) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 385041) (lf 7822284270745919422504) (lf 385041) (lf 385041)) (node (lf 68725718556701) (lf 1004411581708681284) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 972892979642122282) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 981902379597906006) (lf 10403094675) (lf 10403094675)) (node (lf 12550824107) (lf 1116994970223247418) (lf 12550824107) (lf 12550824107)) (node (lf 7047258181) (lf 118756382900232) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 9003056058540317540434) (lf 3195173) (lf 3195173))) (node (node (lf 10478164982626875768844) (lf 9298113855443775946768) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1663173) (lf 1004410478170505224) (lf 1663173) (lf 1663173)) (node (lf 7584211023) (lf 8117333081340843999244) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 8486285992611741450374) (lf 1117015860944044056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311307530389) (lf 122607492284452) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880279) (lf 882798990016725028) (lf 16577880279) (lf 16577880279)) (lf 963859940119330832)))) (node (node (node (node (lf 1597575) (lf 119859854393368) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 7600878299267658596380) (lf 3825541129) (lf 3825541129)) (node (lf 12617996332616565440534) (lf 134155384815652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956185305) (lf 1044942872669356068) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11476885643) (lf 954870335600754742) (lf 11476885643) (lf 11476885643)) (node (lf 12282388627) (lf 837765195719196718) (lf 12282388627) (lf 12282388627)) (node (lf 16980353181) (lf 1062972121162809418) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 990907372917112888) (lf 8658034785) (lf 8658034785))) (node (node (lf 14295408773) (lf 756683904919994384) (lf 14295408773) (lf 14295408773)) (node (lf 1581247) (lf 1135012667536048192) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 1062924286098341896) (lf 6912794663) (lf 6912794663)) (lf 3211577)) (node (node (lf 1826971) (lf 1134992876326060056) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 1004396184787566604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 9002902897670079692812) (lf 7718199347) (lf 7718199347)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 963877533110681628) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422562) (lf 9298113862040845713436) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 136904298930389) (lf 1044940128319766570) (lf 136904298930389) (lf 136904298930389)) (node (lf 16846315707) (lf 129756868476964) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301723147) (lf 1135014320964337722) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 7084387493895012302902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922144) (lf 134155385634932) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 1044953873959944260) (lf 3293443) (lf 3293443))) (node (node (lf 31338296188949) (lf 9150341744470226436112) (lf 31338296188949) (lf 31338296188949)) (node (lf 1728707) (lf 9298276022413756923988) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 8560235080896750436360) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 6509830161) (lf 864791188308672536) (lf 6509830161) (lf 6509830161)) (node (lf 120410953392339) (lf 1098983321835044876) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250566740) (lf 8707628896098669903892) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 981891932425502760) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 9297942731852075089960) (lf 61026049777679) (lf 61026049777679)) (node (lf 9224371956933029609626) (lf 108864469516344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 8707908129171172032550) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88520417976457) (lf 981897979403911246) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136281) (lf 9298167919530025418806) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 8707493781512778776584) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 9003002008747719229510) (lf 3473689) (lf 3473689))) (node (node (lf 14698111123) (lf 7822284257551779889168) (lf 14698111123) (lf 14698111123)) (node (lf 4765294601) (lf 860264503768612872) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 945832893064970252) (lf 16846266603) (lf 16846266603)) (lf 3293523)) (node (node (lf 88858040197222780681601030) (lf 1116998268757737496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132995624981) (lf 122610043224084) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443547861) (lf 8117513229723985657876) (lf 16443547861) (lf 16443547861)) (lf 756694357259911184))) (node (node (node (lf 79174032212100) (lf 963877534318641198) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362461201) (lf 864783494948585512) (lf 4362461201) (lf 4362461201)) (node (lf 123709890977949) (lf 990899676335603775) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 8707908131370195288106) (lf 2105535) (lf 2105535))) (node (node (lf 14161207443) (lf 1117010368419266646) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 9150512907644345892928) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 747672308692598792) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 1099005866923688040) (lf 3162407) (lf 3162407))) (node (node (lf 10537312397) (lf 9298140877041540218896) (lf 10537312397) (lf 10537312397)) (node (lf 15906463941) (lf 1004418174752014344) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 7231925394598193938444) (lf 7449731119) (lf 7449731119)) (lf 3473761)) (node (node (lf 2751782949) (lf 1135043453861691416) (lf 2751782949) (lf 2751782949)) (node (lf 121510599237829) (lf 122608700391460) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577650871) (lf 1044928579017981988) (lf 16577650871) (lf 16577650871)) (lf 89619862257680))))) (node (node (node (node (node (lf 155659) (lf 107213658325016) (lf 155659) (lf 155659)) (node (lf 2751782921) (lf 7600815248872875294748) (lf 2751782921) (lf 2751782921)) (node (lf 134704738771093) (lf 115461539381284) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872528070710259515496) (lf 118759201587236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1138699) (lf 95668451278894) (lf 1138699) (lf 1138699)) (node (lf 925737) (lf 8265123222106065813544) (lf 925737) (lf 925737)) (node (lf 14832853149) (lf 1098986074036666436) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 891820483057057848) (lf 2023663) (lf 2023663))) (node (node (lf 1220629) (lf 1117012567442522202) (lf 1220629) (lf 1220629)) (node (lf 16980074653) (lf 9298113881832055013440) (lf 16980074653) (lf 16980074653)) (node (lf 16443580645) (lf 7305676339897124077576) (lf 16443580645) (lf 16443580645)) (lf 3359023)) (node (node (lf 270351) (lf 9298275985030361579536) (lf 270351) (lf 270351)) (node (lf 1941701) (lf 1044957718224109576) (lf 1941701) (lf 1941701)) (node (lf 7584211049) (lf 1062926485121597452) (lf 7584211049) (lf 7584211049)) (lf 3228003))) (node (node (node (lf 1597587) (lf 138551552344088) (lf 1597587) (lf 1597587)) (node (lf 11342758024) (lf 9150422815860589019164) (lf 11342758024) (lf 11342758024)) (node (lf 119311441649815) (lf 1004411579695415334) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315186392) (lf 990900775847247908) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1946296333) (lf 1116999922186387510) (lf 1946296333) (lf 1946296333)) (node (lf 102816619585683) (lf 864786793483468846) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 1004423677276291154) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 1098999263142838328) (lf 17249050849) (lf 17249050849))) (node (node (lf 3691192343) (lf 1116971880478343184) (lf 3691192343) (lf 3691192343)) (node (lf 8657575993) (lf 1008919573745631310) (lf 8657575993) (lf 8657575993)) (node (lf 16040911047) (lf 8707745983091911983112) (lf 16040911047) (lf 16040911047)) (lf 3506491)) (node (node (lf 1826959) (lf 981877083783626776) (lf 1826959) (lf 1826959)) (node (lf 1695889) (lf 891817738975625228) (lf 1695889) (lf 1695889)) (node (lf 16577880243) (lf 8707854071681992327180) (lf 16577880243) (lf 16577880243)) (lf 3342709))) (node (node (node (lf 10000375941) (lf 1116999920441557020) (lf 10000375941) (lf 10000375941)) (node (lf 352269) (lf 9150566931048665137180) (lf 352269) (lf 352269)) (node (lf 136354476007638) (lf 1004410480989077554) (lf 136354476007638) (lf 136354476007638)) (node (lf 2072701) (lf 1099005860212703268) (lf 2072701) (lf 2072701))) (node (node (lf 11745239183) (lf 1008913531800387648) (lf 11745239183) (lf 11745239183)) (node (lf 135801968320663) (lf 7600923349557583544374) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 1099000919389798492) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 8707908145663846449220) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345582600) (lf 783705507516235792) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1026937276495052932) (lf 1008926170815397978) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355080093924) (lf 8560280116893024223240) (lf 136355080093924) (lf 136355080093924)) (lf 3162443)) (node (node (lf 12953329809) (lf 1135007169977434136) (lf 12953329809) (lf 12953329809)) (node (lf 133604958691475) (lf 1004400583371014164) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980549875) (lf 990873288056438804) (lf 16980549875) (lf 16980549875)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 819750800632234030) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 9150404808059149271080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555816989) (lf 14497079352) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980484317) (lf 972885283060613162) (lf 16980484317) (lf 16980484317))) (node (node (lf 1204243) (lf 1135020368882270286) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242404392) (lf 864793390553235514) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925283) (lf 8117233999950018412552) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 9003002010946742485066) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 9150449830861283524624) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 122604673597448) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1098955282677268492) (lf 15772246187) (lf 15772246187)) (lf 3490135)) (node (node (lf 96218610196615) (lf 1135023662652096536) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132995510293) (lf 1098983322371915796) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 9003001981259928535060) (lf 8121147479) (lf 8121147479)) (lf 878301992559493136)))) (node (node (node (node (lf 1138821) (lf 107214866432024) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 9150341751067296202780) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117540287063797563540) (lf 120959097602084) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872528070710125199416) (lf 14495973412) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5033287691) (lf 1135002774548742190) (lf 5033287691) (lf 5033287691)) (node (lf 7583834153) (lf 9298167911833444024360) (lf 7583834153) (lf 7583834153)) (node (lf 123709890928797) (lf 990900782491205702) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445859000902036996286) (lf 1062957271447273528) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182981044251920580612) (lf 1117015863829921888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2072733) (lf 8265123235300205346880) (lf 2072733) (lf 2072733)) (node (lf 16443547845) (lf 8707628889501600137224) (lf 16443547845) (lf 16443547845)) (lf 3309875)) (node (node (lf 1319067) (lf 864776894657298456) (lf 1319067) (lf 1319067)) (node (lf 1941645) (lf 860268902083624972) (lf 1941645) (lf 1941645)) (node (lf 1990771) (lf 8560172032700990390284) (lf 1990771) (lf 1990771)) (lf 3178857))) (node (node (node (lf 1409359877) (lf 819744752848519196) (lf 1409359877) (lf 1409359877)) (node (lf 15570641032) (lf 9150449837458353291292) (lf 15570641032) (lf 15570641032)) (node (lf 8191327264458147414166) (lf 1099000915765919782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 1062960569982205988) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940485) (lf 927848738104918074) (lf 9731940485) (lf 9731940485)) (node (lf 1466517) (lf 8265123225404600696878) (lf 1466517) (lf 1466517)) (node (lf 1827031) (lf 1098993770618060882) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 972886384317087812) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159251) (lf 702640714223419408) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 8265123246295321624660) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 972886380290555912) (lf 15503777959) (lf 15503777959)) (lf 3408193)) (node (node (lf 2214830097) (lf 1134999473395925016) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 1004418175020449804) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 765693303332306964) (lf 2007157) (lf 2007157)) (lf 3449251))) (node (node (node (lf 1105927) (lf 878301994170105896) (lf 1105927) (lf 1105927)) (node (lf 7315218445) (lf 9298167905236374257692) (lf 7315218445) (lf 7315218445)) (node (lf 67626072694859) (lf 118760075051058) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 118758396330022) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892968591) (lf 107215269527616) (lf 13892968591) (lf 13892968591)) (node (lf 1107989974220062870) (lf 864791191529979958) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 106994141370981130044981282) (lf 1099005867393450088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 972892981521170502) (lf 3457297) (lf 3457297))) (node (node (lf 3959644171) (lf 8264961079325340647440) (lf 3959644171) (lf 3959644171)) (node (lf 6912925767) (lf 1117015860944175200) (lf 6912925767) (lf 6912925767)) (node (lf 136355080093864) (lf 8707529812508821061644) (lf 136355080093864) (lf 136355080093864)) (lf 3359055)) (node (node (lf 319523) (lf 1116994970222805016) (lf 319523) (lf 319523)) (node (lf 8043744303020015894674) (lf 1004410478975811604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 8117450179329202356244) (lf 16980582645) (lf 16980582645)) (lf 3539327))) (node (node (node (lf 1677795335) (lf 864786796906020910) (lf 1677795335) (lf 1677795335)) (node (lf 8781505959233624260750) (lf 837761897184313384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057749) (lf 129757338239032) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007735) (lf 972886382572257322) (lf 1007735) (lf 1007735))) (node (node (lf 3422773267) (lf 116561319690324) (lf 3422773267) (lf 3422773267)) (node (lf 11585104751532957909034) (lf 981886980865081402) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8929278100447367282850) (lf 74770549080072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 1098997070428012626) (lf 3490079) (lf 3490079))) (node (node (lf 85837127537679366701088780) (lf 8043735258429244735504) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14698504331) (lf 105012487716872) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 7231889365801174908940) (lf 16980484325) (lf 16980484325)) (lf 3440987)) (node (node (lf 127005875364007) (lf 1117012562409111576) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510599237843) (lf 105014769303588) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712130791) (lf 1044926379994693668) (lf 16712130791) (lf 16712130791)) (lf 927831143100301328)))) (node (node (node (node (lf 1138823) (lf 116561319460888) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 9150368772665060474908) (lf 31338833158153) (lf 31338833158153)) (node (lf 9003002018649834291348) (lf 129755190755364) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956283625) (lf 945863679390810148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10403029131) (lf 927841589735833654) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 7084369475098456277038) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353237) (lf 1099000917913403462) (lf 16980353237) (lf 16980353237)) (node (lf 8658067553) (lf 118760543928376) (lf 8658067553) (lf 8658067553))) (node (node (lf 14295408787) (lf 136352529055856) (lf 14295408787) (lf 14295408787)) (node (lf 516155) (lf 9150593972437638709312) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 945830694041878536) (lf 7986815079) (lf 7986815079)) (lf 3506487)) (node (node (lf 1826977) (lf 1008892084880637976) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 860278797688422412) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 972886380558991372) (lf 7852679219) (lf 7852679219)) (lf 3408241))) (node (node (node (lf 2483134469) (lf 927831143905607708) (lf 2483134469) (lf 2483134469)) (node (lf 129205167055019) (lf 8265096193911231774748) (lf 129205167055019) (lf 129205167055019)) (node (lf 123709622509781) (lf 1004413778987139114) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980599003) (lf 1062964968028782628) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 1008913531397734458) (lf 1171471) (lf 1171471)) (node (lf 16376021140) (lf 1116988373153480750) (lf 16376021140) (lf 16376021140)) (node (lf 1585320401457348640) (lf 129757339123820) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 8117477227315245695044) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 7084306408210998558736) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 1008922872280514644) (lf 1614019) (lf 1614019)) (node (lf 7584161893) (lf 8560199052099731406856) (lf 7584161893) (lf 7584161893)) (lf 3547567)) (node (node (lf 4362346521) (lf 1008901980485435416) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020456222141603906) (lf 1004423672578670604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 990873288056274964) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3219847))) (node (node (node (lf 2617368583) (lf 927848736896958504) (lf 2617368583) (lf 2617368583)) (node (lf 7315169293) (lf 7084333443002902364200) (lf 7315169293) (lf 7315169293)) (node (lf 9224371956933029675210) (lf 1099000916571226162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553884) (lf 8707755006783841157158) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 79724190736521) (lf 954876381639639118) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 9298122883533751631926) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 630578718380752904) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 1062968272603676742) (lf 3326229) (lf 3326229))) (node (node (lf 10537361547) (lf 837748703044780048) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575395639430) (lf 12818571320) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 882782497342259212) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 1466531) (lf 981890277923356696) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 945860935041040404) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 972886381095862292) (lf 139104664461525) (lf 139104664461525)) (lf 116561319460899))) (node (node (node (lf 92918464454791) (lf 954858789453594670) (lf 92918464454791) (lf 92918464454791)) (node (lf 925743) (lf 7896071247040891846696) (lf 925743) (lf 925743)) (node (lf 123709890978005) (lf 1004413780731969604) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 9002956957358282653738) (lf 2105591) (lf 2105591))) (node (node (lf 12013707411) (lf 1008923977362178134) (lf 12013707411) (lf 12013707411)) (node (lf 12550824091) (lf 9298276008120105762874) (lf 12550824091) (lf 12550824091)) (node (lf 7047258149) (lf 990866690986508296) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 1044956074325377116) (lf 3260709) (lf 3260709))) (node (node (lf 10537361549) (lf 963849492611383312) (lf 10537361549) (lf 10537361549)) (node (lf 1810635) (lf 1004411577682149384) (lf 1810635) (lf 1810635)) (node (lf 7584210991) (lf 8560054939110678544396) (lf 7584210991) (lf 7584210991)) (lf 3375457)) (node (node (lf 8486322021408760414342) (lf 1135030259721961496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510330785941) (lf 12818251812) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880247) (lf 891806189405683748) (lf 16577880247) (lf 16577880247)) (lf 963877532305375248)))) (node (node (node (node (lf 1204363) (lf 123158389325848) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 8043600157037493141532) (lf 7046897705) (lf 7046897705)) (node (lf 12618104422856248672278) (lf 860280998456541222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360920) (lf 1062957271447273508) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 13624500363) (lf 981884785264377910) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 9150422825756193669166) (lf 16308953267) (lf 16308953267)) (node (lf 9298167940976811344028) (lf 1099000918181838922) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034753) (lf 1098993765584617528) (lf 8658034753) (lf 8658034753))) (node (node (lf 954848892909928580) (lf 783705503086870544) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564859) (lf 9298276011418640646208) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 7748515291257270468616) (lf 16040927463) (lf 16040927463)) (lf 3277113)) (node (node (lf 1237135) (lf 783718697226534936) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 105012756152332) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 9002956940865608237068) (lf 16577896691) (lf 16577896691)) (lf 3506545))) (node (node (node (lf 4630814725) (lf 981870486713819164) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 8043744272225569259548) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1117015867454570708) (lf 1044957720505810986) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16846250203) (lf 134154915053604) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723143) (lf 927848738507571264) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 8264979114614571089974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305049) (lf 1044957723861254236) (lf 15101305049) (lf 15101305049)) (node (lf 3318163) (lf 1062968272469459012) (lf 3318163) (lf 3318163))) (node (node (lf 31337759285257) (lf 9297915697060171284496) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 9002956938666584981512) (lf 8121032745) (lf 8121032745)) (lf 3342661)) (node (node (lf 6510092321) (lf 981884780365135896) (lf 6510092321) (lf 6510092321)) (node (lf 133605092925651) (lf 1099000914021089292) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 9002776801278559600660) (lf 139104933028083) (lf 139104933028083)) (lf 3441021))) (node (node (node (lf 11208302727) (lf 1008913530189774888) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 6863008542915004121128) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956382669815962) (lf 122608834625592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050861) (lf 882798990016839722) (lf 17249050861) (lf 17249050861))) (node (node (lf 9731940489) (lf 981897981551394894) (lf 9731940489) (lf 9731940489)) (node (lf 35737953443865) (lf 1116992771199991862) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892547) (lf 9002641686692668473352) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 8707908146763358076998) (lf 3490073) (lf 3490073))) (node (node (lf 12550627467) (lf 7896071233846752313360) (lf 12550627467) (lf 12550627467)) (node (lf 7047012361) (lf 1004379691844468744) (lf 7047012361) (lf 7047012361)) (node (lf 15906726091) (lf 118756651335692) (lf 15906726091) (lf 15906726091)) (lf 3424597)) (node (node (lf 88859811120685952419553314) (lf 1135012667535654936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327135158341) (lf 1004423673115541524) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 9002956945263654748180) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878294295977984016))) (node (node (node (lf 756683911430455428) (lf 981880387217866798) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834159) (lf 9150449844055423057960) (lf 7583834159) (lf 7583834159)) (node (lf 14832853205) (lf 1004423676336767044) (lf 14832853205) (lf 14832853205)) (node (lf 2056439) (lf 9003056036550084984874) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 1135024766928781398) (lf 12013756563) (lf 12013756563)) (node (lf 1581243) (lf 8043735284817523802176) (lf 1581243) (lf 1581243)) (node (lf 7852564549) (lf 972868788104249352) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 1099008065946943596) (lf 3211559) (lf 3211559))) (node (node (lf 14832345237) (lf 1008885488885170192) (lf 14832345237) (lf 14832345237)) (node (lf 13624713357) (lf 118760074706952) (lf 13624713357) (lf 13624713357)) (node (lf 16040943791) (lf 8707664920497642422284) (lf 16040943791) (lf 16040943791)) (lf 3490145)) (node (node (lf 31338833174565) (lf 6420223628153316507676) (lf 31338833174565) (lf 31338833174565)) (node (lf 134705007239381) (lf 108864469516324) (lf 134705007239381) (lf 134705007239381)) (node (lf 2039929) (lf 1062942977795899428) (lf 2039929) (lf 2039929)) (lf 107212048302096))))) (node (node (node (node (node (lf 286739) (lf 95668450738200) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 8043537106642709839900) (lf 7046766631) (lf 7046766631)) (node (lf 121510330671253) (lf 122609640030244) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515448) (lf 1044932977064558628) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2885787659) (lf 107214061568046) (lf 2885787659) (lf 2885787659)) (node (lf 532497) (lf 981877085260431400) (lf 532497) (lf 532497)) (node (lf 139103053766813) (lf 1099000917779185732) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 945863679390810168) (lf 2023647) (lf 2023647))) (node (node (lf 15944596496403) (lf 1135026965952036954) (lf 15944596496403) (lf 15944596496403)) (node (lf 1581213) (lf 8265105220901695832128) (lf 1581213) (lf 1581213)) (node (lf 15638241477) (lf 972870987127537672) (lf 15638241477) (lf 15638241477)) (lf 3244337)) (node (node (lf 221207) (lf 783712100156669976) (lf 221207) (lf 221207)) (node (lf 1613965) (lf 1062972116733624328) (lf 1613965) (lf 1613965)) (node (lf 7584194665) (lf 7748515293456293724172) (lf 7584194665) (lf 7584194665)) (lf 3260771))) (node (node (node (lf 7158066364012550996100) (lf 878294296783290396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15570641062) (lf 7822284264148849655836) (lf 15570641062) (lf 15570641062)) (node (lf 135804250415255) (lf 1004418176765280294) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410180968664) (lf 1044943972181000228) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1946263557) (lf 1135014320695902262) (lf 1946263557) (lf 1946263557)) (node (lf 133603213631667) (lf 9150449847353957941294) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 1044950575089516626) (lf 778319) (lf 778319)) (node (lf 17249050817) (lf 1062977062656868408) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838675991) (lf 6198808649475800924176) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568800) (lf 9298167932724164952142) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 9002893888271801679880) (lf 16040911015) (lf 16040911015)) (lf 3522875)) (node (node (lf 8191210140627507527822) (lf 1008898681950502936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15101190289) (lf 1004411577950584844) (lf 15101190289) (lf 15101190289)) (node (lf 16846315699) (lf 8707908114877520871436) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 1135014318951071772) (lf 13221601413) (lf 13221601413)) (node (lf 892971) (lf 9298140883638609985564) (lf 892971) (lf 892971)) (node (lf 136354476007636) (lf 1004411580500721714) (lf 136354476007636) (lf 136354476007636)) (node (lf 68727732084829) (lf 1099008059235991588) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13892722831) (lf 105560632983587) (lf 13892722831) (lf 13892722831)) (node (lf 855784546461073558) (lf 7822284278442500816950) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942181) (lf 1062977070374420584) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 9003074065242245660740) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 9150368766067990708240) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 8707854069482969071624) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244363)) (node (node (lf 15100813457) (lf 864793387331960856) (lf 15100813457) (lf 15100813457)) (node (lf 133605361377491) (lf 105013293023252) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662549) (lf 1098959680723943444) (lf 16443662549) (lf 16443662549)) (lf 3408255))) (node (node (node (lf 13355901063) (lf 878301994572759086) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 9297978760649094119464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 14967046200) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 8560172049193664806954) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1812111379) (lf 963886881576763476) (lf 1812111379) (lf 1812111379)) (node (lf 11511308765289750265880) (lf 9150449853951027707962) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990851) (lf 9002677715489687502856) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 9003056054142271029322) (lf 3522845) (lf 3522845))) (node (node (lf 51129237069845) (lf 9298023783451228373008) (lf 51129237069845) (lf 51129237069845)) (node (lf 58829979639883) (lf 1004393985495842824) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941613) (lf 8560036924712169029644) (lf 1941613) (lf 1941613)) (lf 3539287)) (node (node (lf 127005338443943) (lf 1135024762163740696) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045589) (lf 1099000914557960212) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 765703198936973348) (lf 8121147447) (lf 8121147447)) (lf 878304191582781456)))) (node (node (node (node (lf 1204357) (lf 105564055535640) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 9297915703657241051164) (lf 3825541157) (lf 3825541157)) (node (lf 9003002018649834406036) (lf 122610311200804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554793) (lf 127550328602660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5033385995) (lf 1135014320159031342) (lf 5033385995) (lf 5033385995)) (node (lf 7583834129) (lf 1116985074618597416) (lf 7583834129) (lf 7583834129)) (node (lf 16980386013) (lf 1044957722384859206) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 1098986069003108408) (lf 2105473) (lf 2105473))) (node (node (lf 10182981046450943836164) (lf 1117015865977405536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138551351525532) (lf 981890279399964736) (lf 138551351525532) (lf 138551351525532)) (node (lf 1099008067021611204) (lf 972875385174114312) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3326259)) (node (node (lf 1319063) (lf 927827290380009496) (lf 1319063) (lf 1319063)) (node (lf 15906414733) (lf 1004384090159480844) (lf 15906414733) (lf 15906414733)) (node (lf 7986913395) (lf 8707745985290935238668) (lf 7986913395) (lf 7986913395)) (lf 3211625))) (node (node (node (lf 2483101701) (lf 878301993364799516) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 8043708243428550230044) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 882810541734133802) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 118761349333028) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537279629) (lf 954870335869190202) (lf 10537279629) (lf 10537279629)) (node (lf 2007219) (lf 981880383795314734) (lf 2007219) (lf 2007219)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 1157563659344150720) (lf 8117459212916736180292) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 14429642899) (lf 9150287701274697891856) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 981901274516242516) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 8117459179931387346952) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 4362346525) (lf 819750793317302296) (lf 4362346525) (lf 4362346525)) (node (lf 50033618231379) (lf 118760074739724) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 882786895388770324) (lf 68727597867123) (lf 68727597867123)) (lf 3506553))) (node (node (node (lf 1006706695) (lf 864783498371137576) (lf 1006706695) (lf 1006706695)) (node (lf 303117) (lf 1116978477548830748) (lf 303117) (lf 303117)) (node (lf 104576584825608357357961242) (lf 122610043469874) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 1044926379994841126) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1187857) (lf 1116998271643877440) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 9150449851752004452406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 1099008066416705644) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 8117513257211776352326) (lf 3178773) (lf 3178773))) (node (node (lf 6107127819) (lf 819734304535265296) (lf 6107127819) (lf 6107127819)) (node (lf 1035945575865442498) (lf 1135030259722092640) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080077480) (lf 747674506507878412) (lf 136355080077480) (lf 136355080077480)) (lf 3440975)) (node (node (lf 417827) (lf 1135009369000722456) (lf 417827) (lf 417827)) (node (lf 8929188018558074372242) (lf 891817739512496148) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 8560172037099036901396) (lf 136905641205973) (lf 136905641205973)) (lf 107212852977692))) (node (node (node (lf 1677860873) (lf 878307492130979886) (lf 1677860873) (lf 1677860873)) (node (lf 385065) (lf 9150422822457658785832) (lf 385065) (lf 385065)) (node (lf 53332555767837) (lf 134153237332024) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007727) (lf 8560181056392919564330) (lf 1007727) (lf 1007727))) (node (node (lf 5570453523) (lf 1117009268907638868) (lf 5570453523) (lf 5570453523)) (node (lf 11585104751532957909018) (lf 1008908578629353530) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 882780298319003656) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 8560280157574954451026) (lf 3522847) (lf 3522847))) (node (node (lf 10478164982626875818004) (lf 8265096187314162008080) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15772246155) (lf 122604673761288) (lf 15772246155) (lf 15772246155)) (node (lf 138554371817700) (lf 7305676342096147333132) (lf 138554371817700) (lf 138554371817700)) (lf 3490139)) (node (node (lf 6715398561535624495238) (lf 1135026961187029016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119311307530437) (lf 122606955348004) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130775) (lf 1062940778772611108) (lf 16712130775) (lf 16712130775)) (lf 927848735286345744)))) (node (node (node (node (lf 1204359) (lf 117658683621400) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 6863008536317934354460) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 129757338239012) (lf 1761367) (lf 1761367)) (node (lf 141303956283609) (lf 118760409694244) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11476770955) (lf 927848737836482614) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 8264961095818015064110) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832803997) (lf 122610043666506) (lf 14832803997) (lf 14832803997)) (node (lf 8658067521) (lf 1098987168514752568) (lf 8658067521) (lf 8658067521))) (node (node (lf 117108525670533) (lf 138551552344176) (lf 117108525670533) (lf 117108525670533)) (node (lf 516151) (lf 9298167925027583557696) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 118756383064072) (lf 7047274567) (lf 7047274567)) (lf 3522871)) (node (node (lf 1269911) (lf 85769423388696) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 1004393985764278284) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 8117459182130410602508) (lf 7986896979) (lf 7986896979)) (lf 3441009))) (node (node (node (lf 4630618117) (lf 927848736091652124) (lf 4630618117) (lf 4630618117)) (node (lf 129204361715851) (lf 954848890426392604) (lf 129204361715851) (lf 129204361715851)) (node (lf 136903762043093) (lf 1004418177033715754) (lf 136903762043093) (lf 136903762043093)) (node (lf 16980598971) (lf 120960775323684) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154255887) (lf 107214866874426) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 1135002771931398190) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 134154915053631) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 972892981386952772) (lf 3260675) (lf 3260675))) (node (node (lf 963870385950048390) (lf 8264898028930557345808) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 9150593983432754987092) (lf 1630403) (lf 1630403)) (node (lf 8121032805) (lf 972892977360420872) (lf 8121032805) (lf 8121032805)) (lf 3178821)) (node (node (lf 6509830169) (lf 95665028186136) (lf 6509830169) (lf 6509830169)) (node (lf 102158438002440724053245970) (lf 1044957718492545036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724918087124272316500) (lf 1062930883167944724) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3375485))) (node (node (node (lf 4765048839) (lf 954870334661230632) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 8264925063722461151272) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 107764957872184) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824900700) (lf 972892979373686822) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 9731956877) (lf 954876383787122766) (lf 9731956877) (lf 9731956877)) (node (lf 31339772715033) (lf 8265123229802647207990) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 7231754255613330292744) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 1098997069622706246) (lf 3375385) (lf 3375385))) (node (node (lf 14698127515) (lf 9150422809263519252496) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 14967046207) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 891789696731217932) (lf 7181262891) (lf 7181262891)) (lf 3227987)) (node (node (lf 10773348921001831055364) (lf 1008911876090232856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132995625029) (lf 1004418175557320724) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549861) (lf 8117459186528457113620) (lf 16980549861) (lf 16980549861)) (lf 107212047581200))) (node (node (node (lf 92918464454789) (lf 954870335063883822) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362461225) (lf 8043645199630836695080) (lf 4362461225) (lf 4362461225)) (node (lf 15101305051) (lf 1004418178778546244) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 1044953872215113770) (lf 2105583) (lf 2105583))) (node (node (lf 14161191059) (lf 117658683834454) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 8265069192104676802624) (lf 12550758555) (lf 12550758555)) (node (lf 7852630117) (lf 1044909887320260616) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 1098999269853921372) (lf 3309861) (lf 3309861))) (node (node (lf 10805813397) (lf 9150548910053085855760) (lf 10805813397) (lf 10805813397)) (node (lf 1941707) (lf 1004413776705437704) (lf 1941707) (lf 1941707)) (node (lf 7449960495) (lf 8707628891700623392780) (lf 7449960495) (lf 7449960495)) (lf 3408225)) (node (node (lf 8486322024707295297670) (lf 136347495825432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134704470319301) (lf 14965735460) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 118758664650788) (lf 16577781975) (lf 16577781975)) (lf 981891930814890000)))) (node (node (node (node (lf 1335435) (lf 10939662360) (lf 1335435) (lf 1335435)) (node (lf 7046766601) (lf 8264961085922410414108) (lf 7046766601) (lf 7046766601)) (node (lf 12618104422856248573974) (lf 1004400584578973734) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315284712) (lf 1098986069003108388) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7453250302387237781643) (lf 981891933365026870) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 7822284274044454305838) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 118761350226002) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 127557845188664) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237015) (lf 819734300642705424) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 8043735292514105196622) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 972885280778911752) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 1564823) (lf 819747494782369816) (lf 1564823) (lf 1564823)) (node (lf 16040714439) (lf 122604942196748) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 1044953870201847820) (lf 16846332147) (lf 16846332147)) (lf 3178869))) (node (node (node (lf 9463472261) (lf 981891931620196380) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 9298122869240100470812) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123159866687700) (lf 1062954526829281322) (lf 123159866687700) (lf 123159866687700)) (node (lf 16846250171) (lf 1044956066809085988) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 954870336271843392) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730988573316399126) (lf 837769593765707830) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17248821465) (lf 1062970465587003455) (lf 17248821465) (lf 17248821465)) (node (lf 3326211) (lf 1098997069488488516) (lf 3326211) (lf 3326211))) (node (node (lf 10330320810210796666888) (lf 6862972500923845558288) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11953940565910645915652) (lf 9298140915524447191126) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 1044953869933412360) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375433)) (node (node (lf 10805813393) (lf 1008906378532012056) (lf 10805813393) (lf 10805813393)) (node (lf 118211795902611) (lf 105013292859412) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 882786895388934164) (lf 136905641320661) (lf 136905641320661)) (lf 3506557))) (node (node (node (lf 13355786375) (lf 107213658914856) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 7084369471799921393704) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810525) (lf 122609103093816) (lf 1810525) (lf 1810525)) (node (lf 17249050845) (lf 118758664765482) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805715085) (lf 1008919579315667022) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023593) (lf 1135007169977909302) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892515) (lf 7231790284410349322248) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 9003074066341757288518) (lf 3522841) (lf 3522841))) (node (node (lf 14698111115) (lf 8043645186436697161744) (lf 14698111115) (lf 14698111115)) (node (lf 7046995977) (lf 860268901815189512) (lf 7046995977) (lf 7046995977)) (node (lf 15906726059) (lf 990868890009763852) (lf 15906726059) (lf 15906726059)) (lf 3359063)) (node (node (lf 88859811084653856798556166) (lf 1135020364117164056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 1044940126843371540) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 1062968269248233492) (lf 2023543) (lf 2023543)) (lf 783715955024183312))) (node (node (node (lf 92368171745412) (lf 981891932828155950) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583686673) (lf 9298023796645367906344) (lf 7583686673) (lf 7583686673)) (node (lf 139103053766869) (lf 1044957722250641476) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056431) (lf 118759201636402) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 1008926176385433690) (lf 14161240211) (lf 14161240211)) (node (lf 16980123835) (lf 8265096213702441074752) (lf 16980123835) (lf 16980123835)) (node (lf 7852564517) (lf 8560036922513145774088) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 8707908158857985982556) (lf 3227943) (lf 3227943))) (node (node (lf 14832345229) (lf 9150593946049359642640) (lf 14832345229) (lf 14832345229)) (node (lf 14832722061) (lf 122610043125768) (lf 14832722061) (lf 14832722061)) (node (lf 16040911023) (lf 882782497342423052) (lf 16040911023) (lf 16040911023)) (lf 3514795)) (node (node (lf 22542605918217) (lf 6715371533333206204444) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510599237781) (lf 122608834625572) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528440393785) (lf 1098971775351734308) (lf 66528440393785) (lf 66528440393785)) (lf 1116999919636250640))))))
set_option maxRecDepth 524288 in
private def p25361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca438746bb8ee61aea3adc7730eb51e663cd87988ea31e6c3a847438f361d0a3aec7ad0eb91d8e3d687628e831eb43a047a18f761ee23b5c7bb0ed51c863dd87208f0f1f143c346bf8f8a1afa3b4c7c50ed11d7e3e2875e8e9b1f143a6471f8f8a1c7a388c7c50e211e463c887a08e3b1e4438e47478f4e1d1a383c7a70e0d1c6e3da871a8f071ecc3c146b18f661ac23aac7b30ea919c63e686708f871f1c338478b8f9619c23c4c7c90ce11e1e3e18670899b1e1c26647858f0a13323c1c78309991bbe3c584cc8ddb1e24266418b8dda062a375c6ef03151ba6375818a8d7f1ba40c540098d7e002235dc6bb00111ade35b80088d671acc00446b18d620022175c31505d50bbe18a82ee85e30c54178444f8946113a20cc4a508311076252841c8837129420d441f894a107a1cec4a707390dae198836a87730ccc1dc4fbb894212da259c4a1096512d625084b49f4b06f47d24345866a0d12795c4ab1e550ca60e483289f1307447c44f8f86763e3a7b9c5071ee53db62d48f6c9e7f0cb479f4f5983863d627a7c05f1e9d3d6e18a8f5a9f57141c79142678642099a136c32104d90e8625783a08473074c11c423d83a608f211dc1d304751156255845486e30ce41b842c9863e0b22166c31f05990b3e18f82ce85f70c7417d41f583a207d20fbc1d103ed08fe0e9823e87a70cec1e943cd86760f320f7c1d103dd0d5619b8354886712b42194431895a10c2217c4ad085d0b1e18f82c685970c7c16542ab83aa0aaa120c1d304810d5e19b835686a70cdc1a9434f866e0d3a1a8c33706a10f4619d83d0885712b4215442d895a10b2261c4a909851176255845c88b312ac22c44578956115a22dc4ab08b53e0619b8faa87970cec1e549ab83a63e02275c4eb13553d1618f8f449f730a547b8810e9f6f1e7c2db4fb582823ece3bc86d98f5a1b62134c1ef03ea149c13447658efe1d92389c7ad0e253ec62db873b0f453ebe36987a29f5b14ac291861e9f5701a429683569f53032c06480269f4f137400d81f29f4b128435084b69f470a0c14289629bb31a8423781091f223d9c7d04dcb9bb20f841ee8dca9bb337641f48eb685af0cec16b4fa1835e3e7e0a4816e9f3b057c06081a69f371a6c2528db1075e1da43b587c50f761dd43b084b7030610727ccc69b08de3e447cbc1b11f2b1e040b786e78e6a1b9a6d8c1510c5e0ebc2274daf9b6238546d783db1c3112ee25084ba868b010c1a24f938ef21eae3d687aa9f2312840d8846f096d0b6616c8f9113460b544cf4f9185c20b6c52f42d985c60b6416f89ba900b3e4440282e110a13e4617182df10213bc62918546879f379476183df1de10b5e2d483ce85a30b5c1684a6586760cd420843cf82020f3a4e1c86111a20b7441149ab89ba006c0fa42d785ae0b741698a6485af29f416b8ace85a3270c4d582d113b53e3e07b83d09f1b38c47c44f8b895a12a42204f8980ba07d21e5c4ab095a0f2a718c52b0a4e1a3214ac1cf052936d61ef8d1e9b6338c46d883d71b6938c61f283df1c613e1e19d83ce8d8b1dcc3624f85808201fa7c1c3370a420d4a0f8c1d10a4607c27c0c565013a08fa135c32104d53dfe2bf857d09d93b4e7698ebb06ba3ab2769c35f06b63b4a194c6ad06513df633e86730c493dee27c833e8e771dcc39d46d38ee61b4a7bcc32d02d23cfc7aa873d0dab1ca436a4f1b8a5a3c6a7bbc5030a4618ca7bac697064d12e6250869f09713dce2818e1c9ee31c243674f6f8c661a8c34647098f661c22763cf6f09fe13ec7634f6f9c3a13dc70f4f6d82020f4a15dc31705753dae19b8063019a0d5a7b4c4ad1e3a009c0a981a68e0b1f14382416d894212e40b68f678eee1b8e3dd86e28c6718cc31884ec83e707440f94f1b83a23c6a7b2c31b0d560ca27b1c31b06513d860a584509ebf1cc43bec77f0ef93d7602280f1004d3d6e317815105dd3d66254848d09853d5e06281c501c53d561f480e9021d3d4e27a81d68c4f037403e46238c4e19d43114f518ebe1f1436b4f4f89aa133c1a94f4d8c9a0f9c2dc4f4b86b23a227a4c2f7034d05e60bc80db01653d1e1218e5e8d731ae43d085b89e8b17ec09a82ca9e870054006807a9e83037403d4f3f89fa00ec1f4833e9e7b0f84075810e9e7706c40c584b70dd21f143ba46cb8f721eec3654f39821e3cde37a86d18f221b42307c60f0c2a1a3279ac1270bca050c799c60b1e631b743bf87ae9e5f06440c7826b0d0a0b32796c317024a179c15e860b0e221f143d44f2b8c6a1162041c08304a2093c66d408399a2094c67c40818106002c0404f298a8a3c9e309861b0d1903c607980f1034d3c9638487b30f3d1e3e19082688e0712bc2c083a08d831b0438147458f661d123acc6b90eb11ad635a878e8eaf1d1c3d387568dfb1bf43da870a8e971ed437e42658642099235ec6bd0e953c8e2018f1e9e4335542838d608df71ecc37d4f1f866a0d12366c79b0d993c760978133004d04c6098812d004d3c6e03481f49e331c7c3e287b69e2f01d403b80269aef094412782431aed3c5671d82531ab9391e72382531ac93c4e33c8677066e0ce41d04f1183a2006c26e81f69e1f0f8c1eb8e9c9e1b0d641af8d2c9e173c2446687eb04fe21ba784cf09110e09ec3fe4f0984fa0a3c3f0467b8cf619e4783c06100ca069a782c1bd064d) (q (ReplayFast.packedGroup 6 0x27243e28a1f132a418452447c580d612844c583150c5a27344c489970a72179c2b4906707120e943e2898f132615cc7cd9042939b06dc07f84bb14421dec1d285390ad21e647ce8a1a9317285c07f898a939301ac4e68a25139206c47dd87770ef61e843cc89fb0cde292c52880ff0a72272a528c539157d03fe16d80fe949741b42c589cb0f922afa4e4caef1392418455e4a2588be11c423587c515d52736117862d1fe61c8c38f86d90f6e27ec23889cc93f71954329906b0c0641b24e6c06b08be11ac3e289e915ae06ac16d8ffa8f8b26ac03b807503a6419422d833b01f6026c78b43c380ee01d411781d307862bc45a68b511496243c3168ff30ad21c7c3db865508be11ac2398b47166e41941b68fe887870f0c4e6899913ee27ec31681b108e2418a1e1c9ab00ee01d411781d300d606dc5128a5115c22bd448c8125029212ec3bc87750db21c7c09f82f102122d2c59d90650f8a0f0c11b8f16944b06dc5608a25149e18b42b484bb1f1a1dd422f84630e3e2914178814708b52b060db84711e5e1de43ba87770db21c4c38f87a11fe62bcc560856920ba049409f8f8d0b5a041433682b505260afa15ec2db024a179c15e506d84a609446b0506b84a609446a950699b0a093c70850679c86093c6d35039829218b481c50618a721f22229cf57209e031433b826b038a411c830831b038a19e418382fd20ce26ac07d805d20a201fc006823f09b213842af81f5072611f42298f87026a069a833c0fb00ba01fc006823f02c6136427081a703ea04d41e95061874a3d5c82780c5038a4182832c9ab03a6117404d815b047e138c01350638ad23e32830c6ab0cee09ac02e86ad0cea411c03f800d05fa08fc26c855f03ea0d4c82d905f888a3c5678a8251049e368282ec5690cad3d2e74f8f4b1d29416e09a8432a0b3118c4cd50578c563e3282ac1b70285414e2f2860681ff049454540fb81fe03ec0d35051808601fa80ec2531c811f164d5823f003a026c3e2901d08b9413e0e28f62a09b01747c484d9047e003403f504b801a005403f4a8b8d36045e0db8116921b03140e2904706122d4417e8af10c5a0c1c5258149018a2434487822f012e26ac11f82f11fc6158c38f8b4d050a1edc2b48693151619540f2845f08d611cc0568b47166e009c1e18454a093071406290478f1e19dc7b14b4b8c5e18b45a5504580de3fea089c9fb08c627b2058c4970162044c01350438d3e15a431584630ca93f960958fe4a08305dc078503f812e40f62af823ca07718bc0a890398e3e0bc280ac1490c5e1194178854fa02a05c22a6c54d099e153a0f5c0cb03d609aa81bc03f01653dd625081271eea12ea80dc581203540d6132819d059d40ce0378142a063158c11f502f8c561952816c1430dba1c52815c04100f540a6132823302611d467aa807a854b0a947d441538ea21dea089c15302260602813c46d036e408a812c1350861408e7dd8f7b0ca540860f28fe29f1b1a547c6501f9f5209aa22bc33b0672115a80ec3bb026d406e066826a9fcb17a415d436d86da057c22d474f9fca1d3a80cc15b034d403e7b186750cee403a80bc7c102e1405637287249faf05243168fd702e1404e36c86e8a0230114059500d83c6099c13286852019403e0f1826b201b0674166500b8a5a01a41aa4fbd819a3ef2804c5810755401e7bd8fba828b06c408481451f2140162048f1ea0071dac3bb50018ebe1dd425d4fff82a6055478b4ffd82a605540134ffb824a050a7fcc4bb028b3ecc0a24ff78be61a322d2c5a50d193fd6398877d09753fce0a48ff18c5a0bc27f7c55f04753fb63d0872c9fd708c41784fe98786009a7f3c7891fcb1d8c20f411789763ecc0a140b18162045c0c04fe384ca09ac2be823e9f870c9c7e181429fc302fc1ce4fdf8c8211727eec3490bd23f6e095841e855318ec0ac82a905f53f663b486e09faf19543e0c6e70f813f560a8862f05e13f4e11e82fa9fa3055c22d4fcf82c2190422d4fcd821205ba7e5c0c50f1d3f262b685d50ccd3d9e7b381709f8f05240b84fc58ae60d241ce4fbf9f7e12ea7e1c6dd0e610d861a483609f833d5403e4fbf8efa1e727dec5810f1d3ede3aa8fb69f4718ac2274f9d8ae6162a7cdc7a10f853e367dd86551ef71e843bb4f7986360ca27bbc7870ee93dd635f87749ec307047b14f5580b2016c0d34f538d761bb22a3c5030a8d3d360c5878a80f3005403c4f3b8c561e6a797c6951e5b11c47dd4f058e4e1e026d8c4a11e7509a60e88268938717947cd480583a23e320b6c1b102d91f366e58ebe896f1a6c25b47cb89ee3d323e4c2db1e591f1e1408fa28f8b12ac7ce47bb894636c23dcc80513850b4616c82d08f6b07447bb47b386263dd23d6c32d1ef51e9e01d8f788f37128c7b0477f83263cba3b9c1cb1ea505e601f81788edf00ec7aa4627807e189a15ec317057907860e681e083bb07340ee41df839a077a0edc1cd03b50afe18b82be85db0c54176425d863209720ebc1cb03ad0a5e0e782968e6b0c4c782432786260c9a19fc32d067d0ede19983b6876b0ccc1da4451894611421cdc4a707351bae39a86ea8e671cd439947278e6a1c9a38bc7350e2d1b7e39a86de83171dfc0c546e58efe1b923a9c77f0ea51ca63bf876e8dbb1dfc36e40098e52002237cc7290df11b2639486c88e1f) (ReplayFast.packedGroup 6 0xcfc1ea83e3172a32327ebcf5d14193eae18f8a0d064207c41118b7c9f3b0c7c50683210a4607dc0058fab070a0e1c78a4c4d941a0c7c190852303ee002c0f8822315ae2ff46268bf91f563022649ca0d063e0c8429181f70016324c2838f9d200a30627cecc93070e0acc1278bba9927324c7cdca0d1eba2fe2649ca0d063e0c840f8822319260acc5c44c93941a2b5c1ad82b319253d9e01e803116c53d761218be9185d3d0618e831f150a0aac2d18cac9e6f2df45bc8a8d856a14143318a8c9e630c7c19081f104462b5c5fe8c4d86b62d8a624c0e901d62fc45428c04985711142c985fd0b6d03460688b90974b01cc1ad80d11749307618f832103e2088c5b68ad706b6316a5f4c31d063e0c84561c23b158608e25cac17d023903d618e831f01ea0aaa5a9c12720a62d46798814096971e442db4b479712180c5b64b3b880a189257ac09704812bce3b2878a95e300bc3b94aef8b2a164c62683ef18912bae017802d177d2b8627f81d695bf129c05f818a95b7247c16a8920944b03a45124ad7863e0c8456ac52d00d207da569c039027a2892561c4d9002a07da560c05f06a905fe0bf830e957b1cec19f4a6b80be3d02506cbe914d62fa452e8a5114192a4e1c78180951b18642d085dc950b0c7418f8a6f820216a41554a6b84863072533c0491f55298658c82db1599297618e83211495294618e83211fdd293e2838f1e9497025c11c4a25821a3cdc3b94a238072043479b81d6943f166c07783b6943714342008344942f16dc507c7910de928366158255172928260248f1e940f16542db4a058a0e0d120f7c31f064201740f74a01862a18b43c349fb8e221caa1e4c4db06a60f222d3c1d303a2099a1e4c3c9086516962d385a4939b18b432a41038546040c2d082b48bab170c2ea8f7e8c83058432084588b971a8c2e5862093931a5481149ad8d5218824d3c0c10186009a4d0c1490c5a0bba4c5c5f9059d26260e184c2921b1aa4391c4890985153e0dd84ba878707147b2432984623fca07dc1c5018a03ec8234163824e179420e40fb838a031418483c31eca058c1d48329015a02bc07d80970e8209840e982fd047e138c2a781eb1ec619d414d454f83b215a44c440fb812e1d0413081d91eca028418d8b4d169e29244f882fd035608bc11f8aef0ac63fcc0a487230e4a1c4c37282bd02e22b6423581eb168a12ac07d432987520c240e28f6502c6153c5a68b4f13e21a44194454f8a9e268434983288f871c843e1432982c607147b280c50786025c3a0826103b2262c11781d301420c6c7b183290cea19cc33c830705fa243411f84d909a2138c5038ef1134e282453581ab1fe63f5c391846b0e262a1415e80ad14c207ac07d49a785c619ea4d0c16313160c2418d8329050a2a324c4c3a916a21a644c4454f850a153a3cac2fd047d153e0b1898b06360ca44d34163838a3d940b1898b0612153c3ca89ad0ad226a23cac54f038a0bf47b2830702c608bc18489a10ad21e544cb49a1850a27e23cac1b11e5e15a43ba90391395153e1e181d3012e262c0e280c50e823d8c33a82fd047e13642718a071eca1344778855f0a9e27ec33d454f8a9e06c40e282fd1ec61a3c7b2816313160f0c0508309135a26842388fd68a9f0f0c04b898b038a03143a08f6305fa08fc7b284d11de2157c4d583070ce61a3c250822f061228342a789fb141e280450583150c5a27243ca83a5139a281430085730f85281e01f805d05363e224e6c1c5060e262c5058f630d1e0e942c585731409272631687210f420bc432a9043028e117c22d8a068a9f3a9c70882130a72282a29dc3f30239058e29d8163036e0f0c4c5822f0142272417e89cd050a153a506ca4f050a28324ffc6e30eee3eea2a7ca4f15e611c47f981490a9d27ee10e820f1c85273634a8a6f141a2a3c4cdc4710ad23f5a29dc163038a03141e180970e8209844c5822f03a617f44e48f630cea0bf411f84d909a2138c778853b03d6266a33dc67b043e0844707467b9a32084c676453b838a3d8c34a81b703b202840fa8f890cf6051c25d87790eea1ddc389871f0dc60af44e689fb05c614ec0388d18939b29744ff814913991c5e0db871693f728844e7c47102e127367f88a5c939302bc1e141638786272405781628e2f12ec15e87170f0127260e2868f1ec5058e0e280c50786025c3a0826103b2074c0b181eb1ec619d417e823f09c6266e056829b8262009c14d82ca8e830bf47f1416393160f0c04b80a1061203140e282fd1fc608fc4d582611e36136426884e10ac60e840fa838b1ec60bf400b82ab036e1aac33d814702c611543a082b5020a266c25d87790eee1c4c37182bd02d6288a3a0c1b70bba0eec4cd84bb0ef21d0438982bd14ce2b4c56a853d00e20d824cdca93050a2d4a4c7c09703a63d7207dc23f09c6074c01380fb20c9262e0e28f630d560f0c04b80c50cee09ac0f382fd047e13444c585450459262e06e83c28f8b06c40a584651ece3eea229c1b120290f0e18480c5038a0c6c7ab806b208e08bc229900f1ec60ca434786730cee19e4355830705fa09ac0ec822307861f144c4898f133627e44e781b10a72052425d906d0eea1dec38f87991315263e0db80ff0976288c5618adf0eea1dec29c81490e3e1e64836898b85e219bc2c54989969e27d48308ada8f8b))) (q (ReplayFast.packedGroup 6 0xc4460c839105de30121c8c59501a20ae418f831b01de0a5438687090eb61e7c1dc85b90b6e0b84604811907fe28642358c0c8623101460442ef87e630220b8c0d105722e441c880d103b20c7c06e82250406267a026cbf117220c445c880d105720bbc01f804d02e20e42026c2ef01a2080c01d804d00be2ff428d81e1157a1c021c8c31f06420c6c4dd89af04f6247a177c0d10406076418f8b63044a0bba188cbf101a20ae40ec831f01ba2d8c112820305df04f44cf40f583ba132414a407380e603d41774171827a01ec5b140f580e62fe41888b91072203d45df803b063a0c7c15580e5150a30141ee859308a216dc79f873d0daa043c08681ab02e22fd21c8ca85180a0f742c984e116b62fb43b98c15149e0e441c08c0d180202442ab844907721d5c1b54a4f9892293a3b9c773149f0ab45df4773950a30141ee8593149e1e8c2dc8645063a0c6c326817f82fe3032228ca4f0f450c46039831109fa2fe2188c07305df0abc60c407380e6140427f8ad680e70c44156877300e603441778451157607ec01e8b5495772a1465383df01d600f4068831d063e332c2d182ab18d2003c00b81fd03ae1bdc369810d027a01ec5c14451957600f406884511e7e1cf437c81fb03ad114601e8a8515d60cfc39e86f9007a11440eb4aeb87be327c30c8cac95772a1455d83d507be0f941f48cad194614142d186630bb92aee2288a6b807a2baa177cbdf178e2a145ea803d01a207f40eb86f70e760bbc5f286c587ba0cfa177c31d063e168c155800f002e0bbc30c8bd885df03440ec831f06360b44046c07b044901ce188803d055a1dcc54280d1011a07f40398bdf17aa2e341778be507ba2baa177c0d103b20c7c18d8bd90c320374535407381a202340fe80cf062200f454281d70dee1b140398b6d05de0f7c06e8b7885df034401e8b4682e316b45428293063a0c7c18d82db05c22aec56381490826117c0b886e10e3e0bbc4d085910b712db6068803d03fa075c37b86f50f221b4c3788755150a2eac07583df021e2ebc1578bbb0b260edc1dc85b70b72105c23585fd088a12f45d9408d86220ab43b98451173a2a145e380dd01192d560eb86f7149f1cec79f408d807a03440ec8c6916aa31845b6808d18de0d6c2828c6518b618642908a4e811b02340eb4a5d8a061512228c1fb01a10c4652e8ba0811b164c1f080eb066603440e683110de21bdc37a87550da61e441db83b91e7a04342db85b90bca049c315846b029606ac348860b1e6a1ebc028872903161ac4046845080e7014409e807294bb29741218c2e96b70c741908af4968f07f4575caeb03ad29ae11282d0949f08942a54773950a03441008a4f007a29ac15880f50b1a1dcc37a879116fa2d6c1af8b7917122d1c5c0c3dd0b6d2df65d58bbb16fa2e725adc52f01a207641138b5a96fb0f745afc6030b6d2d6e06e808094d7293c5ad8b8d14d60d7c5af4a6b807e0d645358bce96b7293c01e80d104021dcc37b873b1e7e2d6a5b8c58d0b6d2d6e068852f03b20c7418f8b711776168c1af82ab16b6003c00b822700fd2dc601e80d104021dcc5428b711e82003c00b8b7d06be2de25bec52f01a2076406e822700f92dc637b873b15df0f7c19f4aeb957a1bda527c0d10402293c3b98039055a2f2a527cba10de61ad41c68c810b0e034428c82010a7e293c56bc2af1909293e3018c56941b0224224836a83e3007415540d181a20cf452781f081a307c40688a0d15ae2fa47cd824306b230ca527c25116e113ee1f8862481a3034450681f104862fa461d41f189f607c457746c384e60a1c55244fb89f62e4460a86c3049a2fb2361cbe9141913ee0f8838517f107c60688a0d15ae30441ac8bfc81a3283456b831f064207c4291822303f207dc005804d189a13ec5fe8b6317ea2efc575813d1892034436186d1021a293c7988bf8949f0f5452740d180e60d6c0688aef870e2fe227dcaef0a0213ec5b8ca0d17d2093c1218f5d17320e3c61f4aef863e283419081f1044631345b881f915de075a5b8c03915d62d7a577caef189a283418f83210a4607dc00b800b03e2088c37b873b174a2d7c01c8b890a0a2e045b88f1f08022df25c0cb5f067e0f541f283df17023d0479b4ba58dee1cec3628aef189a283418f83210a4607dc02681f103f22b5c5758c1d19260cfc1ad8bcf027a0f945d2838b1919324e5068c4d15de1bdc60e831f06422bac29181f700163d7436985071e3e3d9c1ea8cb917b20fdc09e8c93193d3d9e1ea840107de2f94656813d192703ac0864c1d863e0c8429181f7001631bc2828c1d18ae3c7c2008c6495df313418f8a0d064207c40fc8c9315d6075c6268c930dee1cec5778a0d15ae3cfc1ad8bce95df1bd43c88fd7141a0c7c190852303ee002c2838f1f07aa141c18f8a0d0642148c0fb801700160c7478f85450bfa16dc2c682ab15dd324e6268a0d063e0c8429181f7001607c40fc822316be00e40eb86f10dee1bd43aa86d30e761e4479f8b710a0e3eac78f83d507de0fec5bc8b810b2603ac79e85b908d60ee2626c31f141a0c840f881f90446324c62684ff1f3a3fa45b88f6703ae1bdc39d833f07c62e041c4838b01053fa66498c4d09fe0c7c506832103e207e401781d7189a00bc7ce8c9309fe283418f83210a4607dc00b800b15ae1bdc39d8fd706b6) (q (ReplayFast.packedGroup 6 0x191e5b1835f16c118761ac8bcc8a6714cc598451197ce00242888bda8a672cdc2328a388a2313c428a8bd70b260f642888bd10a2e14ca288c4ad095e0d3c2888533800e0e142a98be28a2b12b425583ef16f104a61fd876f0a2a191c29985b51672002433c86870c3a127c2558b57197632842248903107a04a2299c76f07f614543238b3900121af43a48cbb09e232842c983d5001214cc003883d8aa60e1465a474999761a0433c84ab19420f6422483850cce2ccc65a46ed93ea32ea35ec5fd095212b4201843c8c8f325c2dac40313dd14561fd8a2f1079001e2248331141a1d2435e87590dda001c1dc43b598463e04639412987b211242c984f1066228343a486bd0f221d6437685b5076a0ee428985150a2e191c32581291fcd28be33c86870c3e1dc241ecc790d0e0fec33c861d0ede002465d883d13eb180c63349e9895a12bc6148f811915279625684af185a3e0464a483d907a32ea4dec4ad09562b1a41ec03709e612a425583e3067e1ce43c8883d08162cc459b84630b7520f61f184f3095a12ac07b8b7107a51dc625484ad08891dbe1278c0e8edb0f5c35bc9ef18f116662af856e87f70acc1278bc0801300244fa8cb306f712a425685d3088902ee30287ab0f1100ae2c989bd1e7900260158009070e31fa015c00918fe00ac6598b63191e2edc25484ad032a066c25584af087e0fec1f78403197a32a45f0818102d202ec64c8113889228bc1a48a3c81772d6c1bd8c3d049a331a015c02b193200241b98c7e80572edc5c2802b001231fc05d8ccd022606540cd84ab066202242cc8cbd196627bc1f7840319522f840c08593089203ac0b4883d077201b43ac86b68b3300244f240bb87aa27d2004cccd00120f544f44009801200f46094009999a13f419f87390f2200242c980bb0b6d0fb67c9860a817712a425685fd168d002605d8ccd09fa0cfc39c87910e6e1c2439e811316b212b424f84ab19520cec7b68c5100122f845cb8cb28013165436a84fd065a1dbc07485b90b6e06ac0a58599052e0a54235844f024a1db43b887130e4e1bac15e80091fe502ee66684fd067e1ce43c8873d0daa1cdc384832d02262d6425684ab171a32a419d8f6d18a2073c2ca83ed197a32cc5cb8be10ede03a42db81ab02ce0a5405d84710b7102ee25484ad093e12ac2578b3d164204ac0b180bb0ec61ba25cbc3f315790fb666687390f221cf436a84fd172e19145ce83ed19652e7625684ab06763db462884a9157a12745f081650edd2e5e66684ad09560cec7b68c51172316542dc4b8d999a13f419f87370eaa164c1dc80eb17c22e3465e86790d0e187c65983ff1f152e3633c8687171a32cc30f8f8a971b33341d6845f067a102c27e833f0b261ce43c88b89895212b45c1c5b70bfa11125bec0510d6127a61f483dd13d22f82599c64d16652de61e683cb16db003c2698f1e87ef0fdc55d4b63895a12bc51946b98d721ce259cc3f9157928ee25484ab14762ccc2328b3896b712ac2578b55813a15941b84113822632cc4fa83d507fe0fec1f683fd17c231fc6548ccd01d6155e01d85571e7d27d665989ef895212b421f49e9957a32a24f2c38318fd02ee05d80bd0d61278e3d5860a932312a42558990938b12b42558a84937f12b425584af069e0d4426c801506e126f67d785b883d30b2c166829d03d213b2089c4a90cf21a1c089861f095a2d1a089ccbd095212ac08989bd123f247c4df89e908e227ba4dfc46508d627d24dec4a9095a17644de499193c2278c2328990822731ac0898cbc937b17342208cb282270684254868709560c3415783070596044c4f489bd13aa27bc16a846d13da174c4f04113895212ac08989f513ae26fc23382d513c6174c4f9411388c611844ee89c513ca0b542e98112968f11146594aeb8c3e11122abc5570e792b7e542841295af017403f4ac781ee0f4a55ec4ad09562a3255dc5a107952a3607b83cc950b0cec7b64a4f974e3e045cb4a3380be0d4232bc6950cad124e3528493131128661ae860a935f118c51945998b3218b414b499f83a2089a4c9c4a108da16cc25b8f930c0d247e4c9905913291ec60748595021a3dc414b4773898203841d5475785d208fa386c05703bd132e26583b88e0f0bcc11f46ff8c6a115237ec0f5052d1bbe0ab845c8d831b0437746b38e961aca2abc6d50219131e2fd905a898b00d40178cd687231c1c37f43118e961bca0eec6f70e7600f4280833e82ff0154303417189fe16540eb829501eb1c24378408b81161bc40eb84c7098a0a5437e81dc81171bec38480f480e72b7c3c540558e661ec2026c07317f201345fa4009839a022c02a8008809b2e440268171180a0f7c1ee8bbf056630620b8c171063a0c6c1888bbf07ca05fa188c3d5008a05ec1c84171862230141868557056617340b8455787aa0ad4022839181ee0472188c3dd07ae30643318c0c82e30f545df83df07d20f946028c19181a302433185a117e2034415c81d9063e0c842ee8a8d09a230445ad820b17da089c12c8a52809b2fc406882b9009a131c27c84fd182a05c460c42ef88920ee20b8c31d0636198418782b302ca2efc074803b1f7101365f880d105722e4418f831b009a2efc0b882ef158e0b841598bf101a20ae40228c190b2a16dc0bd879f023a1c24072829485df2fc40268bbf02e2) (ReplayFast.packedGroup 6 0x19fc33b8c90971b16045c64ccb8b021a2c3448425171e00540658cca9e6f06fc0578c5a9e6b413c0404f318cee1a142e8861e9e5f179c0928f4c80b7017402d82ce9d671a6c746c1b7097532c67048cb119d930a67218c291c51346e1798b6c82eb05d40594cd79ee633e41ad8e290d161a242c08f83002a032c666c06719973f8c7a48264971b2e3c1a7801501962e347f182f704c933163458689002a3d546628c3c998f0e7c0348352998b0bdc7f14cbd9c86302467c4cb999e6385c1ad8e22996732cc70e436186920d8420f875f0e7d32ce1128cf906b638a41cf80691f0527ee15e89fb064d32c61ad8e0a995b38442c38e0e995319dc34285d10a86187a653c2f701363f8a652c1b518fd328e0de8c60993f025c1324c999f6a12ea649c349083d32462478666991f06f463f4c5b98b632360ce80e2990b0d741af8eb299033e947af873498ff1a847fa873498fb0e2c3334c6f897a0eaa635c62f1eed31a624a866698c30fb425d4c5b89a2133c3458c1f01c62e14062858298af0ff42234c518efa12ca626c5e70c15278e2f389e29893017c7c14c47850e0a0c53d4c41837e02bc0714c3f8d32179c2c5860b0f561e5a61ec0c504c930ee3bd8c358f32162a619ce8d06be346a617cb1904e22ad253eca8f051229f2614c3591c3930861308582983f06340cc80e2983b049c08b4c1980be0d4a60acd8f06be336a609c581171d30461d28582981b0e7c5c74c0986ba38a2602c39f1e9d2fe626884cf17f130060df80e297fb03a44fa4bf984c207cc00a823c97eb098411d4935851624d2015c3e10055243621d890c97e306dc7fc4be5836e3dd25afc4f116bd2cce2308b3295df00ec57749938d22264a5f0c46320ad289601c8a2497bf41b48334bdd8d2641724e7c1b1139d2f6634a9026900b06cc82241ef83de20123edc2730fb52e6e28e8b9a903306c440c4bd58072075a177c3db05dd2f3e01b833e979712547e444b7894212da5dbc223176d131601e84c4978f06c479747358d421cd2427c27104de213a3edc26f0fb52b4e1f08ad2843b19ec107821d19ed2efe7f18238966f13cc01e8b36977717ec8124bb78a0a18647784bb58a3a147c3464ba789022e9a5d9c5e705752ebe04b80930f1d2eae7dd815307392e9e1dd815708b12e96021807a9743137426a8544879318e41e4435180ce0d425cec197031e06021e4c157078e121422c412f802e04bc1e44b9b8ab2140c2764b97892e12141e84b8f8a4a0d4a5c6c68b0d0a12b4099843100c6069a061c1bf0186069a5c4c51903bd2e1625780c7034d2e0e0da8140903311947dd4817902e206427646ad83921ab42614b6d812e08fa5abc6770cfe199a5a3c4ab20312cce3dd900309692cc60d8816e95e31a6c8294ad3807200aa4fac59505290f2e34d81b72002058a089c3b5032a066c29783cb13ea0fdc5698bb1194204a40828383030214bc0948cb102d212b425584af06e6044c64b4ad3870e27d2177c0eb05dd27d61e589f507692b1e3aa83b6941b03ac0748c4a8a2312b425585a107a50f2e25484ad0a5e0f2c5988646879727942888ac719062fec27a8b8d18ee28341e580eb15a62e8c3308af100723ce40eb4af1895212ac0b2816918fa0ff424e4ad38a222794563838d19052b1e28889e504a22fea51eca090c8d283628889e504262fea4f2c40113dd1ade5c98169181d132e34d87c487e311242658a0c87970ed41ac83d50d6e2aec1f883cb18ee0f6c63e838904a2320a35bc3cb020a12b42558511190e0f8463b833b1eda0ad2288c35907690fc61e583f117f60fa460d43f187e20f5455d8c0687e30f2c1ea83df0d6d0f2e28883d509a60f2c286838307e114461ea8345076a0f541ae89ef16fd0fc61f88cc507c232921f8c3e707b632ba1e6c3db19410ed61da84ad095e14421dacb8f076a2d1c1e689e50b2628f4599802f043213d425484ad07aa27a40eb86f50f222e0a1e6c52f079a0acc32343cd973628f45998219170a2b4c56343b5876a279455d83f113d10ed625684ab06763db45ab8b9715e20f541f483cd07962db41da4af1947a2ccc10c8af10dea1e444f4859509ea2e225cbc52f0c8e2e5c4f443b5895a12bc1da4b9b87aa2e3e4f789e8971b0fc455d4b8581d603a45c28b470b522d5a51ecb6317fe2e3406e824f14792e3625484af07552e1625684ab01ca03ac1e98b468eaf05ec80845518e12073c3c182970aa21d5a5bcc0dd206d2dc63c781f696af12b42578b5696cf283c0eb4b59807204325abcc471f02307a5a3c4ad095e309c7c08c88966f085c0eb4b33895a12bc5ba8f8116cd2cc6202843e958f12b42578c5d1f023082527c21915e128f625684af149d28e604b823c945f01748284647801204a45c78647070e2f324fac35918f1240e5cd8b5b175120f664d8449195516d61c68bb4825304a41bb85b5049e04a45ad876f849a2fba373c6e70ce116d600485b502511d262c985b68b6b2f8c4df8c9106b232d42da8c828c8f191c1ac8bd087f709541248c40825304a41fd82530e9232d41ff89ee810f021435e8089010e30d23a4c38902511af62af823e8c3b0ae4611451197d63e045ff43fb82520fec1c18bcd06b200221d9c6b107661e0a1fdc12900122f445b18b6107060d7c5e6412980120fec0948bdd17a614445e6861d17a2)))) (q (q (ReplayFast.packedGroup 6 0x3dea386c51b0e1900a63ca8e6900511e6617e823a854b06bc3d94029854a011c79a8047199a09441528795008e16040628d77049e2fe465380290f320ea45408a7b0d161a245448c0501c236640d38349150604d472989a88f3329ec06280e3038e26a45448939194900a66bb8bf9194e093c06282890f3216045388d69018a095c2778c0501c23664662834b0a36077c37d86f100fe00a40eb47998cfe15c407181a9037e071c5018a790d3e12ec3e2877b14ee1e642c58c1506e60e0c22d4ed5869214e476e42a5854a1e54734c4d1099e03ec6084e559ce20d741ad8e7b0a0e39a2680c14b202e40ba152c79507520a9263fcd411d7a0d6c76a437f9ce20d7473d42a5808e090c1288795054a07ec10880dd1a1a2fe468042a5808e1e546668f5906fe090c1288a0b01be29ec54481bd018a135405580ad1caa329c7f182a51eea31fa72ac0ad0156028426a868b0cfe1a2433b8e5503de01740988027034e2d1c0ac8a8708a629b272ac3871f01394e7ba8ca486ff090c1288289050a29e4501869f01be06c406280a109aa1a2c33f8689015602b472981d9194e3f8c15281a714be047c78e8a750bd21f1425d8a770ef21d8c20e83ad08ba0dfc3204e5381ba133c1c38f811a020d5c729835b1ca93e062678bf91ef7331c7aecd0d1cd20d6c73846fd8b2a1bf27acc0af0f291b9e25086e7139d3d0631587889e6b07ec1288d77049e2fe46b44f31886a3d6268dc3591b31061e0c3816e99af117c1c94c6f88e22f1c7bd8bdc982710d43564bcb9ef20eaa493c62d08e23e323cacd1b12691dce142828b124d01e60f980691825011e2688677008e01e482787731aa23d0c3ca47738cee413c3a8407989a2133c3b98c110ee60ea4023807919ae1dcc03a8c6f044601dc070868b0d12036465381a70a86141c6a884d50cfe19dc78a8445088e3c745e58233013a0c3c790c497072531be6a884d1099e19dc342822704c22fd42c181f705e63d141aa8f8b074e14345758f148ee7335c02380791aa21b0c2c08261194e089c2828f1507561dcc7cd8c6f2056324415a81811c830bcc1874cd7808e03743a8804699ab0a24145895a99670a241458964995b091c6f84a7382b23c5a03cc0470cee01e479a8935199a031453985051aa22fe40708cc51f0a01fc0068fe318b70bcc15a4a738cee1a145ef8cad180a3e2c286861f1c8e180c53e49398efe3dd203cc0470cee24e401f8f63209e01e40bc4939808e037449a42058d3a3ee2023c4d1099e19dc3428047040a3d8c0c78939044a35441308bf5047a0bcc00a82cb03ed24ee55a8273130124e67988204843f24ec1458a8e840b133c1028225045a14bc2838083198e3e041ad8f211965081649a8ccd18b606a40df81c7043e020c6a88bf90efe24e41028cad1eea0a245398a02995b41ac7084a73851229e434f85050a5e19fc33b857109761dec3cc858b04a637f43e28667090629da10fc93518b6071c66680831aa22f7c5fc821f0efe29cc7ba8e4094e724d45398cad0a1d30ce619825319aa360c1af8d7e808f13442678677008e3de48278f31044a08b428383ab198e160466b4f318cee413c68dcf7912834024498404789a2133c0238225045a141c663894119af28e47984941899e331c28382611e611b0e3618289051609d44a04cad995a17441684cb1962628ac2658b0e85c70e4414082e313b10e464d482e114f5011e02383910d0a141c666893509a23d0461e8d1b05910e462838505199a24d426780df1e820d5c66b8cb11eba0e447bac9a914f60b4c5314f5d8cfe19dc63e8dfc9e83133c5fc8cc71e633d047ba835b1f553a9e08e82b48723086c1018ce8808f3f2449a8ccd1e6213542688ea7008e0b4406f8f5d07213f266668935099e33b47078f5d06ba382c06f83569d4f1a142878ea705a23d7415782c89d4f3824676835f1c1d29f653e8281050a2c62619cc331d4d37f614482850ad229fa6a8cd511bf93c861298f208723329c61e82a516d90a465c4839105213f0e1d484449f7306d47e14faf8682143a7bacf751c393eae6fa82471c513e7655b827313053e6e34586890b02329c3b98f5482eb02540ba4f9393020a1c58c4f839f0638723a8cf43007e05d47a1868b0d1200fc0bc87509f173e045ef835918523e0e1298d549f03355c623c2531c5124e66f782531a9d24c649c828b04ea0a144984935988e1f1c14489349eeb091c6f94f7396322b3458985e70d3631827b8c4830ccd3336666828904ea0a1452a4f6d81be3c527b5c35d1aad39060d481c718fd33366668a7b04e229620f9c06903e529ce14482851e6e29e4501838706820e0c5ef8a730b0e11bc7204f6799e608146f54f5f9c76091c6fb405580aa0c9a799c5e71e6620127aec4cf17f2331c65ecf41197a091c6fd835d1be937f66fe82451ac5327e0648c9e9e8333e4786c24719d5354612982471aa127ee34e81b513f534fe0da832700aa182a68fcd3f1e1a347a653c199194e099249ccf41127209bc4a24f4184e60a0c52c4f39924609cc4db406780ce10941aa42a5854a067481442a58d161a2434281a7054a0b3a665cb01161e119c58d4b8d962609c455846c38d86258c138894486af2e346658356999b0a041378aa498ff2a2463f8a7a988f311c3e3893886af1604345868906ae3dac00a8ccc9923) (q (ReplayFast.packedGroup 6 0x160457c80290a061424342867709de142c53f8935099e306430f8a7b0ae229f429e82e30752232c463806b162606dc34d8c61194e2a2c25d8bf11ee6112c2f085e31612062409081230eea00ec2638bbb0e9a111c1cd83bb161e0d9c1b48f52814700a428185090cee1a1430f80a302aa0614208c41113b10e763a7839c830b00a40aa80a307520612208c2871245061654189d913ee27c40c2825d93820b5464740a38052028c2818509040b1a1433b861e8147028c143815514fe01ac014850304ba1b0c7c98601040a0494208894e84bb0ea412e460183060bb617082d315b909760148a7f02aa028c176825c86971a741708fb885db01ac0c282ed169a2b74169812518210bb607682e115b20494102425d8146055426884cf0b060e9c5c68271156a03b61708ca48147055453f80290a06142433b868504ba028c30f8f9281471b0c2c08af904ae07e4035857105da1044047c9630172129c0d988cb118e2b3479a8317024a201436b86db0e221d3435f86cd17660e6c1ce80ed011e034c1a5870d01461aca208c1830d8509761d4825c85db0b6c11381e31599097612e90090d85097601485030a1219dc342861f02aa2c4c53f806b00522c6412e80ff030a2b3212ec15516262c6434d8a7f00d6097420882ed183a2c22176cb1900d60bb42ff441182aa2c6434d8a7f036e01ac014850b0a120b6c56682ed1612049c25d83cb0ef20eb436c813f020a104458083df0f990bb66028bba84bb05545898a7f0052111c22282ed04b917fe07f8acc84bb2c642818aa50ae2089c0ec869b036e01ac54584bb03121dd4382825d0486091406e8d5285db0554552831909a22c6434d8a7f094200a428185090ae21a1416d8227159a04d47a2829305322fd457282310bfe0bb4602843285db0eec587862f0f860bb22ffc6010bfe39f2653c12717c23d440a149d388e232020aac28902aa24d401482850a0614244d186770d0a3ebc14285670ae214e44e883a914f127460db8da682ab0a2401485030a1219dc342861f02aa1b0c01489d1051624824e8c503051632cc11381d903c60d5c4a54155875205523cec1050825112e70d80dd049e36320aac0290a0614242b386770d0a0554225861f1965112e145828912c215c44908365836e1f220aac0290a06142434286770512055413a8aa30c3e275c2b38571162a14e40c282bf95960b6c734415594fe00a428185090cee1a1430f807700ea01ac2b38035018a05520c2c5030307078c11341558ace00d42c0869f09420a2428184d709aa1a2c33f8571044e07640f182bf137627444ed83170bce14e43e4858b030a060c0d481b10f3a1e4c1b0898d0efa1d4c3c389d31ed2336c1cd844b02aa117c1b2845b13a90afe2b3867f1caa06dc1448d1f0eee1e843bc87130db21a7c28485670a722b3c092813f020a0ad414982bf0cda15b41bb8389163a410c32a8b1108e2116c0ab8a2c806b00d46534a7f9eb224d41d48a7e97c3049c76e4a7f9e6e29fc7ac893500520a045f043918cee1a141c88faf8c3e29f25f0ca89037a159c33f856d071a0ddc1c48a91183e116c5f08a869e6f3d6449a83a914fe3d6449a80291626159c33f8f37145615b41c68377071206c460f845b16362f845874fab824a2eca53fc2891eb224d41d48a7e9f370a4c5d94f8183623f1a53fcf59126a00a42b3867f1e6e0a1453c8a03036215b41c68377071229fc60f8be108b629da7bdc94f050e2b327aec69b0e2d3b167628acc9eb300a4281822c9e6b258c56689d900de049415e81b320593b761a4841f8bca107a762c9c1194a2b6268fc69f0975336e34f84b28f9314e46d344c18916130a1bfced31a3d0d5e29c87c8808f0d7c1ae8e12806b09d41448e531caa2a8a014c35709ae011c01484c1006a35dc130822686af0dfc26b80dd06ad00d626b835700521304023824f0486094401a4a839506329e13a828913652a0e4ec8271136d0dfe26b8047048609440148ec506fd1e5665381a6873f00f419f437f89ae011c127824304a200a426884cf073e08a41bf8a39198e1e521bfc4cf06fe34321cfc4d1099e160c26b8047049e090c128850709a22a0c51c8cdb073e363a01ac4cf0b023b1460c825703f213bc2838223006a3b141118c3d0a0a01d406284d709aa1344345868901b6327c5b6898f1e2e05640d380f905693b1611682250a0e09842678f7a86ff331c1bf4e69962a30fc5654131815a04c272ac1b70ae2369a188c5e705b6182a01acd691b3200d41884e53851209d429c8aa69b4f1a7c61d84ba8bb7176c7d74d4981fa069a68dc69f022d30463508fb88ea3111c1dd84448983134426784d718220d5a01ac03d006a363a1abc0470ea213441ab85811aee1e643614357808e00a43a881f909a213bc267858304ae09446bb824f04c235a468d85071b1e00f41ab8c191b320c46386831103ad0d5e2678d1b0a0e363c1d584d10b06020c1ad8f151b3213041ab4d1b89a2133c2c1822918322fe40218f151f3601ea669c135059933166698d6f06ba35d21cfc39f06b636623e4c6990f91305601e81d697f3369c68d8d8e8f2b369c66d835d1b311d46023879509a2133c3a8825104862a042c18a391a1a0e7c72a4a83873e3d72540c581179524e66a48ec506b63b723cac6c3008e090c12880290ea2133c1c3822504c2) (ReplayFast.packedGroup 6 0x16040db80291e6e12c42be857f0cee1a144b5895109761de43b18fdd0e8225da0c6c18d01f629f207fc2db05c22b3202dcff907da3fd4014805b01fe0b6c170893d159903fe02d81f91ff20fb47fa80cf0962095c14e8ec5036e1b6c3bc87ab0d3603fc38b8c4d00da35ac148429d80b600a449e8ff480b73fe41f68ff50cf603140148cc71efe016c14e8c4100d603b42ff429d85c606dc36d87790e2612c476283cb024a3e6a02dc0290cf6331c7bf82e3018a15f4342829d0796310418080af00b601fc006823f0e9e0c342b743cb8d360f2c0768a7b161228ac0388df9028a2c021f6c0291fea19ec7fc8851036e1b6c3bc876305123cdc258857f0b0215c434283ed05b624f44498ac51efe14e43e48be10ace15a41298ac90b862b4249ec67b018a1a146a843ed896206dc7fc86db0ef21eac144869b00523cdc2b883ed0a721f242ea8c4d0ace15a412985ad20022b421f6c0291fea19ec7fc81b70db61de43d583ed1cfa21421f6c2890d363dfc29c83ed189a24f44494851836e1b6c3bc876305120a1479b84b10afe16042b8868510a229c429c87c91efe2f842b38dfd04a629d42e1c5c320033fec5ab45c38b42170c22381329ff70e2c24a84471b3d3fe607d8ff589624022151c4e909ce0a8c1509021004d36ee835906898df09441218dba986b15a434f8bc718de1dec3018c349fe30f1c24184589fd30f0415085aa9aef17142d543cb836e1b6c3bc87ab0cfe1a141e58d7720a53e660848f989fcf204416d88929fcb2344144891487db1a6c1448811118206dc36d85e507d93f5e3f282db0fad1fa63f487fb050e23223f4c28905161fa27e8cfd1119a0a1c3fe4fd185120a2c3f54cc790a22334140885e90a30a1414488508ee7074c0e881d52069087e3b9821e831b0634091493d8d0a04d449e84c7066e3dfc0e881d5059d24f62be857f0d0a0cec61f8f7f03a20b3a359c6b3050a0a2c49e45258a4a331a7e4c3490976054c7f04fc780320d4a7e2c21119f93ed626d84e10b05061e0d583270e5e1cc436c86e5030d3d065c784328d9704942f386ca88370d2420d4a8b951610c26bbc3ad1aed18263048f409f670a4c6fc4faf823e10ca7cbc43b0ba626b2713c3491c4e37527cac4e30b053dce1a984c69ebf19fc33b84990b86199a4c9c1b713253d662ac856e9ea707440ea82c89ea3158451c4187830e050279cc6dd0f5e14e43054dc59b8612f46e24f378a3a151279ac5d30c413b762a28d648dcf06cc373442b886a10aa765c6910b66181a754cf7f1cfb1a145fa4e7988de042425a8e699f6604fa6ffc1351bfe131a72ac68b0d1203c408e4e27897a375a70dcdc71b8a0f8c1c28dbe839307247b24d5183c635441644b5196a22f826ffc5a9059d2fd60f18bf49bf319fc34283bd0b8e16aa60ec539183935960f18d65026a30641678c3f098d37c61e085aa9b1b011408e4d778b5a16aa6b5c2e1036a1e0439983269acb078c1154bf5853a0b22217c6770d0a2fd2215c3bd026710bc215813306a5354e19d83370855354614e82991efe00847f14c3f83aa0cec2d484ec8e833d8c4cf818f03221d0421984310676111c1de84ec8eff403c0f1877e8e830d4c00a81e50e811d4e3a98fc4983b0b546264c0588ee11525fac5c10c3d18262f4812b0cfe1a143b187130c112fc60db81091f6a3e425ddce2706b6386a5a8c5e50ebe1ea43054a8b877a111a33dc1d303a230f2306cf1d0861182620e8fe5075a0a4c2d545d58c1a19ac304421d8baa12545ab421b843a086c33d4a7f9a523b2c1af8ea8929b120c22d46cd836211bc3664941813208f2463c8c71ebd195e0db81250cad24ee3718f80873b04ac1ce47c18f8205ba465c2e10f650e761a485e90739231e12182511cf1045e34a81168f9b0fbc21947c3848634323a7cd771aa11c4639783268e0b24741388920890f121c7e846e780de329a365cb510c0d034e36580d28db71a6c25d46cd9f2a12d232bcfb50969081614c8f44830704d4167412183561a4423880a3a00e195a014c6cd0242028c01485030a1219dc10289f7209e15c44918f39050626a40c18f7913820bf4184830713e20c5c2f389cb13f2265c34d81490c5a029437346cd8242028c01485030a12134c33b904f0d9a08b4113805d00f60bf40078041056a09d414582ab03062472366c2850516246a10fc21f14151ace5488283130518067cb8fba86cb37fc1228d64843f0a0c496418d850a087a090c0a31ef20482091ca8f05062602090c123014600a4281850909a60d94090822d044e017403d800f00820bf415582b4824300a428180a30242048c1b28509040a134433f8677045a089c7b18f4303c606340e0823d0896178449d83770712116c30084cb08ca093c1228df88c0325e41398aae8bc7178c6a982431ad5178e12782451be117864be82731561112e496827314250e6e1228d54872314e461f412181463de4090836582462502090c0a30052140c2848123024208147bc9009030b09d414589468243048c05180290a06159c7bc81850ae204840ec8226830b19dc2b882271ec6078c0d487c902ab0a2c13a8942824719dc82780a282430d5c14583651299028e09180a30242055414089a8824704840aa89d88243028c49a81550052140c284812105020e441d48ca5151104860aa80a3199a))) (q (ReplayFast.packedGroup 6 0x11c40528fbb05fa1ddc49d8a9a811f3d84509403580b6023c1d4828900b609d40998aa701a62a8c01a828904ea05541868a1082ab3e640a48303153100d654f85d9092a2d5c2b3803482670c2406940ff8ac208ea069c0d300b60ea404740d380b609d414480d3155215a401a40d38cee413c047c6c3030a023c7bc8154811f1b0c18481b7051609d44a486c3051609d404783071251023e2b486990d860a2c13a84711f761ddc3d082fd139a24fa02dc05b053a023c06989d913e20a1c1d4892281a7023c14e805b05120a2c4eb83a91241023e04783a9011e034c0c1829d00b616040148b4d16260a040da869d05c22a2409980ff05761c42099c2e10d3a06d459282a7168103fe5a68447166a0b8434e867b12163dfc2bf85810d0a04cc1e38b45030e0c34524408f83060a7402d857f0b0200a43428f93126a3f443f48f7f01fe08740478287036a1a744b481c3085625d4153c32717c21d9439841c383060a747c980d300b6087404780291e6e1fa47e88f7f126a1a142bf85810cfe15c40e185c51921070e143897112d2129c0da8f9301fe070c4bc82a7088625d41a78ca7070a3b4a0e1c69d036a0a1c18980ff030e24b418289550c5e0c9c39581c30f0d061e0848469030d0a9e24783c706ee1152047c685126a00a43f48fd11efe03fc3e3857f0b02095c2b88af912c601bc373808f1612078c09a8dff059e0d4c1538291802a032c7f1421d96260a1c4be40d3843a0ea410e802903060a742bf85810d0a3e4c49a8fd10fd23dfc07f80d3050e06d44b4898311961cbc3b187ab17c225d421589711d96070e2f38bf51ef5034e342829d03063e4c49a80290fd23f447bf80ff043a15fc2c08af912c6034c21586e7161103fe5fa80fe81a716040c1829d00521fa47e88f7f043a3d642bf86770ae20a440e18f9316362c042d98af912c602e40d986910922130c037844307922c3c665862b057e094c0698652857f1a4457c84a70c9e32fc6a38f030f6e30642d08787098e179c566429183060a745808b1b00521fa47e88f7f126a3e4c3428a2b17ea03fc1488acc843b060c14e805b0afa15fc2c080290d0a2d345a78b130d220a0417081b515120c9c39787ab043a0aee38987631212242c7bf8581164a2d342be857f0d0a2f845a08edd15b2179c0928fb3057508763488b350b663b2c82985d50bce2d042978d6515b1060e0c183a9030619ec1ba8289053a016c46282bf043a0a2402d829d162a0afc01481830cf623147bf83751e6e0fac29c82531ff617145ab42bf80520a2414e805b162a1a642c08af7050a29e42be857f0ae21a142b38f370a72162c3cb876317c22c1c6b282be83070a2c144829d00b615fc2c080290d0a32cc49a8fd10fd225644b086991efe11740c1842b0a722d444ae4183853a0a241458cb300b625841ba8183061a24aa0c1c2890516256c01487e91fa23dfc34c89350d0a06ac08483c1192211742d685a30d962d4c4a5895d03c6060a1e0c28905161a1449a80290fd23f447bf845d0ae2159c1c883c088bb0b6c1e0cbf512950dd6144829d00b600a41ba83c107523d6458a80af1e6e14e45ef43eb962a3cdc22385391df10f061ba80291eb20a2c144829d00b615fc2c08677196625644b089670ad20f047988f3712ba0d3c76a43c1853a0a24145837512ce00a43f48fd11efe016c4b08f5905120a2c4ad8569196619dc2488f37131214e42218eff0792119c4af437585120a1414e805b00520f0433d83750752160433f8685162a28a44628a7915ee2c5c34c8f7f094e15a42e38bf515960b6c09283eb0c5a18ac5718fe916190fae2f383170cfe15c434287870f121edc3898655176611ac1498df116190dd602d829d05120f041d4867f162a28a458b8aff035604242d9847317ba1ef43df875d0dca0fac0b783ad028e052c586845d06ea11621e0c02905160a2414e805b0b0219fc2b88685196624d47e887e912b225844b3892b0d323dfc25385ff19aa171c5fa894b062e179c16d830f054216ac6fc83c112ba18244af45ff835604242d9847317ba1ef43df875d0dca0fac0b783ad0292052c4a9895f08ee19022e1cf8b049e2fe21f6caf317c10a463488290879709441278d4c85c71b04386429d81f62a02148c1ab021216cc365418d9c52093c6cc405b80b63fe40c689f704bb0a244ed418d9ff2016c014818d13b20a044d4825d103e2084754418d9ff2016c0148f37050a0a2414589a31022203c4908f7f127a26ec2f3818d0a720a2434d84a10ae20a444c68301061a271c4ee856914021e4c2c54291851215c40d88c350f9227742b382530b8a132c5ab848313a906362f385390d3612c42b8839118c23a7c2b385690362111c4ee8f5f1319048e0d881491a3e3c14175405b8052016c0c68913122a3dfc0918b1914fa39f41768ca48247016c0c684b101f6160459480291e6e15f42bf86770ae21a1409189810efe02e456e839d0e822d0a0c6c58100b606dc0148f37096215fc34282890d3e063414888cf1fca32cc57d8f7f09761de43b1893d159e04947ee8b0b045a306414e8197036e1a7c25d87790db201ac09f81050eee1e843ba871f01ba0b8c1e48b9d1622126c8218b1c85c706dc33f8a2d1cf22c0c6fc829305422b9c4d08f5b163a3fc4588429d951610ca148c0fb00b606343bf869f0516) (q (ReplayFast.packedGroup 6 0x295a0c6c4c70889012e025818d006905ce1308172831b19dc34287c880b736cc09e8e0c8097012c0f483a903f219fc33b8685079e016c03b8447087e1734654880f061a199c1a2851d04460c0c66982eb04ae160433d80c51fc630f460c8085003a00844d5811d1efe0f1c2c6818d0546094c1288d551ab2353c6ab832d0aa6073428d82e2831b06341f5832f039a015c386870107da363c1278e1c87db1cec1f6824f006e38d46db80eb0d750fb66a68f3f1b550fae6b4824f1bdd0bae03b804b03d20e9406c80e11f6a395430682ea80b70f3c025805b044a0406130874e80b70f3c33b867f00960ea40f484470b9a199c241805b074a10ac7da843f0d0a0fac2198f8f02020baa1e7c04b0cfe19dc1e785cd18f90f3e02583a903d2111a1e3c48305d616a41e843c19aaa0d6c6ab436d874a3ed2175c66305690a8e27c8ec683d319fc33b85d918d106be2eb850e82071f34222404b878203140258103004200d4407822306063f8a08dc6c10c81040e1e0804b01c201dc03a80c5070a0e2433d856d075219dc82785670cfe15c43428f7f17ea17141868303006a203c310852f044630f47f1822f059e00741b68137086e108472a881f0526046c08181af0b42369a0d7ca2915fe275c22e83cf021206a66ed83dd1b99046e0d7828902361a8464784bb03d21f1c3ba814905d5012e1e080c5071a0ddc1c283890cf615b41d48677209e15642b385711882307c21580e30352182429783c70b9a0c0c0258021054608fc80685e30512228c1698820809719fc22d85590ace012c04f832584c20892081c1030d9907a655f82d31395046e59a881913e229240848e1a820727641f68a2a80971a140f48f7f0a5e19fc2b8823f1fc60794081804b020a046c15685ab075a178c19286cd1b4e28a45868ae308ba052c317816f1fb2113a192c289064a1f1c40c84bb0eee1b8c4288b2f15da37644f548518296119459846cd94562c045878b1302961b32304c80f00690a8e40888cd13a22312081c67f0d0a3dfc01382a30b5603dc08143c18cee1564345867f0d120e947da83c10c12160c5cd8e31044d207e33f86851aed1b0636082e11fcd206656c82d313e1203e33b86850fd3173430f47c98b9a18823e3c99705a62882098c0ab026107a67a981e88f870ffc22344198bca10620d7c5a1036a06bc4ca43bf888e0efc22247c18f821952306c60d05551e5e5e38f051fe5190632088228f2b16cc23689c88f27052c5f2478980ae07823aec4731f991d063488f2c86c301bc29c85e5024e0d8238bc4a50bca3d3223ac47518251c4677e84bd1e051c160de84ba87d70fac60c8224820304041e846e7807e01ea36dc6db15b60b8416d894a8db7259449282d312a11b2e34e8ca28d833f9c16a880a8c83234416988a48c1b1a2c34480f91a9105760ae8a7281fb075407e8f168c13137c27285828bff1a7419345e193820b544ec42ed85da29822d1c69d1a7d16860de81b1036e2632003c51b000d15ae2b0824088bb2bfc2348b0c8897141c79b442b831e32321f6c10916010fae0348b8e8793354c30643c78a063cda175c71f05d50f1633f868509ce16ac1e28026878313747ca408f8d1619fc3448677011d0dd67618f0106b23b6a04ac5391a8a3b641ad8ec08127025404981a6859f1a2c344826104c61e5207fc68b0d1203fc4a08f4880c7018c1a941c38f8633e20b9c5610479055665e824304a239ec738835d1a19048604d81a6811f38c40fb405b8a3a149c115403580b600d433b81c3209e2a0a01ac121061a070c090808f04e200d433b904f16320c6458d869102aa0c04572862d02e62c4c1188271059d05ce33b85711e622c241d384a50bca0fb457c41558cee413c58c8b1b160216cc1d48b13054e0c045724121811e09c433b81c3209e00d458c8a2b00b60ea40aa8b1b1626048458085d90cfe1254333856b06062b940a4823103560e94250831915f2160c05f85270db61dd438f86bf05d6047c092829313162b320aac27116260484580869b035611c415d8fbb15ca1de43bb87630f4205545878183075a0eec0b18b088243048458d83031f32052457241218d363e443bb86e308de04240d585b30242094c0b942cf836e1a6c33f8571074a2be47e486db16121dd45d3871f1faa2c3a15fc01d0239023e01a805b156a070c1d4808f156203b455242a78c5a2f620c3c2e1030d070e15381c304e609d449142bb88e20ca4167872504a61b947c042a780b6070c15382bb1ef226d215dc91d054e0c244dc82bb060e261a15dc0a508e22f1c3bb86e31f020bf44d842a78e0a09cc14389b28387016c3618f7900b61b0c0e182bb04e60a9c183892e854f0a9c02d86c303860aec13982bf13090b3e1948f1913990afe139897f178e1dd438f832905fa255a15dc05b054e1b0c0e189471ef2016c55c8ab305760c1c50a42bb814a11c45e3877705fa1b8c7c08a9c854f016c18486c283873de418481c2853b128463588188387070c01a805b0cee413c2f041c3806a016c33b81c3060e413c22541c3811e00d433b904f0d3606dc139898308e23eec3ba82fd0e3e0ca44aa418588ca052c6d8418388fa19020aac4710d36132c129902e811f0c2404741339b5a091c6db408f8cee413c01a805b011d034e23889ff139d023e33b808f03562ac455b89450d36) (ReplayFast.packedGroup 6 0x2332540c5d9081511ee23d815694fb17bc21c8d5294f718f44614a75889234ea31ec339067618d431e4a73890a055a531c581066e0ce406683a094ab0cd419d8e8b1d360f747524a49866e0cec52483591d9e0f7c6eb4a499dde0f7c6f14a299006006c19a80130fb201ec037898b145234841ef8ce494530f6c1eb8cde93170cd419d8ce11a720f9468e415782ae115a29ec335066e3b04690835d1d5d14a619b83390ae215cc1d088d6879f0cdc19c80b701720f3a212c3370676049409383e19136131c47343cf91ae1c0c43b418f8be20b2c0c78f64878f125420943478a1229220edc29903b5081e1d2852c80bf017c29683a50101054e0db81bd13b1017e0a9805f20362e3c13580c50101054e04081f302a6294c0a980350636081c1a3852914c5081e0e2831b040e12c40a9805f2096189c3a78f15047a08e4222842509b2306417b8b8486a714a42fd8ac0868f2d8c1a98347099e298a1a9c4d914c50d1e2b786a71315081e02f904b0c4e081c0a981f3068e28a41d2835309b208f41d4826f049e0914559853d1bf50d1e1e383a7068d0f1e825805f06a6136411e84cf02a6189c0f98a53061215bc3a74347951209d452b42078a9a054e0a983a5189107a623881b11f19054e1038a4303e601ac1a383c3079e0e9451983b3078e04940a986250d1e1aa40f481b707c2295425d4153879e0f1c092843903d206dc0a94a718f8e298e1d28c18948714a42f78ac0840f03740f98a29049e09141298a43209640f46f382071bf528a653181fb1451298e6b382131a9d29563ba82d30e9a29543048a7082a70f841698f7514aa29c468f81530c1129862ac855b0d19294e5298ccc94bf049416d905494a724d401a8a0e94933dfc276855f0f1d26162ac855f1f9517261408289151108de11b857d1f9516f62de85c909d922963558984901f203c65988a49487290c10382131bdd290e72181fb1cb528c61358a2f80523d6204cc55f013128a61038d60944f393412c8e5e9443165414b4a159c7a0acc6d940998d7a08ec04c826a941f031413549ff8abe2db24fbc04113af01744e8c22300fd273e369800093870b6c1c849c188d634024ddc3e3179d26ce1d4807a924b13841e8425d93ee0974145892484bb27dc07d825c934712b47fb43bb89b6134c2a541838776060a4d0c5a50555267617689f681ef010407b4995862e0494375498d8f8e151a4c5c6590d19048611c8099024126162f8862484130cb41044163875e058a4aec0ef12b905c60778170930315cc1ce497f8a82150c276497989be135c2a249779d123a641ef8dc28ec31d84756490989b20c7e268854483e3074c484412d863e04b46a481db8be20b2a045c4e103e1000e04586f100061bec0ed49758c3210f22dac5b5181d057e25684af02bd1dae1118a2e8b6b1dac12785b48f7713fc5b382e28ed7094466040a38d2a028a3b0ced707ba3b321dcc593077119a623881b11391173e23387ba898310ec260444f831e3d8a20ec66b0cd20ebc20e844f0ed61d822dfc5cf0b7e13b24b8c3210afe1a324b5c2af1e89057e290834e82b7057c0ad45ff8ca63fb42ff481990322c4a0adc15b004d25a616d8f3282c305847ef463d8906115231cc6390c7a13b22f9c0110046047215fc00d057d147e28f85f309d9259e1fc8f1e8eb71d6c3d14965842e2f5207bc0f7004d257e0c7842c92bb166c14a436b8aa60daa4adc31f0be21a32296c0690a5925662f7861e86cb0d9412782431af1255e78381f692a7398c733835d1a0517de6c48d9506b2367a023c5f7008e2eea296c52d06a517de67b8cef06b233c2218c5f70861254617c9030928f0d24591459f869228c22cec59f0b3a1a32327c62b08ce193a2f6cc6718ca069a2f5c5ed0bd613b24a0c6ab1ec1107e093841e927b06cc819454f8d3e153a49dc6a30ccd24be2f78430925715741b8491d976a1512489c5a7004e3ea402e826a9213074413648d186720cd41c948cf9dce3c042248ef291270ebc1a48ece903f224c143881e9127224c4ad48a5850e2602449c28912e1207e66a8b00901f32cc58c47cd89be3f1a3e3c4cf09b215ba366c55b0add044e0828fa08223044c004410b8a020f7c0758a2280030444000810a8d771a7c34a8b1a84ef11bc2308a4283d309dc0f4466389fe2b4a320c46113850d162b083448c1b0b6c7d546098af63f82097c5f3025d121e31a8486876717ec66941f38a5a07ca199c3330765149e6c18d8106b235fa03cc52700f1178e2ec84128baf198415a45c59ca207f470b45a9836e39a22d0c00f002e01fa27cc01b00fd117628e85070a910fb647c8901075e23b21f5caff144e119457e43e19a36304453d428d941e16ea13cc169021e0014054427784f209dc1468ab083d307a453c43cf9352268c13e899c878f297c529827d14c50d162938c208097012c01a880f049314740148548844338446c282491cc108662ec85cd088d08266df8dc707ba37020ffc1ff041233dc674820b19d90826104821703fa33fa104c3451a3107fe0ff8221041208546f641ff83fe37a41068e0e83ff08640ff8e4e868b080467d432d865a0fa41ef8e9c865b3a3c1f08e8685d70bac66f8ce107ba339a175c2eb07d20f7c69e42eb9a4e0f8468e42e38b2616e2151c51d0a06152213ccb1304f22a8a0f4ca8904fa))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc19d83590a7e3b3473684c901de0a5e11f82e9052d13ae0e5801b00420cac19a84dd066e0cec7568eb71c2e03bc2cd85c50cde0adc15c8e5109d607dc11180a71d76090c144851709ea399429f85510f1919be19a85c51c2e0cec75b83371d5a072c4ae870b0e961ad438d836905ca394427c82231d76145c27a82890a7d171619a820f1c2d0b9e33782e70b8a1c3e7d38281014d17161738595066a0cec2e284fd0f8a0ae40fe8e2f12ba1c3c3d28b808f8b083c6f542e78cde16542d682930676218431182b50f8a0b9c27e87c91bd6395c60a83dd142d1f264fb81ca85cf072c19a82e68f8b0a4c0ec82b9109a1e6e2f882c88cdf19bc0e58335066e0cec0fc879b1d5a3adc75d82231ca20ae438ec71d12b91e6e0fc866f0b2a072c27e879b07ba16dc3cf87a50e121be44ae82b9182a37ac1118e388f3707e40e5833706763b347178eeb007a088c0eb8e570de20ae437d83688cdf165419a8337067619bc76683591d6d1b1631b8e168cdf16b429786230d8a0cdc33783dd06b22d7c71187a50df22cda337c1cb00420cd470b824f1b1219bc0bd90368f130cd419b8f4a8e93029c43b471d8e161d2c1b446c58666299447746a789aa13742a5466f81ba072a27cc1cb002613e231bce2306b238e229ac335066e0cec3b083591dd60f7477d437f867638bc1ef83dd14290b9e4fb8e50842301ec0e5c1cb09aa0cd470b82510486093c75e8e651b1227fc181859883f71a5406941cb866a0cdc65c85010a6a072c1bf84dd067607ec69b8d17041e075c37886f50e121e444ae8d0f042217f452e82b184a231fa108c33b1a6e0ab415783330e92350a0fdc335066e32e4280853503960dfc19d835b04223a540eb8ba10dea17f43c8871d05ce04f46ea82b3055a1d8476b8a071d01072e15b8337066a0dfc00d84dd06760ac465c85350a02072c1ad82111d9a3a0431b81d70b3607dc5d086f5014e17f43c88e9505a6042c6ea82b30ec216dc76b41cb866a0cdc65c85010a6a0ac415b801b09ba0cec69b8d0f0b36072c0fa81f703f2029c0eb8d1705aa0b4c37a810b0f22338c1598b811a85072e19d8d3701de166c19c8d33066e34b40e584e3065607ec67e81d700ae1bc435886fb0e120244044870d052e341c66c825705d22bd2158c335066e32e401e8501067619bc1ad8d371a2e083c0eb86f70e761a9c15886c51a851a9e01e85010cde0d6c68b820f03ae1bdc39d833b1a6e0cd46718db5067d19be15b8337066a006c26e833b1a5a3b3465c82110c6e07dc74a80a705a6042c1568dd48c6f0cdc19a837f09aa13742f1c2250a9114d6018803d19e507ee7b381fb1f8914c619c833b0ce61a9c22a8906897319f43398620889b1a8c3e443698a361e22199c3350676372c75f8de107be3bb20f4c8a7098e23f20c4cc510f1502f605e88cc82db31443df40bd814e09d443740a7814e1fac55280fb11a602f4454862d119a20cc2b481e90752231205ec0a70fd62a9407d88d3119a1a4c19d833902c2230c419846b0ad240bc3df877d07522f1c46240a78fd6029c353904e814f29ec0b68389154a20cc24188c502da298c45e814b08ca06c42b384a7066a0cdc19d84b50eea1e0425c88cd0ae61a7c6d385310a6a029c75c8c7b1d5e11341cc83490f0e1bac46085df1f5d029e25c836706d211940d884b50ef21b643e9833706760d7c1ac8ecf17560e340c480bd1b2e204409f80a715de0ccc39b44b988ca06c425a87750ed2159c19a833706723ad4764879b06b219bc6d388cc89070ea43f5416d8fd60ea40b6447988f21bfa0b6caa51066231419a833b090622fc24a88d10dfe028446184650296233434f816d020a178a241c483154a20cc3f580c50c6e0284462833906760e2c46684550d3e1f144614483918a2a94419846f0362234424188cd118612e40a587770dc620440848b3095970cd419c80af09360e4a552c02109c62a94180823e954b1fac7e584d509c6012c2b780af0e9d1fae3f58aa515a62b2a576c0b30e9d2b2e56583070516210a56ec307105d2b4e3f58add15a52b9640d816110192b4e0b28021002602cc26a84e315a52b7618487ea95b70cdc19d8125024e2b664508ad1898e23d2565cad10ff22b2c24887d895972b2c010801302ca02cc26a84e30c8a2b4e2b782fd0042138c11f874e95a31ff418387d90362117c34f8fbb0eee1b8c3d08ad30fce0cec19c81610fee052c0d8845f02de410c5684ad38d3e06c422f814902de2734568c801092a1fc408487d6939b15a44e64acf8fca131c3fa44b38d3612ca565c30910012b2619a833b1dea3bac1eb8eba87231ff429c87ef0ae6129c19b833b158a0d243fa84c70fca179c18b85390d32006c19a8013066e0ce419d8fd70fae01ec1c88311012a1ea43c386290c92115440082ff0fee18bc3f34ac5866a0cdc19d8ed91d620f5c7684aa58fd60c1c5524ac19582243c34f891495831a6434d890a957f245c4728919104a0d8447e4ab9886e2a62559c3350676046420642218ad20882552c7eb0042004c0598aa4955320bc263883a8c6f0084271867f0c6e08fc3c746ff86720cec37f4aa5866a0ce41c984d509c60c242b74a9f953e11ac23888fe953f2104231883e953b2a74239847111d52a7641c846d108128a65148838953317bc6a94a8b8232104a3f5c7eb0516) (q (ReplayFast.packedGroup 6 0x53447f847d08ae11540a381970cfa18a4219871711e9053634881ab15b6166c19b833b094618ac0a5818b1e5e1e2c45085e515a1044e05c80b709f103be0e5801b09aa138c009807b0ade034e06e8f1480ab0594010801300aa0ea4059405589aa138c2b78335067212241c9405186720cec572404f80a203bc027805501a6044c05380bd08e21a540d88fbb0eea1c7c0a6887f05fa0ca4459414d88e21a540d88fbb0eee1b8c19a833b08fa104c22b8105028e05ba089c4710d2a06c47dd87770dc60cd419c833b13a60b84482816108fa22e4089841281a711c434a81b11f761ddc3d0862b0296034c1298654820f0cdc19d8897098e2362073c33706762b3a028c0ef009e11c434a81b11f761ddc371805500a2206c31584710d2a06c47dd87770f4219542b4882080a30cd419c833b02c211f44068413029204140b7404f80aa0cd419d804f020e200a027c055066a0cec02781071089013e02786d90ef23aca027c0ef00aa0cd419b833b009e131c0288107096220ec093905500d611140e5405185c2029c05e8307105609d4421404f809e0b6c56e811a809f06dc34a833506760144209845f1f761de43d5804f14be125c4174051820a04640a08125105d013e0db869509420cac19a833b0e26013c073814d024a179c3068311057a050430381cf01d213c4106851900a204140168f3d08261b3c22f86fb0e121e0c7dd8b89031a1dd42bb8a00829b0cd419d882f020f046424b841281cf165c2d78606809f1c4c0db8335066e0cec0278141024a20bc08c806d9b920d6c6e9404f836e1a5425083d506560cd419d8105005a104c22f8fbb0eea1e0402780e7021e1b3c384814d020e05440a7818d0fa201b4358418d8bce18345108606829b0cac19c833b02c2120441887cf105e05345be82bc809f1da422f802d07aa0ce419d8fa3020e05842408831021620bc500860b0c1a265415e825b0a2603a4027820d03be043c3698700820f0cd419b833b113e0c441ae835f1d5503be0c6834d06720cec077814b0292241c0b088ba81df20940db89190d36063422f8fbb0ef21eac38986d900aa0f5419a8337067607a4082810714ca0ff420b84c7114e0b6c3068a5f062214dc077859506ba0d7c2dc8eab158e1e7a1fec4b1088907a60db869b08be18020c6c825014624640db805509620cd419b833b0816104c0828eb30ef21b640a082db031a229a051c3370676049c09281e880ab16b405188251232015475987790f561bcc07740558146246434d8825036e16b426a802109c6211c02a845f07fa3eec3bc87ab01de0b84053823d0ade231a02ac69b036e128419b833b00aa029c05e888f06321c343d780ef05b6229c26388fd024e3acc3ba8531030a02d405b80bf10022394789904e8a630c64483853108ae413c0a38801016e1afa386c77d1d6503be34d8337067603ba02ac69b036e0cdc19d82e100aa03be3038af101db179c0f440a381da028c077466f8a72228a0bfc3370676219c263887a82170cdc19d85e50bce2aa2077c5ad01de1a5425884a1066e0ce419d8471153e200c422816108ae11540db8831028e065c0cc867d0c5219fc18a83a1086620dc41d81270bca01cc41580a711960b840bf40738af601ca077c0ef017a0ce419d866f0c5218b4315845505fa22ca077c339067606f47d289c90eee1e04314862b0f421ccc22a810b1035028e2d6845f07fa03bc38681bd01460abc1288e048e1b117c05e847d0cde0bf42e240ed8b5a125c0ab870d08c6241440d80ed0d691c363868fa50d691c360ab86950eee1e043d087330e1a06dc35a810b9196042c482470d82ae206c31586528de70b8435ac30701791a9e47984c7113d19be33489c9036e200a185c30b017918de3508697122109f6441827d1215031e06383a08b8b18b431588b28b370c4c18c80a71105154647f8161116914fe11e874e8a2f15cc2ba84f991be298c44144eb81721fc2264c8ef091a2112173c28f04fe0b9a1a6c497092a211a173c0a710f50b965318876852f22c40b088f2821718ac34b865281df03bc1c4810a84df090c1278d7082170e2c78a40ef800617f40e582b309ce13540108335067610342ee830d0cc22de4468400381de000c19a833b1c1a3a2474c8ea30a02166c1ee85b70f4a1be407a81f909f103be159800306763a642cd80ef1c1a0cd47448501066e3a540e58021065625dc0858a990ba6239c3c4826f182a215c378834d04461bec2a88e4d144e1c32137c28104de1d22085c33500060cdc7a5800306763a642cd80ef1c1a0cd47448501066e3a540e5802106561a9c0fc8223182a3934378851b0486154472f40038006042c10782031bd5042e00181f90e1d03d62808c1480070084271833b0216000c05382e5047a1c64384895d1c5e090c7394003821613ac0e5801b00260a24138800301ea0b9c4e8829685cf13ac0858271000603d40e5801b00260cdc711835913a238e2001c3370676000c717871d1c45000e280803d0006305207ac33b1bd6395c280895d01ea3052085c2b705720b9c05382890216217a173c02109c63c4411e8deb04863922085c2b909d60b9c0e5833b05a60a2426482231cb237ac72b810b056636e2264c3370c6e0a5e01084e3067614041218c150de21bcc38486b509923bac73b80ef0b360a5a264c02109c6) (ReplayFast.packedGroup 6 0x41e027801b0026110c10840e7829a06240838ba1091e0544251818d066e0cec20b84c7053a039c152c18d009e1fc4476889b03671a6415240e78036004c03d8395062a06cc3fe839101ce3f5c29c80bd0bce168a0d9c0b9036601bc17388a3024a0b6c809880485cf0cd419b833b0a72025469183d71a750a76410828b0fad041e0a683a9053a0e8c0c6804f106e1fbc24984431026238420b86990a7225a4083429d831205340c6804f00360cd419b829d11ae11a424788e1174214e404a8ec12056292214ec3a3029909ee0c6804f066e0cec1854189831a240434c804f11d2053419b833b0752123c1d187f71742237429c8ac5069223cc263889f12d2206a0a6c18d009e0cdc19c833b15820534476890b1202190423088f9098e228c0c485710376029c443857b11c20e840ce8447085906ee16a8c8083130cdc19d864111f2131c45185e70c5e1284230831503110536560804f037623a447f814d11ba0e9414587f6829b128418a83370676053441f81b102923e443c08289014e21fc05f881b17ca265435341bb95820c540c6804f066e0cec251862f0376015447585170f161d9413d88df053a228426388f5075e0d2420c429d89462b0428b818d00aa1e1c3d48c1d090109ee1d287f914c609fc44141bb9582063402781bb04f60e9414e85730aea235c439864108c2029c08382d51f4a1de42c289e2853b2b040c6804f066e0cec173829d061717942f383e0853b18bc25183150f0e0a743ba88390e0a0c2a173cac1037609ec172c18d009e2e8422381cb01ba3c5429c8389159109ee31784a3062a063402787f10c82118407385e704f61e1c3ba84b284f715cc2ba87ef14c61f820ddc1510c5e128c18a818d009e06ec2a7877504f6179459982e484f709ec0c642e58f0e15cc2ba82e511ad09ee25182e70a9e1e043ba81bb066e0cec13d834b0f0e177c219811f0dd602dc05c8310869715cc2ba8311820e298c0bf427b8a9e1dd42f387870ae215cc2ba827b051e029a13dc54f0f0206ec19b833910e60e8405a8995101107a619b833b0bca179c353418d831a222c13a8914831b245414480a6829b0a24185411b888e013e0a6804f014e0634445404f829a0c443ff804f11c6298c13d888a809f053418887ff0172013c08d890e809f053418887ff1046013c23f89050036004c19b83390d4a122c1e388fb00f601bc1a481e91a51046e1898323029a208c027847f120a0cdc19d86a1191e046c26383fd11f61e4c4224311829a0ea4487818d1116029c1918c8f0f7205340c6888b014e0c8c027811b03c6012c507418d831a09c405e418d8612013a0a6c49906220cdc19d818d098e05341a5832302360cdc19d84c70d360cd438287790f56107c2d68413020a12344058c1d104112360de83370676131c34d8c99023e0494219866f0bbe1b2a20fc6070baa179c337418d829a013c19a833b088a1254540414d89c613740a6804f09aa139c352848b078e205c47c8539031a006c00989b2831b013c352848b078e2e8423f83a906721fd40c6806f1a690f1e19b833b086a257c261434b829a013c19b833b00aa23d426388a1103a0b6c560890b07fa210479c881d03560cdc19d84c7114204940278335028204142ec83c6818f0cdc19c80c6829b105c02785d9029a013c19a833b092a1114205414d882e0d2c027848b02990d2e0278127083e0d2c240441f809e123436b86dd0f5e1d7c20f85e509021a741708a18891b013c2ec8127066a0cec2468499170604141e344998902013a246c2e109030c2405e447f88fe1bfa1fec499066a0cec2ec8a8a829b1bfc00d8013075201ec5d0814d09010c4624a804e81db0cdc19d85e501d9096e19c833b0f0e2804315855083bf00840098aec822715ec7e440ef80aa166c28b85390175015619b833b0bca179c56c404f809e03bc02a88410232242c28b8911121e1a442cd8335066e0cec29c84971566055c209844511fe16b426384a30c5602ec2f388a081df0ea402a801b002601ec0e5843507fa03bc40187d91076044c1d1883681df006c009807b039610d40778311066a0cec23d8119091a077c209825b090206cc244c3a30fdd12061d1881287fb006c009807b039610d4077805506220f5419a833b0992208c42287ff023206cc12d841286231a4c348891484b711ec0ef83110b5a096c39687a10ca20e8c2b488e0869b129425188f286230c042e242a58a7225a212dc02109c60c1c05e8301064e08fc49a8f09201a046a0efc01b002601ec5d0814d866a0cdc19d814d031a0d240ef81e9054a01bc3fe825b0ffd0a9619a83370676208c410825b8a7202542248ed083d30cdc19d8d2f089234aa0efc7f71202206c1b08904831b139c26a84e3066a137419b833b102e23ec3fa88f911e601bc29c8a750129053627384d509c6137419c814d0692205c47d87f511f201bc29c8d34829b0cd419b833914fd044e03781b3194e0b842414055809e015448880ef875220041d180ef086a2afa02ac04f00aa207448781130ff2063444183a511be02fc2bd814c831b1a4419b83390676298c05388df029e129c395872d0f42242c28b818d11fe058423e8455116a115c33e8a01032e10cc2f288f4831b11ac2b4902e8227044c0a6816f8a2e242a0a7c2e10549053634881ab15b6166c19b83390676))) (q (ReplayFast.packedGroup 6 0x28a2036c2a5066a0cdc19d898b021201b202ac14f00aa24440c683370676041c26388250752245c45381b3100101560a880a300aa05fc23981bd01de015405d81570146063419b833b1202041c2b984c700a2270c44f40ef831a055c25386910c56139c26a804f0bba05442d9805508ce062c05d864f0f6e062407783970f0e179c0a68ef702de06ea0a6c18d09ce135402785dd02a216cc02a846701760e243884055817605440c685b30d22053c0ab84a709ce135402785dd01460cdc19c833b116a166c02a816111fe119c327816d0f6e096c1cb814d07123ba205dc14f02a2028c19c833b02fe119c2a8817f02a2119c3248473031a16cc3488157094e139c26a804f0bba028c5d081bd03d224042b98539199202ea0dec3390676058423d883082ff05440c685b302fe139c26a804f0bba006c19a8013066e0ea45d0807b06ea12f40e541bb831a0ce419d84bd174219bc46741b986720cec14b418b996e12f46614189866a0cdc19d8761097a3b6a0bfc151031a16cc348814f02ae129c0518339067622d42cd805502c223fc31586530f7a1edc3d5825b1d9615ec44180a705c220720b7c3370676131c027844282db3b6c1c48ede829f063434d818902de054423684b30eee1e840a7866d0ca5053e19b833b029e131c0c6815102de11b425987790f56062434d84b109ce135402785dd066a1814297844102fd053e0c6815102de028c0b68891029e20320b6c18d02a205bc23684b30ef21eac3be869b02ae129c051816d062e179c0a78ecb05aa029c0c5878b0c5601420c5c57b101105b619d833902c2227c0c4818d0d3605bc0a8846d02da12ca0c4c18d02a216cc0b7c1510962055c1ca891705ca0eaa0abc151031a055c2d9816f11c9055e0ab815109ce135402785dd066a046c5d0817f8a6a3afa0b7ca63111e0e94400827f122d05b63bb862b02fd055e0a884e709aa013c2ee80a3031a0ce419d83a311c22e8447288ad0a7216cc0b08efb11ba12f44674151809e054446b8a63074a21dc3f8827f11d905460a8804f075223b43f8828f04fe1d220a8c04f014622bc0a8830110710546027833b0672028c457816111d2128c0c688f10d2223ac23184b30eea18ac13d81570f0e1ddc371876909ce13542ee81651e7612740a8415786260c643a44151809e0cec19c80a3115e0584474836708c61f540c6832b066a0cdc2bc83971d5e3b6c2d885af0f06214439b8f3e80e70c64039414f8bce05ba0a6c33506720cec75a8ee107ba3b92077c3391dca12f477140ed866e0cec45884c71121039e1448275014e02f417f886a814703bc02783370676041c26383a901460a9440a40a381de028c1d483370676041c263847b031a03b4241862d06461b0407381b9036a1f5a073c5b30d220c9c2ff872f08ce1eac0f48eca8147013c0128013023a028c027883909ce135407385dd031a0cd419d8803029a20bc16d8208829b028c27384d5009e039c2ee883906660cdc19d84c7088503be07780a3031a03b4420804f10720544053802105d2138c12085b309ce135407385dd004a0cd4009833b029a39d473583df023a36f20a6c0a3031a03b4420804f107205440538231105503be027814f02ae053407788ea829b053c0ab80ed031a013c0b688e908c6053444d81bb0d6905b60c680ed0d2218b42d9846d02d905be16d8992829f117c0c680ed0d2218b418a804f090a05340b7827b11d6226c250814e82df12140c680ed02de03ba0bfc7a10ca505be22f862d0b661a440b6c16d0ca5054631681bd0f2903be076818d0c5a23fc251890b0b661a44077414f829e235c62887310f1615ec0c58876829b063407686910c5a0c5402783370676131c1a6814d04f623ac4748151029e235c62887250e621e2c2bd8877014e1cd416f82f110ae08bc806414f94c60e9443b87f111da153c2ba8f76829b0cdc19d84c7069a063407686910c5a0c540a688f500aa23fc2e7872902de1e2a0a6c0ed031a16cc19b833b098e0adc348862d029a23cc0a887950ca606f43db80a70e3e3fac0bf414d831a1904076818d0b660a9c40d40ed8146039c0c6804f066e0cec478884701da131c47e8107122219045398906820f0ea408340ed81ce028c4238a7301ce229c0518847031a241c0c4829d111e053c0a884a3029a03b418a86710e4e3faa14ec0ed14c6029c47282d5053a1cac19381b510490a76251814d062a1e1c2b989168317029c16a8734829b0ce419d86290c5e1bbc48340a3809e039c0c68149029a23c405189111f3220920a7c575122d028e0c680e7029a053c05181898d32245a0a7c339067618a43178c05120d028e073814d01460e8c47240a381ce053448b80e7029a028c1d488008147129c0c680e7029a03b418a8573029206b405c8f4d014620920a6c165062a0634027833706720cec3168691029a117c54e846b08e60ea4474827b0fe223b422b84550746065c0cc867d11ae0f3c2948433094e1e2c3a988e6829b05340278815029a09ec0c686910c5a052418a804f035610940a788770312235c0c583a5016e1fc20c5cdb1074623aa0c4c4a700e5053e02784250356063453180a711ae0b84640814f094e23ac398818b075213aa0a6c18d0d2218b40b280e705d216cc32986690f6e1c7c1878323014e3de4194888281cf18f40a683a901ce) (q (ReplayFast.packedGroup 6 0x298c0288337066a013c74288e100da0d244858a7d11f1006e0388055003613740fb82270007013c02a805100360084271833509ba0cdc03f8e85000623b455c88f906922384531888703ee392c11e82591cb9000e19a804f00a20cec03f8e870006186474783d504120cb41ec804f004a004c410811d016e242c53e847b07d901fe02780030c320144012833500260cec03f83d504123c3c5ca8a54816f015445180510cad01fe02780551146000c30c80510bfa0cdc19c833b11da2ae421d88f9121620842f4812b036e01fc7488e971d263f6c2c984fd0ece1d7c2db86df0eea1e7c0a084b50eaa0bba03fc055009e228c55c88f90256000c410843b121601441ad81171822120448b400380e207e402a8051009e17f42738025066a0ce419d8a9900060aac0b08e991c1a3a24280803d03ae23e41f689010dea0f542e983b10f2216dc7514003809e17f400180511cfd01c642f882100a2006c26a833509ba004c19b807f0a9201c405f8d1080df0d6c5b7405581720cdc19d84c70036004c410805501a601ea02ac055016e242a02ac06f00aa1ff205bc06d0171015619b833b098e23e405b8051009e009419a801308760e9c47688e100aa0d241f680c71d09034e47c8127036a014403581430dae1d7c069890b074e2384649866b1f71034e0288c1080df208405b83370676131c028804f004a0cd4009843b11da015403783ed1a22031e23d83df07ae04746e240bf9a260d6468c40b9814e013c05e83c3110e09cc3fe40b780a200842718e0d016e029c11e8f46816f208419b833b098e23e409381cb00d6014402785f1036a050c36c872f089a1ecc48b406d80a2323a02ac051066a0cdc19d8e931d0e0d6c68a405180a2013c02a80a7017a1aac82787d704e6202202ac05105122082028c06d075201b405c806d00aa242c05f805100da02f416e885f036e0cdc19d84c711f21a8411281e3016d02fe05f80bd05a6228a05fc05500d902ee1e180bc816f221c08983a511c10146036804f078602f41698051016d02e602783c3051202f205bc013003601fc01084e3047e013c1e180bd051209c4451900d110d028e35187e880db006c26a84dd002601ec03680a31f4e02dc2a481fe816f1f741398848814701b405382dd050e1f72036c0a3014e0b4c053806d0036004c03d81e30449028e010805109c6090426a84e31e160c24183856f03bd02561af8e6e80db228c14787e480a302dc051804f00da014416e831306760ce40b0833703b60a64181811f033a1e6c05c81e3017602fc31b809507420c040634095809e076c0cb82990042138c04a40c791ba237c0c28836817f0ea424440bb8146013c2f8830303b6014416e806d017202ec7cb83370676131c05f83a906021f6205fc11f06760ce40b0834d036a0c4c05f814b0d7e1ba43708763018e0ea43ae87f0818f23f447883af083502fe012801302ca047419d833902c20ba419b8907037223a423981091c4d02ee02782990f36078c18183370676131c0da833902c20ba431b80bb10fe23fc08981b88177013c14c879b03c609f402783030c6e076c08f8313030a013c14c879b03c60c04138882a8173013c0ed811f06060cec189833902c2216c3ee88630d2e0ea442e81850602209a051c28700a101b602882dd05a6013c0368a63014602e444b885503c60a643cd40a3814602de02882d30512228a051c05105a606d416e806d009e0a64181879b03c6218c3ee86970676013c14c879b03c60ce40b0885b0606218c42f83a910ba12ec3bb87a12085025633f8fd280db01b402780211e120a2444381db053202fc0cb879b11c2031c33f817305f501b643380b7017e1f941d2889680ab0f0c027405185fa02f2027c18d00da015402782e101a5013e19d833900aa0584076806d01ce06dc0c6869b00a2013c01283350026025408e8839021602ec25b87790f56181c2238dca80ab03b402a80a3061a20c2076c18d01ce1a6c03680550146013c07788af1f2218f43bc88b30ec6041c5f882db02c603b2083c06d0146049409380ec81df0cec19c8161031a01b406982e101de063403682e101ce013c4748465190103be0c680e70d3601b4028804f028a01ac22381ca81a7034c02a40e780a2015431e88ff00da028c45a804f11d60634182884101ce1a740c340e780a2015405188b501a70bfc05e40bb81761184237883e8177210423488fe80db01b404a8051103a02ec5d080d30396037402a863d0146013c19a83370bee0e24073824f11da09dc1bf8e1881a7014408d40bb80a2013c22380d303950256036805100aa028c0c6804f0672121c1d28305159622bc45a88b3116e22b42b38ac108c2336c29c8573187501b6028804f0036004c223821080a30154051804f004a006c009806d102a203402883050752123c08e8803174211a403d8a490a7901b61d48055091e041c00d801300f601b419b833b098e015423c818d009e00945d082a501de0c1408e80bb0212025448087fd08d201bc6724095866a0cdc29c809507ae373a077c0a3031a22dc07787e680db0154051818d009e006c00983a9091e2e8403d806d060a22bc45b87e7101a03be03782e680db041c00d801300aa0ea403d8ba1091e0cdc19d84c7014606340278025066a047405d806d102a01444108469012902ee0128013023a) (ReplayFast.packedGroup 6 0x4a0ddc0a900562642054c037095212b405483db0376072c4ba850d14122f6a0e5c0370376143405483db147906ee3b680a9806e2aec0548c7707ca0acc5eb416586be0022054c037157614340548a0917ad02a601b8abb13ca0f3201bc6790d02117c009866706ee00da043c6b71781004e0158013010e28ea009c4a90956004c054846108ce2932054c4ab0952004c523846d148100de01b81cb01522af40dd83e702c906ee5f383e50375072e1ec83d703770e1464340a9995e0f8c1c28c76806f00ac25484ab010e28ec01b80a9146e0a2418483ea815300ac0438a3b0ace12a425684ab095e02a423281b116562c7c597869f05120fac17f8ae9062a05240dd839917ca27820ddc69f1f7e12ac2578b1f0ae61a7c344858b05160ed413a896d03b2283c55540a98056021c51d84a9166a12a418480a8806f00ac0438a3b0952327401b8309166a02a61448afe810f00ac25484ab010e26bc51a4087895212ac238846b165900de2b384ab095e00dc23281b1163e2cbc2b9838d175205a4094852f1b4d00de01584a9095628dc1c68385175231d405a80370e7a1b2414580a9010e0bfc14483ea82cb05945ed402b839600ac55d89ef03760f345ed41bb832a0c1c186845f0336072c0c080af095212ac0ef81d3165a2bf414381ba83bf0654183830d08be066c0e58181015e25cc1438b0483a70654183845f0336072c0c080af0952118c4b7828715fd074627e8fb1073d00ae4f7802a82cb2f9c1ec83e317ae14545e6402b88be066c0ca81cb0302059465d8bdb07ce12b425582b518162a1427f8039194200ac79e85930c9a1b3c3688cb50eaa1ce41c0838f05de0cfc63a41cb82f627bc0decbb1049e302a0ddc96d08da25ea0dcc1bb03722d6c1fd876f182d06e641e8255037106ee5dc8b93175a092c22489028373300c2248c06836b325c2248ca0836710544de840a835b30e41218c0a833313c427a8c1a831b2714622418b807e3f020c4c5d10b82031a049c03f0dce009c06d8092811b3edc50f407f89fa0f8c32686b90f59004603f801903a2004404641878c6a3dc20c2c5d3056905160df80af092e05140c0417f813a159411e416f9fba0d243048a9682db11442db41638a46074428286150c1e16742b180c68007000c1a34161800616f20aec003203d03de00180f682b7000c4bf4157800616fa0a8c0030c71053e001851e829b000c0ad414b8006244a0a2c0031ff9050e00185ea8263000c098414180060572095c0031ffd03f600180fc824f000c5cd411b8006269a08bc003053502c600180b08227000c4c7410b80063dfa083c0030f6903fe0018f6e81df000c7b440ed800618ca073c0031e39034e0018f16804f000c01340c7800613b205ec0bd1c8d02fe12782511b1d02f612782511b5502ee0d88926817306c40fd4051859e0142012c3bd004902de31a894c816b13f44dd40b389ea2592053c6a50981029635086ba80ff1f6c00f4071909e007a036c09712a100ce019827880ab13a41e240518ac203fa027c6950575009626d8f7280470b4c4fd401f804a07440e98c3d004a008c00f83aa804703342c081f0803f00940e881d30cf6169c80d82650d0a1dcc00f8023092200645c780b50cee135c0088989009e3c7c03d8051071a015426b81d109be178a02ac1d302a9014626b8393061a3d62011c1d306ee0de43a7401f804a169c342877303a607441328191033202d433f8677203619ec2748023003e1394028805506e211dc22c84c31f0e10e401a4055804a19ec2d381d12036074c13280b503221a143b98051033a066433f84e90046006402a845b07a201b403887ed0ff61f8c4c087f280e300942d381d303a209940c88055003219ec80d867f0332303422d80b50d0a1dcc02881d505f615c403884a500fe06b4052889511aa22ac46d83170bd204ac0a484690c5e10747a640a589d2008c1e8839d113a2264234889280ff20d41ce882c80e3009433d85a703a2406c0e98265016a0644342877300a2015433f819900320674274802308b60f44036828b11ed01b63428f4080ab0e2c0e983890e9d014633b8723009f15c400c84d703a2004421d84351e6e01ec0ff822910b2214c1ce884a804b0094436828911090096403804f11120c24183888d105206ac01287770e823de44404025809e2224184888d0d220bf4434862d060e20a401287210f423fcc1238650809f0f0c3ef81d1110a013c43281d509ae007c272801100a20c244a0888d0ade20a40598569014a35a415c8d7c80a322141e184d7003e13940e9801106122504446856f01660882027c1d503a20b241638675089d00960128307105100960128309111900960b282fd10d2009440381ab00a221d402a810500da3e7c37287bf009e2212036c45f08e2220421d86ac80ab16b40ea82b480a316b40ea83d50be60ad2027c693139900962d688890b6621d44038889004a11c4235888110fa0ea41d184750fbe2214438836110f100960d588890d220bf4434862d0292075415a81050f8215a444240218a46088c7c4401b8c22185c346401388d211cc2378b488007000c02782890176000c13a828b0512029c3f04003804a014419b804f0006006c01080130ffa0a1c05e89410166210c0528d8306b23602012c051009e0f0c1d480bd191e242a00dc01b014e)))) (q (q (ReplayFast.packedGroup 6 0x32bc0ca845f0952066c25586450c9a247c5498caa805f06b4009802107de00e46038039005e00c4029803a8073004c0d680210686275c1f784030802057c1ea805718ba32545e88c89184a00e401781fd0f75015e00980210686275c037803300e600bc02b803080e700e434381a1059a06b4009802107de10041ea8c63195e309c65584ff03fa19340eb86f10dee1bd437d86d30f220da42dc85bb03d2092c2c682db189630dc5ac82f301ca0aaa037c013035a008420080330371015e02981ad0026008420086790d02117c2b3866700ae32741be82551779015e075801307aa12a425785930cc61f2c3cf875507720edc23281de80a706b40098021080219e4340845f0ace199c201815f095a12ac257844916462cfc1a48c9517a2164c177875b0f9500ee0d680130042100433c868108be00c42b38667005e06b400980210806057c22f819503362ffc601837d0302021c110403180420e140184033870a0082018c02f035a004c010840308020f546678be30b26305c27f866305c605a43cf8bb90eaa0df41778c9a805f00bc1c38020805f117c0cd81ad002600842018195030219140358689034a06842548687095612bc48f802f04460b3413583ab002600840d6840308020cf429783d5019e0e141b983630e7e1d0c3a6875f0ef600cc5f38bbd193a03ac01887450eaa0fc2019c1ad002600841f784a9095a12ac257864b0c9a3a3441e8b3d02de2c82017c1ad00260084201840106861a240d281a10d0e168456b82cd005e0ad415582fd05e609b466640318d9e1b1c0d680130042100c20083d517ce00cc5de402f802600841a084db0a9100860d684a9006200bc25684450bfa004c202803b190e0fcc63b859307aa2fec27f85b70f3e1c241568c5903421a1c1658c45004218744ae402f835a004c01884050076321c1f98c770b2631641ea84a909562dcc08c8bfb005e13fc10a805303ae191437a891f0f220ab42db8c4505b605c2029c02f042a1eea01dc03100a601044eb803b0062015c0dd84fd035a12a425684450bfa06cc00983d517d616dc28d81cd037613f4197879f0f461e0c39d81dd016a305c1c68b9280af06b400984051835014e01d81b306b62d9201dc01307aa1404535820f006206b4009840518e20fcc631859307aa12a425684450bfa07445fb40318366004c22f824108262714029803100de00ec02b8c71188616543d3807f173e0e34636405780de00ec0d08687138a0b2c010801307aa015c62a8c2d057201cc19f8501183501ce07484ad09561cdc37d870906d20a540fc858d0b420f4a02bc1a10d0e27141658021035a004c1ea84ad095613f479f87390f22015c03980e507a6136c2c684d30b6e17f42a581f914d62fca039c01307aa3cfc39c87910e7a1b5427e803b0d12069425484ad093e12ac2578557021e04e409d816902ce11142fe85b70b7609ac2c8858f0c96193405c89c1155a01cc59040579e7e1cdc38480e900ad01be0d08687138a0b2c010801307aa2f245f38bc5178613f415c806f073e2f02037c595095a12ac39b87390df61c243c8836913ea16dc0fc80e50bfa0eec1e9403180a6004c22f8241082606cc018806f06b62d82037c06f138a0214074835b16d50216044808500260f543678737021a3cfc09e8b8a8113004c1ea8b6b18aa04f42ab40858e12004c1ea808500af165402b8bfc810b0d6c5c5405789fa3cfc2ab873905b62d2a029c1a10d0e004c22f82410826271416581b3065e0f5425584af18b22f346438c45039e03a42ca825900ae2dcc029813d0f62043417486cf0da61ac43d180850f96320c4958c75011202445d189ff1861015e0748c5903660084611851b00ae0ae44fa870b0e96080c0f04259979a00e45fd403184b200ec0188b6084b32f340168b72848f2d641578a0c848306b430c87708367057c5ff815f18e6004c1ea850114d606b40af8c5d0026117c0d084ad0d0e12ac0fc81fd042a30945ba8bb7004201741658f8515bd06b60d981a50d1209ac0d68c0a8153302c009840900260f540548c78836706cc00986790d0e076429182470446151431085cb048227a2123c1b3002619e43438f351de109060ca801308be12a40cd84ab048210241c38181123e03d60d281a1032a066c07a424196fe0d6c63c41b38a0a004c22f84d30a0e06ca118cb8b0c9a2e1a114c3870301088625684af0b3e28fa108c385070e32d412a8bb083f7157c330856e83e3117c00981b30b1a0f5465d8c7903a2302a002c36b000a0ee20f4c4ff172106e600981b917c6100c65a41b9802619e4340845f0cce12b425584af03d2100c1f78be70c9a06e44a38b3e83732f5c22481b917a507a633c868108be199c65d84ab095e19345ed8b3903d2251c0da81b986fa06e20f4c4ad09562cfc1b981b483bf0d2459341bb8b2616540dd8c0683bb154c2aa8c0316b62fba0e9c3871779072e25684ab18a62a1465541bd8026041401c81d70dea1e440de83ef176106f600983d508be12a4256840f18562eb20ddc9c517e500de1008a6a805713cc01d833e802700dc0158013095212b42e6843c835b06b412881bd207e32d207ac5ed16fe04f45ed40a983ba03d2015c4ab095202a40158679032a3d8c1f581cb034a06840ca819b03a606ec17085ec83a702a401584a9095614ca0e5c0370b9a) (q (ReplayFast.packedGroup 6 0x63600b814a823736bc08d41619c4a384c1eb8e2081131a1433b8029006a15647ac81610c3d016602c876b2035000e1908509000602242b7418b8a06157c0c540238046253a0c5c56f02df0c8413085230a8a049e0a180368237104c40f40898cb60222083cfb5024d027e01d81f680332a9c13a8b18800b28140b785d3070e00640b78059078601d42a08385000a04145028043056a07540a28107061e0bcc14f82a10282046c013815b06de027a083c507020e1a8c076866680b300641d58f7900b21b0a0b8ce41056905be0b8844b0ed6283c1c3816f070a0ea4283854509b21d3c11d831d06060be4357807282e30e1c283854509b20e1400c8f430a7e01641d5416f88960e143b58bcb141e0e1c283854509b205a63cc874e82cf40746af41658cb201ca0b1c3c30a99057e04d80fc82bb29bc15a415785da17844ce413b870e36ea096c4ff17a900161c28005140a04b4201824f04a20e1c6d0413984a23662003c24f1b4900160028387070a0dcc6ac82531c5900161c38a05025a0fe4203801904460f546248139000e357c6a78d5b1aae073428d8005070a358a003c12d027228141fc84070806006411183d518920e1480e8e23000e094c71a40078b2638ec6f5855309ee001a09cca0508120e1405e412d870e0e14094c3cb1a96094c6db40f981f200b2090c4031e2900ae0ab802a80b300441118a05008601ec7a1801700b2052c13286850a3a112c2b0843b02ae26b2089c04b061d0066828804308ba141c2a48385070e006402e801702ba136400a853e800b13dc2a983310892164c3c284cd0e8e1d640024111863a1a0c333830e820f125450240658d56229408385d312d610fa030c06500c200b2087c3f515190436086810f1bba0f8c6e4410f87ae0f646e8410d83523792083c5f10c3d03fe06f805281eb09842b540f18a06041c366405b80b633ca000c0010315024e000809281d700040b1401b8002006a072c00114c1033e0008f268187000409040b580022682059c00112e102a6000812c8123000448e408980021672043c00112ad0216000895a80ff0004061407380022ed2037c0010b49015e000904080a70004089403d80023d5201dc0011c6100e600081ee806f000407f403380023ca2018c00101e100be000868c805b00040d3402b82861882010c2f305322dc2009c55f047605fc7e740018002004c0108bb904a22e4a010c013049e094c60b400180020e2c2da401380020e242da40098a1207ea000c001002600ac2048021022200241ea802d17ee316427a8036805b008401581110002004c2028009041602a2015c001006212a425684450042002437681f10422302a000c001005e271415a400180260dec01680210012044410586470002004c1ea84ad095e03d401c8c79006600ac15c87370df60da45198c8a8073008434381a10222076416683f7004219e434386250c8e0004016845f032a066c255838706e606045d881b502d2291416d8a1c805b0084004801307aa117c0168c5909e600e420a8111006e2fda01cc4a9095a111401080130cf21a1c2e9861e805b00840098679095212b43438039034a06840ca819b0bd90006010802d0c8e000400984a90956176408c891e805b00840008111001200b410084f500260f545ea8a230dee03943698511048d00060108009005a13d400983d508be000401d8217007a0414512841314d6063201ec0210c8e0084004802d0076085c00086870cf2187c27a801307aa12a42558a6b190e180c08c899913da11944f9403b80020084004802d09ea004c1ea8c5918e200f41cf873d0df2084c5704001805a00041c38b9f070a09546364001804200ec3238013001200b427a83d5042e02cc5128a230dee1bd407586d30f2200040b481d3037a180c1c785bb0c9a072a01dc013005a100c108403988022baa016c039005a0084004801307aa2d945fb8bfb0076306c1c381bb172604a40b48b5f139e1e8a01dca1b181500e60108009005a2d945b1835917fd00ce009845f081a2714627402d804200b432384a9006212b42228021005a00243238033033200c400983d5095212ac37689ed13e6302c65d8463051a293a019c0210012004c0888405041a02a2018c021002619e43438b3b0c3d00b601080130cf21a1c0828031006600b427d861e805b04140188033138a06540d0802d0042002400983d5034a12a4256819b088a313c2f680e9021a0d7c3698c790f460fdc65d859516bd00ce0108013005e059463b8401194100c603581050042002400983ad005e04441068031089200cc2e98021001212a42568445137e0d7464540338042004c0b28c75080206d2018c02102220764255822b134900be010801308be19e425484ad0d0e187c222840e804300841c2802f035a004c0108403006600c401c8b86806300c40d680130042100c019803b00a601bc02b837317a501be010802f16ee2d6c1be8b69049a2d7202bc13d06e6317a01dc033005e06b400980210806100411880390c9a31c409e8be680732f8c09e8c6c806706b40098021080219e4340845f0cce065420184a9033612ac114891e806306b40098021080600bc1f7840102be117c3408679095a12bc6448bd718c62dec09e80310066199c4ef834913cd00c60d680130042100c1f78bd718c600bc5bd813d0802) (ReplayFast.packedGroup 6 0x15e6d7810d049e015c0e88d908247366c6c8835b19b904860d28d4081b70e945aa805280f70434175813d0411015e1ef83e91b39008e0d0880f0046015c0ea4053892a0e4a010c5f90bea031a007c257003e0c84010805301b6089c1168f7903ce079408a86e70e9e04041d5800f0d563d0c03d8951008200bc52181250e05003e7bc877f05fa1d3c4d58f4300f608fc0078041008613841558393056a315c78a411b99ea090c684411998de04ca06dc053004208b406d81190e9e089c0f381e303ca040478a83211e8601ec4a8800f0082006c0aa82b5047e13841554119845a014c11381e50dcd045606683aa821305e401e86e681db377c1288db281b7014c01080db044e36ec0f1819a81b708b401a8baf007e052c00b805300f5015e7ae8056813b078c0ec811480af087414481d280a703ec0298021045a027411381e703c62f7c3a7826101b603846dd822f00ea01ac0628257003e0c84076812b06020c3401689ab023e015c00e8237026e06244ac86230d1e19cc25f8421086e1bbc1c18181020a042440c815301f212ec4e589eb20761dd2084c2890b0e042407c89d5138e27747ea8f19208504265718b17161a2bfc2338fd51e3240ba07cc5a91d19015e0628257003e0c840698057023103b6113826103c6079c03a8077018a095c00f832101da052c11b823301360624187802d0d46256409b40ed818a0c8401880f902aa0ad42e6830e81b736ec3a7807500ee031419081570a72038406d814b0466026c016813701da042408cc3831739042608c83a901df111c78a40ed85122b9c4ed874f045e28b4076812902123c545818a1b086a0ad458a8293024503b6090811c81b71d3c01880f9056a286c78a4053813a08b403a8077018a095c00f832101b60654029809701a603e411381e704ae007c15a850d1e3e02bc2ec85c7061e08d4063409d81f6008412b801f01da065408d8bdf044e36ec0f380bf024e03bc11b809d072605f40948189017a143c79f83e9018e1ce42c6879116bd03be08d8127037e08b412b801f0256008403a8077018a0c8406980ef00ae060478a84bd016210fa0afc01b0569049e010811b045a03b40ca822704c2079c12b801f06423c54070815f046e08cc18781af024d057e0628257003e0c8406989510062006c15a80f982be03e205fc0bf1f05065612b801f02c306547e5415584ae007c179823503120ad2092c5651356062462d40ed845a01d40628021064200d45078fcb03ce078c08d8bdf1b76055c14485390b12161c12e80e1024a007411b8233013a026c573802d026e03b41868b1d0c5a055458a83a70a5a170a0aac1b719ae3e32076c257003e0c8418781af01da031c4d1865f07250496070825d006a3f2c03b80c504ae007c0698f15075208bc12b801f0642111458a80e703963a345a382350eea2c4481d8ae68237037411640b59f7a14b40aa4089808e09440d9402184ae007c1168021016a089c04481e503ce3de40928144816b03ec010c22d044e07940108ba5004202d411381e503ce095c00f8089045a049412b801f01121e3c0c8832100f61b9c02081450d5224341c4811b098606242ad801a8237207c1b282b512b20b5c08d810d0486093c1f38d72824b095c00f855f04be000c7a1807b011b1af40208c5a8043095c00f80890042089c0f38321016a26142b681a6804302d412b801f0112089c0f380c5130a000c3118321034e142c26984ef1f96073411685fd03ca078c0fc81e100420c3c35e81bf074a00741c4802d03be14b4155841708420234127812514d605841ac81fc82c3366c1ee8d92811b07bc046835903e102367108e2b02c2023470142018402093c29342019c12383c1ac8e0a804303141138fcb075201dc4c28021046610fc07081ca83fb368c1f18da8824b35ec6c58d87024a36420f8ce3f1c8a381c71983e3011b165404641ef9c3e38647008e15024b16541ec808c816b089c0f181d9016a045640781a10336049205ac385044e079c116807703ca078c08a8257003e022432e83210cb200bc3328fcb039a03144c2800306060c3435e801d016a0ad408e80e1005a077c21384290815045612b801f01123f2c2cc822703ce03144c28003045a079419081e1022a0e947a781e98bee093c362412f9f7a14b402382430129049601181d506ae0af409289630e2a1b7449e405580ea01dc12b801f04660bcc0698055025e10fa0a2cfbd075504560f381e5018a095c00f8985000603ec03b83a9088e00841878119028900867e580c503ca079c12b801f0466008406981150569078606d89ff00a6008415a41df8642097c0e686bd005a007409b41dd9bf609146b0415d84de35741228df681ef03dc0ae41d592960a2c56641d3851625820e8c3e71b15008e14382890045072e12b801f064208fc07381ca839f0be401741cd85ee026c35e41cb85ee00b20dec04b1eb106ee072856f0096069a0cbc1970282030a0dcc271142506660cc8a82836b039c1a841b39272321469283591a6102564a981b3012a34120d9c35906b6342a0d6ca6d14b2282c544804f152106a6496895512fa260c0278944811315fc04441a7824e15ba0d0c1a1051210420d2c13d1bbd0686490828b13b1066e0ab828b0db506660ab8289003209d40cc4195805206520ccc2db1529065601a842f0215))) (q (q (ReplayFast.packedGroup 6 0x2b0c00d8c5a802704d41608185087d0026001802507862a0c1d480a3036e00a403a803d00d6089c0ec803b01a21f1c53880a501c203641c2838903ee00240428e8d0152185c0e6859900261de401684d30db2047c09a813f087e0f4c3ce403b8cba19840594009804a000c1138085001202ca00fc01f04ea00ea059cfad0c3e17c40fb40a3971a0a2413a8aa2804b000c05180291e8600f401286c30e9e0bf411c40a3807a009478a80a31ef20bf40e2831b007a00940598444809f265c4e589b713e2013c4fc40b380061d3c1138ac3026a030a051c003007a00940fc80291b762f7c11381991ca630bc29b86031e2a02f44b58a1b0886402c05f800b07aa29ac61440898ac6022201ec02901ba00a401f80030d8605d47a186e7063605e401e4093877e1084049407d8282039c016403b803e09c446440258006009436183090006009436185671ef20c1c17e8038804b0e14012865d0cb2028c01480e101b2267c0148075006a000c11381d901a200bc03e803b074e07dc60c82c5005a065c042c0850166023203ec035005e00a40018227007607dc1618f4506a601f2012c0030f8e00a4051802505fa3fbc0428385074a023460c80b386b20082012c02900ea089c05183850006076406887c703ee00d401483a9074a1abc60c81e9088e111426385fb004a08143a8802f01ca190a03ec44503d100860998243049e35ba00cc01900fa09c401040a381ba00a204cc0991cc2090c708409984a232b2000c03f02ea000204ac5090b31023609b8243049e35b2044c2f9047502160ee8243049e35d203cc1930346038a031c06312aa09cc54d4063851609d449f40439f3a0a2c13a89488053000c0148078807300e40d4827315622adc50980bb153500e614582751252252449f80bb128500a61d2804300720714071842b008600e418d800306120bf4061874f00521f1c0314043870e010a03ecab114262abc2658ab48087000c0218079845a24c2021c039061208b401c80a10636000c05580af015a01e40ff804307520e943e681b5001e051c03e81ad04ea27f452b80b914b501f617e803880f308b400181f30085018622288c6808f093c62340438006011c0448243207e025201cc003045a333200cc28904ea00e400c8aa309962a82020c039037228aa01cc28904ea2842010ccb10031005e0e182511e19003e06f80d70059000e00780170006008482480808043003c0018257003e058449a4017802e0c24001800f126a3f2c61e8079004204bc1c78029824e093c12281dd02660d746754021800602d200bc021002e000c7de8bca804303ec00bc003001e24d47e58c3d145e02d2006c10d05060a144914003801e000c00680fb0101003604c80028017094c128808c8007002c0078935018a000c0068305015e126c4d58c010726414402e8290801b003c49a800b07520314001822f04ae007c01089ab009609ac00681eb002e0e9429680410052414402980ee805324d41d48c1f007202dc01440418be2028a01cc24f04a62f7c6048082802f24d402589ab075208bc050806d015a005c014814d016d00a60148289050a29a45018a7708a601f2014c03905022c3c5158b1909962c4a006c00f126a03140058021009609ac001904d005224d478d83a901120e0c78a8219001a199c35182d11b75003678a821912a218c40068015003a07d415584cf1e3e100c15a40299e3600a449a403982a601f2010c3030015005e35180848017003c49a80c50006002c4d5830f015e30041d4805f2096168411f8bbf01ea052c26c84e100863e240f48393092e2e5c263843e80170c040078935018a005c33b826b0cea08cc1798257003e002c0f581ed0596045c098842b00820ea40aa86ae8017003c49a80c5002e19dc13582f9046608d417980031e3600840058029001e0c8401c812515ae4144020815f03d100e60448f1500360ad40248f2280530e1c06e80888017003c49a80c504d6133c00581f480430ea4357401786020be417b823505e6000c12b801f064200a400b8021005e0984164401780060bcc11a82f705f200a412b801f002e050c05981890c3d005e0078935018a0c8401a8a5305a2047401c80610276005a014c00f126a03141908029005e09ac09180850bf60b1401681c70bb611047b64153950e282c2658a8e8247003c49a80c5005209ac19084cf03ea00e403081230017095c00f84cf0312002a091c2d1002e14340054017926a037c619400b802e002c2ed8ea6823b095c00f8321005e09ac010852b03e9043648d828b135101f62e48a788007003c00180fb05fa1af4006801500fa000c04cc0fb045e003c18382fd0612087c3598f79043602643cb8933051629b204cc93705162a22001c55f001e095c00f832100060c0c32e86590ada1af449a81bd002a0264017803b004207d2046c10d1aa9000e0018a31018a047400780808007003c08e826104be157c12b801f15ae412c3e3800301190476007811d1462031449a411d84c2097c1c2821b071a157c0078257003e1f1c49a859900060ea41d2842b180213bc296830f008e07a410082f3049e13140eb82b502461bd43c8811d03b60814222411d83ea0b640058017023a0f545358a071af504de1cd8df28267355c1228df4824f331412181dd1ed63342092c00b031904366ab83591ac1) (ReplayFast.packedGroup 6 0x78c0114027800a1b0c7bc80050d86002e18380050d860bf4184803904a6001402186c3060e0bf401c80630ad206a413980270292284a002c003000a002c28180330786333419089850ade197432c80730a9100ce281898d1de21974529831b0065002e0208005008e000c02282490642002c3a7904b12a2033c78a40478016011406280050006092413585230a92141c103801e808b010400283c3199901060028012806700cc4c6403f8cb20a8c017403382ca151a009c54d0005002e001800b000a058a005c013000a01c4001800b018a0a8c135818b1f95002e0098003000a0314124826b0a4615242838fcb0642153401280ad15ae0e9400540318c4e00a2009cccd000b001400183c3006a004c019831b0006242401e8168804f2ac455b80b91425004e0558003000a0f0c0e28979063600f4484904f0cea3de401380fb00620894156800302f6011451c80611e8a004a018c0d50062034a009c0e700262b5407983c90a7610ca019cf570446283a013c00500060f0c013831b007a242407d8168804f001407d8003000a0f0c0e2802712f2242451c831b007a3de4030904f0cea231c05580d500ee01d404980e7086600b429080fd0a8a141415a4027815e0014827868f1ef20c2405080331496009c1c6802880670bf40024027809e009c13a89b5137226c40d8899a804f013c13a8986803f002404140138a46021a002c003000a140c0198223002606f4507401380060014013803f0a82140c00f80410c26186c1c2801301ca069c1d281068083000c01f8503003e05742af859903f6050c32e8620807f000c01e8385002500ce0138003000a140c00f8079007e26142b7865d0cb201cc0198090807f009c03c8003000a140c00f803f007a1504309861b01ca031c1b681a6807f00140138003007e150403c80030a06007c1d28107034e157c0ae403f804e01e40018005007b140c52e87c70cba19640484033828606ea013c38d00090096036809702e6033a00bc3211f7a160403680ce801f016c12881211d41002e2968018800b007c001800f0016005c2a1802504461d3c013901b141e0ea400286850cee042c0198619087e015408989ab1e4100ce2e08620804f000c78a86190752000c3a7817f087e0e9400280530726125c1ff8170804b005c005801f000601e401280c518021d3c01383250075009e0058003003e003c00b83a5004a031460080830e9e15041a7807900120e0c112810101d612e449d830f0a86150411a82f302aa050c0ad804912ce16aa012c00b074a01e400180170a8615043a78f15011200f401940178016003c1d4905e8017037405580af015a003c00f80030016005c1908fc30a8600ec1128113021609840f282a9004d005e00580af0142007c0018a83008206ac012822503b2034401d867f02263d4400b8099027a046415682fb028e0ea40b5804b01461b8c0528777097500a600b8099027a0462012c00b001e3f0a005c00f0006002c2a08387074a0d3c00cc2b11971002e01a80ab001e07e4001890900320c840628a0f1f9607940f38b6d0a8a0ba41798505071603fc00540198006242411e83a900c1003e00f8003001e06fc05783a5004a00a41118019025600141d985fd0a8617bc30c80bf017a13f401f8321018a283c085802d0cfe163421085ab055a04a41f4816c807f1d3c0bf8393060205f411c823b01160ad2014c025001e02bc0df801f000610ac60f807901c60ea403f80c5018202c4223874f00a202240674025801e02bc78a400f803e000c00780250a8200a401f822300ee1d3c07080d9074a3064023868b0226158403e82330b05011e30c861b086e17bc01d826b063a067c1878bbf047610cc0c3801d124900fe01280030052003c00f8079074a00ec3a7803d868a0892014c00f1e290096007801f000600d400c842b183e01e478a83a90052111c3a78083004a141c06d8009061e1abc21181ce804b111c00189090a8a053c29081030011006601a800304460ecc50781991b75003e06e8025003e02b405580e70006006421b861b0c320e2c088800f0076044c0ac82f51b1a0ad201dc5430c26150401b80cf061e18ec31f815a80330ea401a8025015602b4050800301be035c1c58379007600645078fcb0396079c18f403b888e1d440c184550c6a0c3a014c4470ea2060c23e8f2b061d009600f80ad0156039c012892f074a14b41124025815a02ac001801f01ce00942a284d1006a037c06b802903963f2a014c4d11472231a012c5210861002e076800b1dfa38ec741812d01d21bf2005c2511c0a38f471b80e90b2a1f2c7928a20801302fc1ad8047017e0d6c09c83c0800700a400480810052037400580090052000c825874f04720bf4666400b801200a402f8003209640f4005401b807e05d47a1810880272944009400782ce094400340138026090c122804c80272fb41278b9880171d3c1c2808480130094014800300121b0c18d86ab001622947be822700ba027a005c0250006002436181c912821aac014803d044e01740598a1b00061b0c18482fd00ca00e456a800a801300f40128029000601d40048623044e3c540ae803b01290026001802507860ea4051801f150600a403a803d00d6002407080d9044e1d3c5f48197005a047c0098105056603e434780b2802702245f48013011e)) (q (ReplayFast.packedGroup 5 0xc0c07b8056801b0014003800300023d0c281859906061af2005c003000e00143618f7906360004281800b0d563d940c88023061228bc2b786cd005e157452183a08017001400186c3063600f40004009864200f2003c0030002001c004831b007a3d940c8800b0f1e0c24517400b80060004004831b007a072400540098006000400286c3064200f42a080071f7a068411280f10a5a002430d86190c26033c0728a2f0cca003c0a2802106ca10ec40f800d14ce02341ad83e30235003600086650006140c1c2800c801f0e34000400d8bae30fc03d400980020e340ae40078006000428180050022157c2cc800702de0892003cfef05fe1b0a000c003001e000400380170032004c002800d1b760204041813d0252299c3558f6303821d3c1908249006a033c004852312a201a400f8354801f3c54000c0170642004c0018007000a0064355800d002a1d5c000800f0052184c0368249005d005600380050026005c00c86ab1ec600340c88321002a025c64f803104d20ab40c7400f800e001400b800d06421d5c000800e8033001c0028934802f001c0028930800305e400040138026001e001801d0a8615040138321000a004400b874f00321864309861b000e3de44a08f65075606442c0901b019e00dc17c89510ac6054432189ab00de1c0c15a900b003f10dc15f40078032005c6dd8003003a150400281a1004a0eac21c834f000e088c041801f027a299c0944007800a007400c8003002e00941d5843b103e10e430c80bd0c261d3c2a180270022089401a80591e8619fc0858263017e3f8c1f483e305e604a400385ab08ee043a012c01d0006006430d86130c32005c3a785430a82009c1908005002203342c080cf007600dc17c89510ac6054432189ab013601bc38182b500ce05dc01640199e2a005e001801d004e00140128f790032005c1d54019803a00941c386ab1ef20014013832100360894001801d004e0c840028019075614948058fbd0bde03ac3104025804e000c00e80050642006c11281a100560094309801700521d5c0bd82bf1f2e008a015c003003a001401383210036150c2a08011001e1d5c0bd8baf057e19dc2be802a806b0c841358267019e03244a8401d803a3de401c874f006a009c00280031b76066c0f1822504d63d0c0ce89090e0e0b1a01cc01d1ef200140138321003602741124023800a0eaa00ec027000a000c01c80410e9e008c013877f05fa26ac00182250a4624242a2823f09a61414283801d05560e4c15a87c31e29010601182fd006a009c0028003121204545b6878e8073088c01c4023800a009c0118039a0360eaa011c00503b2) (ReplayFast.packedGroup 2 0x24003800500060004019893512621aac7b1819105461e3a004c007000a000c0008033126a1aac49883210a0600442af8599028600fa003c003000a0004003800b00120164190822300223d0c00d800d201a099c1328145145e064406581c9014e1984332881f2056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25361 : (runProg 6 (evenMask 217) (s25361,get4 s25361 0) p25361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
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
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h76 h82 h88 h90 h92 h94 h100 h102 h104 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25361 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,Z5061,Z974,Z974⟩,⟨Z2176,(R Z6202 u82 82),Z2176,Z2176⟩,⟨Z3080,(R Z7217 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4354,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R Z5289 u120 120),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2381,Z6562,Z2381,Z2381⟩,⟨(R u127 Z3255 127),(R Z7600 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4700 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5735 u120 120),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2551 49),Z6777,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,Z7850,Z3505,Z3505⟩⟩,⟨⟨Z719,(R Z4901 u120 120),Z719,Z719⟩,⟨(R u102 Z1960 102),Z6014,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2852 127),(R Z6973 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4112 u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,(R Z5124 u120 120),Z990,Z990⟩,⟨Z2219,(R Z6248 u92 92),Z2219,Z2219⟩,⟨(R Z3120 u92 92),(R Z7259 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z247,Z4456,Z247,Z247⟩,⟨(R u90 Z1268 90),Z5459,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6656 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7680 u44 44) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4740 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5828,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),Z6844,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3591⟩,⟨⟨(R u79 Z753 79),(R Z4925 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2029,Z6062,Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z7029 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4176,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,Z5183,Z1075,Z1075⟩,⟨(R Z2291 u76 76),Z6344,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3166 127),(R Z7288 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4532,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,Z5596,Z1381,Z1381⟩,⟨(R u104 Z2498 104),Z6696,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3328,Z7763,Z3328,Z3328⟩⟩,⟨⟨(R Z588 u44 44),Z4802,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u102 Z1755 102),(R Z5857 u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2682,(R Z6876 u44 44),Z2682,Z2682⟩,Z3654⟩,⟨⟨(R u79 Z787 79),(R (R Z4988 u76 76) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2115,(R Z6104 u82 82),Z2115,Z2115⟩,⟨(R u90 Z2995 90),(R Z7112 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4248,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,Z5243,Z1168,Z1168⟩,⟨Z2349,(R Z6470 u92 92),Z2349,Z2349⟩,⟨(R u94 Z3221 94),(R Z7432 u92 92),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4640 u120 120),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1413,Z5652,Z1413,Z1413⟩,⟨(R u113 Z2534 113),Z6742,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,Z7804,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z660 79),Z4855,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5960,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2739 113),(R Z6914 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3718⟩,⟨⟨Z941,(R Z5037 u76 76),Z941,Z941⟩,⟨Z2146,Z6160,Z2146,Z2146⟩,⟨(R u63 Z3019 63),(R Z7166 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4064 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,Z5069,Z978,Z978⟩,⟨Z2182,(R (R Z6214 u44 44) u82 82),Z2182,Z2182⟩,⟨(R Z3095 u44 44),(R (R Z7228 u82 82) u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z201 1),Z4362,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5307 u120 120),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨(R u102 Z2385 102),Z6580,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3260 127),(R (R Z7647 u44 44) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z472,(R Z4710 u120 120),Z472,Z472⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5740 u120 120),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2572 113),Z6789,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3553⟩,⟨⟨(R u15 Z735 15),(R Z4908 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6026,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u24 Z2877 24),(R Z6996 u44 44),(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3773⟩⟩,⟨⟨⟨Z35,Z4130,Z35,Z35⟩,⟨(R (R Z1019 u82 82) u88 88),Z5144,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2231,(R Z6276 u44 44),Z2231,Z2231⟩,⟨Z3124,(R Z7263 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z269 u38 38),Z4472,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1280,Z5463,Z1280,Z1280⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6664,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z7733,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4753,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5835 u120 120),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2634 113),Z6848,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩,⟨⟨Z758,(R (R Z4934 u76 76) u120 120),Z758,Z758⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6072,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2958 113),Z7035,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4196,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1082 22),(R Z5187 u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2300,Z6426,Z2300,Z2300⟩,⟨Z3185,(R Z7302 u44 44),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z340 79),(R Z4542 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1389 u92 92),Z5602,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2515 49),Z6705,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,Z7772,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z621 15),Z4812,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1770 36),Z5865,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6881,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3666⟩,⟨⟨(R u79 Z794 79),(R Z4998 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2125,(R Z6124 u92 92),Z2125,Z2125⟩,⟨Z3002,Z7131,Z3002,Z3002⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4322,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),Z5247,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,(R Z6482 u92 92),Z2355,Z2355⟩,⟨(R u63 Z3232 63),Z7451,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4656,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z5688,Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R Z6748 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,Z7817,Z3460,Z3460⟩⟩,⟨⟨Z689,(R Z4880 u120 120),Z689,Z689⟩,⟨Z1886,Z5972,Z1886,Z1886⟩,⟨(R u22 Z2768 22),Z6930,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3733⟩,⟨⟨Z952,(R Z5047 u76 76),Z952,Z952⟩,⟨Z2156,(R Z6170 u82 82),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R (R Z7176 u82 82) u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4080 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z982 24),Z5091,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2186,(R Z6222 u82 82),Z2186,Z2186⟩,⟨Z3100,(R (R Z7236 u82 82) u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z213 1),Z4424,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1207 24),(R Z5311 u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u102 Z2389 102),Z6596,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3265 63),(R Z7652 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4720,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨Z2594,(R Z6819 u92 92),Z2594,Z2594⟩,Z3572⟩,⟨⟨(R u79 Z744 79),(R Z4914 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1970 102),(R Z6034 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2917 49),Z7000,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4144,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1025 22),Z5171,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2240,Z6312,Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z7279 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4492,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1324 90),(R Z5503 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2454,(R Z6676 u44 44),Z2454,Z2454⟩,⟨Z3317,Z7738,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),Z4769,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5845,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2653 36),Z6854,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3618⟩,⟨⟨(R u15 Z762 15),(R Z4954 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2095,(R Z6084 u44 44),Z2095,Z2095⟩,⟨Z2976,(R Z7047 u82 82),Z2976,Z2976⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4212,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z5192,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2319,Z6440,Z2319,Z2319⟩,⟨(R Z3199 u30 30),(R Z7357 u44 44),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u24 Z365 24),Z4548,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1399,Z5607,Z1399,Z1399⟩,⟨(R u113 Z2526 113),(R Z6714 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,Z7784,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z634 15),Z4836,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1813 u100 100),Z5871,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R Z6902 u82 82),Z2700,Z2700⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5004 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2134,Z6136,Z2134,Z2134⟩,⟨(R u90 Z3006 90),Z7136,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3922⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4338,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5260,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2364,(R Z6492 u92 92),Z2364,Z2364⟩,⟨(R u63 Z3247 63),Z7459,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4672,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1471 u30 30),Z5703,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2543 49),(R Z6755 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,Z7839,Z3488,Z3488⟩⟩,⟨⟨(R Z695 u30 30),(R Z4886 u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1923,Z5990,Z1923,Z1923⟩,⟨Z2806,(R Z6941 u44 44),Z2806,Z2806⟩,Z3741⟩,⟨⟨Z965,(R (R Z5051 u76 76) u120 120),Z965,Z965⟩,⟨Z2165,(R Z6182 u82 82),Z2165,Z2165⟩,⟨(R u127 Z3051 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4100 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z5116,Z986,Z986⟩,⟨(R Z2210 u44 44),(R Z6230 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3111,(R Z7253 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z232 65),Z4442,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1262 90),Z5443,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2393,Z6620,Z2393,Z2393⟩,⟨(R u63 Z3269 63),(R (R Z7673 u44 44) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4732,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5750 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6826 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3581⟩,⟨⟨(R u79 Z748 79),(R Z4919 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨(R u49 Z2930 49),Z7007,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4164,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),Z5176,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2274,(R Z6332 u44 44),Z2274,Z2274⟩,⟨(R u127 Z3162 127),(R (R Z7284 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4508,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,Z5508,Z1343,Z1343⟩,⟨(R Z2478 u40 40),(R Z6686 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,Z7755,Z3324,Z3324⟩⟩,⟨⟨Z568,(R Z4781 u120 120),Z568,Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5849,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2664 36),Z6870,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3637⟩,⟨⟨(R u15 Z766 15),(R Z4965 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2108,Z6096,Z2108,Z2108⟩,⟨(R Z2990 u26 26),(R Z7063 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4230,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1130 24),(R Z5219 u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2344,(R Z6456 u92 92),Z2344,Z2344⟩,⟨(R u94 Z3212 94),(R Z7391 u44 44),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u104 Z386 104),Z4628,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1403,(R Z5647 u120 120),Z1403,Z1403⟩,⟨(R u113 Z2530 113),(R Z6726 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,Z7791,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z656 79),Z4851,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1821 36),Z5942,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2727 113),(R Z6909 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3703⟩,⟨⟨Z917,(R (R Z5009 u76 76) u120 120),Z917,Z917⟩,⟨Z2142,(R Z6150 u44 44),Z2142,Z2142⟩,⟨(R u90 Z3010 90),(R Z7158 u44 44),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3980⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4346,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1189 24),Z5264,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2377,(R Z6552 u44 44),Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R Z7481 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4684 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1482 94),(R Z5729 u120 120),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2547 49),(R Z6762 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R Z7846 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u94 Z711 94),(R Z4895 u120 120),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6006,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2823 63),Z6945,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3760⟩,⟨⟨Z970,(R (R Z5055 u76 76) u120 120),Z970,Z970⟩,⟨Z2171,(R Z6194 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3062 127),(R Z7198 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4052 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z975 24),Z5062,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2177,(R Z6204 u82 82),Z2177,Z2177⟩,⟨Z3086,(R Z7218 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4356,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z5300 u120 120),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R u102 Z2382 102),Z6564,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3256 127),(R Z7625 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z455,Z4701,Z455,Z455⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5736,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2568 113),Z6783,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3506,Z7851,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z727 15),(R Z4902 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6018,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2855 u120 120),(R Z6979 u92 92),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4116 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1006,Z5126,Z1006,Z1006⟩,⟨Z2223,Z6256,Z2223,Z2223⟩,⟨(R Z3121 u92 92),(R (R Z7260 u44 44) u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4460 u120 120),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u90 Z1271 90),Z5460,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6658,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7681 u44 44) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4748 u76 76) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1606,Z5831,Z1606,Z1606⟩,⟨(R u113 Z2624 113),Z6845,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3593⟩,⟨⟨(R u79 Z754 79),(R Z4926 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6064,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2947 113),Z7031,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4180 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u22 Z1077 22) 24),(R Z5184 u120 120),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6404 u92 92),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3175,(R Z7290 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z331 79),Z4536,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,Z5597,Z1382,Z1382⟩,⟨Z2503,Z6697,Z2503,Z2503⟩,⟨Z3355,Z7765,Z3355,Z3355⟩⟩,⟨⟨(R Z590 u44 44),Z4809,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u102 Z1756 102),(R Z5860 u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2688,(R Z6877 u44 44),Z2688,Z2688⟩,Z3656⟩,⟨⟨(R u79 Z788 79),(R Z4989 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2116,Z6108,Z2116,Z2116⟩,⟨Z2997,(R (R Z7113 u44 44) u92 92),Z2997,Z2997⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R Z5244 u120 120),Z1171,Z1171⟩,⟨Z2351,(R Z6472 u92 92),Z2351,Z2351⟩,⟨(R u94 Z3222 94),Z7444,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z400 u88 88),Z4644,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1414,Z5659,Z1414,Z1414⟩,⟨(R u113 Z2535 113),(R Z6743 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z7811 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z669,(R Z4856 u120 120),Z669,Z669⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5962 u82 82),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2744 113),(R Z6915 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3719⟩,⟨⟨Z948,(R Z5038 u76 76),Z948,Z948⟩,⟨Z2153,Z6164,Z2153,Z2153⟩,⟨(R u63 Z3023 63),Z7167,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4072 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R Z5070 u120 120),Z979,Z979⟩,⟨Z2183,(R (R Z6216 u44 44) u82 82),Z2183,Z2183⟩,⟨(R Z3096 u44 44),(R (R Z7229 u82 82) u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z206 1),Z4364,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5308,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2386,(R Z6584 u44 44),Z2386,Z2386⟩,⟨(R u127 Z3261 127),(R Z7648 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4712 u120 120),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 Z1542 94),Z5741,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2573 113),Z6790,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3555⟩,⟨⟨(R u15 Z741 15),(R Z4909 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6028,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2880 u40 40),Z6997,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4132,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5145 u120 120),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2236,Z6286,Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R Z7264 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4482,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1287,Z5489,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6668,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z7735,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4757,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,Z5838,Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6850,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩,⟨⟨(R u15 Z759 15),(R Z4935 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6078,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨Z2961,Z7036,Z2961,Z2961⟩,Z3860⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4202,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u22 Z1083 22),Z5188,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2303,Z6428,Z2303,Z2303⟩,⟨Z3189,(R Z7333 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z343 79),(R Z4543 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1390 u92 92),Z5604,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2518 49),Z6706,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3393,Z7773,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z622 15),Z4827,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1772 36),Z5868,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2697 u100 100),(R Z6884 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4999 u76 76) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2130,Z6130,Z2130,Z2130⟩,⟨Z3003,(R Z7132 u44 44),Z3003,Z3003⟩,Z3885⟩⟩,⟨⟨⟨Z141,Z4324,Z141,Z141⟩,⟨(R Z1180 u88 88),Z5254,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,(R Z6484 u92 92),Z2358,Z2358⟩,⟨(R u63 Z3233 63),Z7452,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4660,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1468 u30 30),Z5698,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2539 113),(R Z6749 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3463,(R Z7834 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R Z692 u30 30),Z4881,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1896 u38 38),Z5980,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),(R Z6934 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3735⟩,⟨⟨Z960,(R (R Z5048 u76 76) u120 120),Z960,Z960⟩,⟨(R Z2159 u44 44),(R Z6172 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z7183 u44 44) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4092 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z983 24),(R Z5099 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2187,(R Z6224 u82 82),Z2187,Z2187⟩,⟨Z3105,(R Z7248 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z221 65),Z4428,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨Z2390,Z6598,Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R Z7654 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z492,(R Z4722 u120 120),Z492,Z492⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5747 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6820 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3575⟩,⟨⟨(R u79 Z745 79),(R Z4916 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1975 102),(R Z6036 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2920 49),Z7003,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4148,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,Z5173,Z1063,Z1063⟩,⟨Z2241,Z6314,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7280 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4496,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5504,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6680 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3319,Z7739,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z556 79),Z4772,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5846,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2655 36),(R Z6858 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3619⟩,⟨⟨(R u15 Z763 15),(R Z4955 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2102,Z6086,Z2102,Z2102⟩,⟨Z2977,(R (R Z7048 u44 44) u82 82),Z2977,Z2977⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4222,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5209,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2328,Z6444,Z2328,Z2328⟩,⟨(R Z3200 u30 30),Z7360,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z375 u40 40),Z4552,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1400,Z5631,Z1400,Z1400⟩,⟨(R u113 Z2527 113),Z6716,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R Z7788 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z645 79),Z4838,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1814 u100 100),(R Z5872 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2706 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2135,Z6140,Z2135,Z2135⟩,⟨(R u90 Z3007 90),Z7139,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3930⟩⟩,⟨⟨⟨Z162,Z4340,Z162,Z162⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5261,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2367,Z6536,Z2367,Z2367⟩,⟨(R u127 Z3248 127),(R Z7474 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4676,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1478 94),(R Z5705 u120 120),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2544 49),(R (R Z6759 u44 44) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩,⟨⟨(R Z697 u30 30),Z4888,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5992,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2814 63),Z6942,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨Z966,(R Z5052 u76 76),Z966,Z966⟩,⟨Z2166,(R Z6184 u82 82),Z2166,Z2166⟩,⟨(R u127 Z3056 127),(R Z7192 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4104 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z987 24),Z5119,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2211 u44 44),(R Z6232 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3114,(R Z7254 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z237 65),Z4444,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1264 90),(R Z5451 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u102 Z2394 102),Z6624,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3270 63),(R Z7674 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4734 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5751 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6827 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3582⟩,⟨⟨(R u79 Z750 79),(R Z4920 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),Z6044,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),Z7008,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4168,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),Z5177,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2280,Z6338,Z2280,Z2280⟩,⟨(R u127 Z3163 127),(R (R Z7285 u44 44) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4512,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1364,Z5587,Z1364,Z1364⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6688 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3325,(R Z7760 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z577,Z4782,Z577,Z577⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5852,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,Z6871,Z2665,Z2665⟩,Z3639⟩,⟨⟨(R u15 Z767 15),(R Z4980 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2110,Z6098,Z2110,Z2110⟩,⟨(R Z2991 u26 26),Z7080,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4236,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z5221,Z1148,Z1148⟩,⟨Z2345,(R Z6458 u92 92),Z2345,Z2345⟩,⟨Z3214,Z7395,Z3214,Z3214⟩⟩,⟨⟨Z390,Z4630,Z390,Z390⟩,⟨Z1404,Z5649,Z1404,Z1404⟩,⟨(R u113 Z2531 113),Z6729,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3436,Z7793,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z657 79),Z4852,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1822 36),Z5954,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),(R Z6911 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3704⟩,⟨⟨Z938,(R Z5010 u76 76),Z938,Z938⟩,⟨Z2143,(R Z6152 u44 44),Z2143,Z2143⟩,⟨(R u90 Z3011 90),Z7159,(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3982⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4348,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1190 24),(R Z5265 u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2378,Z6553,Z2378,Z2378⟩,⟨(R u127 Z3252 127),Z7486,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4688,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,Z5730,Z1499,Z1499⟩,⟨(R u49 Z2548 49),(R Z6767 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R Z7847 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u94 Z714 94),Z4897,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u102 Z1956 102),Z6008,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),Z6961,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩,⟨⟨(R u24 Z971 24),(R Z5056 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2173,(R Z6196 u82 82),Z2173,Z2173⟩,⟨(R u127 Z3063 127),(R Z7199 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4038 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4056 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z976 24),Z5065,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2178,(R Z6210 u82 82),Z2178,Z2178⟩,⟨(R Z3092 u44 44),(R (R Z7222 u44 44) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z194,(R Z4358 u120 120),Z194,Z194⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5303,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨(R u102 Z2383 102),Z6566,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3257 127),(R Z7643 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨(R u94 Z1536 94),Z5737,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2569 113),Z6784,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3536⟩,⟨⟨(R u15 Z728 15),Z4903,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6020,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u24 Z2866 24),(R Z6980 u92 92),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4120 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5136,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2224,Z6260,Z2224,Z2224⟩,⟨(R Z3122 u92 92),(R Z7261 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u22 Z261 22),Z4464,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1273,(R Z5461 u120 120),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6660,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7684 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4749 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u24 Z1624 24),(R Z5832 u120 120),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2632 113),Z6846,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3595⟩,⟨⟨(R u79 Z755 79),(R Z4932 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6066,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2953 113),Z7032,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4184,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5185,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6412,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3177,(R Z7291 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z334 79),Z4540,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1387,Z5600,Z1387,Z1387⟩,⟨(R u49 Z2509 49),Z6700,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,Z7766,Z3357,Z3357⟩⟩,⟨⟨(R Z591 u44 44),(R Z4810 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1762 u100 100),(R Z5863 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6878,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3661⟩,⟨⟨(R u79 Z792 79),(R Z4990 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2119,Z6120,Z2119,Z2119⟩,⟨(R u90 Z2998 90),(R Z7114 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4318,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),Z5245,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2352,(R (R Z6474 u44 44) u92 92),Z2352,Z2352⟩,⟨(R u94 Z3223 94),(R Z7448 u44 44),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z406,Z4648,Z406,Z406⟩,⟨(R Z1416 u26 26),(R Z5660 u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2536 113),Z6744,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,Z7814,Z3456,Z3456⟩⟩,⟨⟨Z671,Z4857,Z671,Z671⟩,⟨Z1871,(R Z5964 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z6916 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3722⟩,⟨⟨Z949,(R Z5041 u76 76),Z949,Z949⟩,⟨Z2154,Z6166,Z2154,Z2154⟩,⟨(R u63 Z3024 63),Z7169,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4076 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5071,Z980,Z980⟩,⟨Z2184,(R Z6218 u82 82),Z2184,Z2184⟩,⟨(R Z3097 u44 44),(R (R (R Z7233 u44 44) u82 82) u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z207 1),Z4366,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1200 24),Z5309,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2387,Z6586,Z2387,Z2387⟩,⟨(R u127 Z3263 127),(R Z7650 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4714,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5743,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2575 113),Z6791,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3560⟩,⟨⟨(R u79 Z742 79),(R Z4910 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6030,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2912,Z6998,Z2912,Z2912⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5146,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2237,Z6292,Z2237,Z2237⟩,⟨(R u63 Z3128 63),(R Z7270 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z286 102),Z4484,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5499,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6670,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7736 u44 44),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4765 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5843,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6851 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3615⟩,⟨⟨(R u15 Z760 15),(R Z4936 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2965,(R Z7038 u82 82),Z2965,Z2965⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4204,Z88,Z88⟩,⟨(R u22 Z1086 22),Z5189,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2312,(R Z6430 u44 44),Z2312,Z2312⟩,⟨Z3194,(R (R Z7338 u44 44) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z346 79),(R Z4544 u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1392 u92 92),(R Z5605 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2524 49),Z6708,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R Z7782 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z632 15),Z4834,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u36 Z1773 36),(R Z5869 u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6899,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5000 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2131,Z6132,Z2131,Z2131⟩,⟨(R u90 Z3004 90),Z7133,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3886⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4326,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1181,(R Z5255 u120 120),Z1181,Z1181⟩,⟨Z2360,(R Z6488 u92 92),Z2360,Z2360⟩,⟨(R u63 Z3237 63),(R Z7456 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4664 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1469 u30 30),(R Z5699 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2540 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3465,(R Z7836 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z693,Z4884,Z693,Z693⟩,⟨(R u102 Z1906 102),(R Z5982 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),Z6936,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3737⟩,⟨⟨Z961,(R Z5049 u76 76),Z961,Z961⟩,⟨Z2163,(R Z6174 u82 82),Z2163,Z2163⟩,⟨(R u127 Z3049 127),(R Z7185 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4096 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z5100,Z984,Z984⟩,⟨Z2188,(R Z6226 u82 82),Z2188,Z2188⟩,⟨Z3108,(R Z7251 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z225 65),Z4438,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),Z5432,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2391 102),Z6600,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3267 63),(R (R Z7655 u44 44) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4724 u120 120),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5748,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6823 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3578⟩,⟨⟨(R u79 Z746 79),(R Z4917 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z7004 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4158,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,Z5174,Z1064,Z1064⟩,⟨Z2269,Z6320,Z2269,Z2269⟩,⟨(R u127 Z3153 127),(R Z7281 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,Z4500,Z300,Z300⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5506 u120 120),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6684 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3320,Z7744,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),Z4773,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5847 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2659 36),Z6860,(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3620⟩,⟨⟨(R u15 Z764 15),(R Z4962 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2104,Z6088,Z2104,Z2104⟩,⟨Z2986,(R Z7049 u82 82),Z2986,Z2986⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4224,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1095 22),Z5211,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2342,Z6448,Z2342,Z2342⟩,⟨(R Z3201 u30 30),Z7368,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z380,Z4622,Z380,Z380⟩,⟨Z1401,Z5642,Z1401,Z1401⟩,⟨(R u113 Z2528 113),(R Z6719 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7789 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z646 79),(R Z4846 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1815 u100 100),(R Z5907 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2707 49),(R Z6907 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5007 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2136,Z6146,Z2136,Z2136⟩,⟨Z3008,(R Z7140 u44 44),Z3008,Z3008⟩,Z3946⟩⟩,⟨⟨⟨Z173,Z4342,Z173,Z173⟩,⟨(R u24 (R u22 Z1186 22) 24),Z5262,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2375,Z6540,Z2375,Z2375⟩,⟨(R u127 Z3249 127),Z7478,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4680,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1479 94),Z5707,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2545 49),(R Z6760 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R Z7843 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u94 Z705 94),(R Z4891 u120 120),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5996,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2815 63),Z6943,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩,⟨⟨Z967,(R Z5053 u76 76),Z967,Z967⟩,⟨Z2169,(R (R Z6186 u82 82) u92 92),Z2169,Z2169⟩,⟨(R u127 Z3057 127),(R Z7193 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4108 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z988 24),Z5122,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2212 u44 44),Z6234,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3118,(R Z7255 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z239 65),Z4450,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1265 90),Z5452,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2397,Z6628,Z2397,Z2397⟩,⟨(R u63 Z3271 63),(R Z7677 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4736 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5752,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),Z6842,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3585⟩,⟨⟨(R u79 Z751 79),(R Z4922 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),(R Z6054 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),Z7026,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4169,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),Z5178,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2289 u100 100),Z6340,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3164 127),(R (R Z7286 u44 44) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4524,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1366,Z5594,Z1366,Z1366⟩,⟨(R u104 Z2491 104),Z6692,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3326,(R Z7761 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z579,Z4783,Z579,Z579⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨(R u36 Z2667 36),Z6873,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3641⟩,⟨⟨(R u15 Z768 15),(R Z4986 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2112,Z6100,Z2112,Z2112⟩,⟨Z2992,Z7081,Z2992,Z2992⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4240,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,Z5235,Z1155,Z1155⟩,⟨Z2347,(R Z6460 u92 92),Z2347,Z2347⟩,⟨(R u94 Z3218 94),(R Z7424 u92 92),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u104 Z392 104),Z4632,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1411,(R Z5650 u120 120),Z1411,Z1411⟩,⟨(R u113 Z2532 113),Z6730,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,Z7794,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z658 79),Z4853,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1828 36),Z5956,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2732 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3710⟩,⟨⟨Z939,(R Z5011 u76 76),Z939,Z939⟩,⟨Z2144,Z6156,Z2144,Z2144⟩,⟨Z3012,Z7162,Z3012,Z3012⟩,Z3984⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4350,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1191 24),Z5266,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u102 Z2379 102),Z6556,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3253 127),Z7487,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4692,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5733,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2549 49),(R Z6774 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R Z7848 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u94 Z716 94),(R Z4898 u120 120),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 Z1957 102),(R Z6010 u44 44),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2847 127),Z6969,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩,⟨⟨Z972,Z5058,Z972,Z972⟩,⟨Z2174,(R Z6198 u82 82),Z2174,Z2174⟩,⟨Z3071,(R Z7200 u82 82),Z3071,Z3071⟩,(R Z4040 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4062 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z977 24),Z5068,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2180,(R Z6212 u82 82),Z2180,Z2180⟩,⟨(R Z3094 u44 44),(R Z7224 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4360 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z5304 u120 120),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2384,Z6568,Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z7646 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z460,Z4708,Z460,Z460⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5739,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2570 113),(R Z6788 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3547⟩,⟨⟨(R u15 Z731 15),(R Z4906 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6024,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u24 Z2872 24),Z6995,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4124,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5141,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2225,Z6272,Z2225,Z2225⟩,⟨(R Z3123 u92 92),(R Z7262 u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u22 Z264 22),Z4468,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1274,Z5462,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6662,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7685 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4751,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1629 u30 30),Z5834,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2633 113),Z6847,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3596⟩,⟨⟨(R u79 Z757 79),(R Z4933 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2065 104),Z6068,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2956 113),Z7034,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4188,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z5186,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6416,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3183,(R Z7292 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z335 79),(R Z4541 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1388 u92 92),Z5601,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2511 49),Z6704,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,Z7768,Z3372,Z3372⟩⟩,⟨⟨Z618,Z4811,Z618,Z618⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨(R Z2695 u120 120),Z6879,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3665⟩,⟨⟨(R u79 Z793 79),(R Z4991 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2121,(R Z6122 u92 92),Z2121,Z2121⟩,⟨(R u90 Z3001 90),(R Z7117 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4320,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),Z5246,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,(R (R Z6476 u44 44) u92 92),Z2354,Z2354⟩,⟨Z3224,Z7450,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z411 1),Z4652,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1418 u26 26),Z5661,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2537 113),Z6747,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z7816,Z3458,Z3458⟩⟩,⟨⟨Z678,Z4858,Z678,Z678⟩,⟨Z1885,Z5968,Z1885,Z1885⟩,⟨Z2753,Z6929,Z2753,Z2753⟩,Z3724⟩,⟨⟨Z950,(R Z5046 u76 76),Z950,Z950⟩,⟨Z2155,Z6168,Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z7173 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4078 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z981 24),Z5072,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2185,(R Z6220 u82 82),Z2185,Z2185⟩,⟨Z3099,(R (R Z7235 u82 82) u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z212 1),Z4368,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1202 24),(R Z5310 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u102 Z2388 102),Z6592,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3264,(R Z7651 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R Z484 u26 26),Z4716,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5744 u120 120),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2593 u82 82),(R Z6813 u44 44),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3561⟩,⟨⟨(R u79 Z743 79),(R Z4913 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1969 102),Z6032,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2914 49),Z6999,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5167,Z1023,Z1023⟩,⟨Z2238,Z6310,Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R (R Z7278 u44 44) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4488,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5500 u120 120),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3316 u120 120),Z7737,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4766,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5844 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6852,Z2647,Z2647⟩,Z3616⟩,⟨⟨(R u15 Z761 15),(R Z4953 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2084,(R Z6082 u44 44),Z2084,Z2084⟩,⟨Z2966,(R Z7043 u82 82),Z2966,Z2966⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4210,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u22 Z1088 22) 24),(R Z5190 u120 120),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2318,(R Z6432 u44 44),Z2318,Z2318⟩,⟨Z3198,(R Z7340 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z353,Z4546,Z353,Z353⟩,⟨Z1393,Z5606,Z1393,Z1393⟩,⟨(R u113 Z2525 113),Z6712,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,Z7783,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z633 15),(R Z4835 u120 120),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1812 u100 100),(R Z5870 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6901 u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2133,Z6134,Z2133,Z2133⟩,⟨Z3005,Z7134,Z3005,Z3005⟩,Z3902⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4328,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5256,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2361,(R Z6490 u92 92),Z2361,Z2361⟩,⟨(R u63 Z3238 63),Z7458,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4668,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1470 u30 30),(R Z5702 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,(R Z6754 u82 82),Z2541,Z2541⟩,⟨Z3467,Z7837,Z3467,Z3467⟩⟩,⟨⟨(R Z694 u30 30),Z4885,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u102 Z1907 102),(R Z5984 u92 92),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6937,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3739⟩,⟨⟨Z964,(R Z5050 u76 76),Z964,Z964⟩,⟨Z2164,(R Z6176 u82 82),Z2164,Z2164⟩,⟨(R u127 Z3050 127),(R Z7186 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4098 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z5115,Z985,Z985⟩,⟨Z2189,(R Z6228 u82 82),Z2189,Z2189⟩,⟨Z3109,(R (R Z7252 u44 44) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z226 65),Z4440,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),Z5439,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u102 Z2392 102),(R Z6612 u44 44),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3268 63),(R Z7659 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z503,(R Z4728 u120 120),Z503,Z503⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5749,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z6824 u44 44) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3579⟩,⟨⟨(R u79 Z747 79),(R (R Z4918 u76 76) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,Z6040,Z1989,Z1989⟩,⟨(R u49 Z2926 49),Z7005,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4160,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,(R Z5175 u120 120),Z1065,Z1065⟩,⟨Z2271,Z6328,Z2271,Z2271⟩,⟨(R u127 Z3154 127),(R (R Z7283 u44 44) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4504 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z5507 u120 120),Z1341,Z1341⟩,⟨(R Z2477 u44 44),(R Z6685 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3323,(R Z7754 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R Z562 u76 76),Z4780,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5848,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2661 36),(R Z6869 u44 44),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3632⟩,⟨⟨(R u15 Z765 15),(R (R Z4963 u76 76) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2107,Z6092,Z2107,Z2107⟩,⟨(R Z2989 u26 26),(R Z7051 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4228,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,Z5218,Z1129,Z1129⟩,⟨Z2343,(R Z6454 u92 92),Z2343,Z2343⟩,⟨(R Z3203 u30 30),(R Z7383 u44 44),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u104 Z383 104),Z4624,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1402,Z5643,Z1402,Z1402⟩,⟨(R u113 Z2529 113),Z6721,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,(R Z7790 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z648 79),Z4847,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,(R Z5934 u44 44),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6908 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3701⟩,⟨⟨(R Z888 u26 26),(R Z5008 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2141,Z6148,Z2141,Z2141⟩,⟨(R u90 Z3009 90),Z7141,(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z179,Z4344,Z179,Z179⟩,⟨(R u24 Z1187 24),Z5263,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u102 Z2376 102),Z6548,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3250 127),(R Z7480 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4682 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1481 94),Z5728,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2546 49),(R Z6761 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R Z7845 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u94 Z709 94),Z4892,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6000,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2821 63),Z6944,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3759⟩,⟨⟨Z969,(R (R Z5054 u76 76) u120 120),Z969,Z969⟩,⟨Z2170,(R (R Z6188 u82 82) u92 92),Z2170,Z2170⟩,⟨(R u127 Z3061 127),(R (R Z7197 u44 44) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4110 u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z989 24),Z5123,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2214 u44 44),Z6244,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3119 u92 92),(R Z7256 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z244,Z4452,Z244,Z244⟩,⟨(R u90 Z1267 90),Z5457,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2401,(R Z6654 u44 44),Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R (R Z7679 u44 44) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z512,(R Z4738 u76 76),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5818,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6843 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3589⟩,⟨⟨(R u79 Z752 79),(R Z4924 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2009 104),(R Z6056 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2943 113),(R Z7028 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4172,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u86 86),Z5182,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6342,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3165 127),(R Z7287 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4528,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1367,(R Z5595 u120 120),Z1367,Z1367⟩,⟨(R u104 Z2497 104),Z6693,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3327,(R Z7762 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R Z587 u44 44),Z4801,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1737 u38 38),Z5856,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2669,(R Z6875 u44 44),Z2669,Z2669⟩,Z3652⟩,⟨⟨(R u79 Z786 79),(R Z4987 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2113,(R Z6102 u82 82),Z2113,Z2113⟩,⟨Z2994,(R Z7108 u92 92),Z2994,Z2994⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4244 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨Z2348,(R Z6464 u92 92),Z2348,Z2348⟩,⟨(R u94 Z3219 94),(R (R Z7429 u44 44) u92 92),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u104 Z394 104),Z4636,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1412,(R Z5651 u120 120),Z1412,Z1412⟩,⟨(R u113 Z2533 113),Z6738,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3439,Z7796,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z659 79),Z4854,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1834 36),Z5958,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2733 113),(R Z6913 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3716⟩,⟨⟨Z940,(R Z5035 u76 76),Z940,Z940⟩,⟨Z2145,Z6158,Z2145,Z2145⟩,⟨Z3018,(R Z7165 u44 44),Z3018,Z3018⟩,Z3990⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4352,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1192 24),Z5267,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2380,Z6560,Z2380,Z2380⟩,⟨(R u127 Z3254 127),(R (R Z7573 u44 44) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4696,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1530 94),Z5734,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2550 49),Z6776,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3501,Z7849,Z3501,Z3501⟩⟩,⟨⟨(R u94 Z717 94),Z4899,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u102 Z1959 102),(R Z6012 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2850 127),(R Z6972 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩,⟨⟨Z973,Z5060,Z973,Z973⟩,⟨Z2175,(R Z6200 u82 82),Z2175,Z2175⟩,⟨Z3075,(R Z7201 u82 82),Z3075,Z3075⟩,Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25361 ok25361)
