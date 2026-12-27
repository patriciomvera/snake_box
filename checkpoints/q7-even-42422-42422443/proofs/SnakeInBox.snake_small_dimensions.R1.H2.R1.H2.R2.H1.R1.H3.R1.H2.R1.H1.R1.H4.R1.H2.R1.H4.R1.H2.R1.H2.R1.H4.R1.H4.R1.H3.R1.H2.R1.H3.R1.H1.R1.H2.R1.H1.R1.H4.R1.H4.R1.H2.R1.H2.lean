import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s33314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 9298140877041540218896) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 1004411577682149384) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 8117369124431514189862) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 1134996726765027356) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 1080962874132037672) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1004423675531460664) (lf 135804250415303) (lf 135804250415303)) (node (lf 136904835801273) (lf 8117513241818613563434) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12147925139) (lf 1135007172595253302) (lf 12147925139) (lf 12147925139)) (node (lf 16711688377) (lf 8855301945472603127860) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763637916) (lf 8117315064743311228936) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067569) (lf 9003056044246666379320) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813397) (lf 1117012567442522202) (lf 10805813397) (lf 10805813397)) (node (lf 55531042086981) (lf 8855355995265201438784) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757368004648) (lf 7969741118750436147220) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359035) (lf 990900776921169990) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 1053944578863022218) (lf 7084360458003596869660) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 925773) (lf 1004418175557320724) (lf 925773) (lf 925773)) (node (lf 136905641205941) (lf 91266713354278) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13758603397) (lf 136350381572136) (lf 13758603397) (lf 13758603397)) (node (lf 134702322573461) (lf 1135009369000722472) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885015) (lf 1004413780731969604) (lf 16711885015) (lf 16711885015)) (node (lf 16846315739) (lf 972875381952970802) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998013082) (lf 981883680853753908) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925349) (lf 801715507710803976) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 972888576092618812) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 810727101253877776) (lf 1269911) (lf 1269911)) (node (lf 13893165191) (lf 927853679062138956) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 7748461254658811691028) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 9003056058540317540434) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1613957) (lf 927848735286345744) (lf 1613957) (lf 1613957)) (node (lf 16040452239) (lf 9150449837458353291292) (lf 16040452239) (lf 16040452239)) (node (lf 51133264076883) (lf 1004423674323501094) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880279) (lf 972868786225610790) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 1080971124630487086) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 113255335444520) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 122609103372362) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 9002983983354093436978) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14564139169) (lf 927853686511222860) (lf 14564139169) (lf 14564139169)) (node (lf 8389140541) (lf 7600923349557583544374) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 990866690986704904) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 127550597431356) (lf 3326229) (lf 3326229))) (node (node (lf 532513) (lf 8043591143241168617488) (lf 532513) (lf 532513)) (node (lf 127556637982856) (lf 1080977167783460942) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194319) (lf 7969876226739257507860) (lf 16175194319) (lf 16175194319)) (lf 3162451))) (node (node (node (lf 13356032135) (lf 819744752848519196) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 9150666010240467468316) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 122607492366386) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955257345633878072) (lf 8560118005998136262698) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161191059) (lf 1080962877555081268) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 1135043453861691432) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 7231790284410349322248) (lf 8389369941) (lf 8389369941)) (node (lf 2105583) (lf 8560172056890246201400) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 1080977173353726030) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 8855301948771138011194) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 945830695786921992) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 945863681135755332) (lf 3326247) (lf 3326247))) (node (node (lf 10846928735012546469894) (lf 9298023783451228373008) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 129207314800843) (lf 1135026961187029076) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 972858890620960788) (lf 17248952553) (lf 17248952553)) (lf 3539297)))) (node (node (node (node (lf 90119) (lf 3342709) (lf 90119) (lf 90119)) (node (lf 57728185999369) (lf 819740897712603164) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738501) (lf 1004423672310235144) (lf 14832738501) (lf 14832738501)) (node (lf 66528305913909) (lf 7231952430489609371686) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1663115) (lf 107214463729704) (lf 1663115) (lf 1663115)) (node (lf 7852171315) (lf 918834384642424872) (lf 7852171315) (lf 7852171315)) (node (lf 9076798002144061571270) (lf 122608700391484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 8560280135584721895466) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12147925125) (lf 918836589504331834) (lf 12147925125) (lf 12147925125)) (node (lf 67624059232307) (lf 918833285667848244) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 6567806576947399835656) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 945863679390810172) (lf 1056889) (lf 1056889))) (node (node (lf 270363) (lf 1135039060579942512) (lf 270363) (lf 270363)) (node (lf 11953940561512599404548) (lf 8043708263219759530048) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145191) (lf 8117333085738890510356) (lf 16175145191) (lf 16175145191)) (node (lf 3506491) (lf 8117513259410799607882) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 7315365931) (lf 9150395794262824747036) (lf 7315365931) (lf 7315365931)) (node (lf 1728595) (lf 1099000914557960212) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 7969876236634862157862) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 112160656195722) (lf 878300895061114926) (lf 112160656195722) (lf 112160656195722)) (node (lf 1098979476296319124) (lf 963875879145439272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765696388745191374922) (lf 122608700719172) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846119099) (lf 1098976173398392882) (lf 16846119099) (lf 16846119099))) (node (node (lf 14563860629) (lf 927847087293972544) (lf 14563860629) (lf 14563860629)) (node (lf 35738222026781) (lf 8043744285419708792884) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 7305739390291907379208) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 972892974139195452) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 927820693310341136) (lf 1237135) (lf 1237135)) (node (lf 14564253893) (lf 963882476215369804) (lf 14564253893) (lf 14564253893)) (node (lf 1126030764498567338) (lf 882786895388966932) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3211591) (lf 1044953868054364248) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 981891930814890000) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 9298077833243826683932) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 1004400584847409194) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 9003001991155533185062) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 819754099167117364) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 1135020364117164072) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 122609640243282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946164) (lf 1044932977333436466) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 972878685320429716) (lf 981896882039767116) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723570810909) (lf 927841584434233398) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 7453367386077380771848) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 7969885260326791331908) (lf 3490077) (lf 3490077))) (node (node (lf 1319057) (lf 7084369458605781860368) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 8855401038958056620110) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 9002893894868871446548) (lf 16040911055) (lf 16040911055)) (lf 3408215))) (node (node (node (lf 9740061023700435124228) (lf 878307490923020316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11289920815357227327506) (lf 95663149137960) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 102762974726248130400632900) (lf 1004418177570586674) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775456473) (lf 891806189405831210) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161240211) (lf 1135014320561684532) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119913) (lf 7084369478396991160372) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 7969660047360073564168) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 8560199078488010473528) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 1135020368882270286) (lf 14698373275) (lf 14698373275)) (node (lf 17248559289) (lf 9298077849736501100602) (lf 17248559289) (lf 17248559289)) (node (lf 15638257863) (lf 972852293551194120) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 972885278900027460) (lf 3162419) (lf 3162419))) (node (node (lf 127005875364007) (lf 9150503874056812068880) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 8855419057754612645974) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255348851) (lf 9003001981259928535060) (lf 8255348851) (lf 8255348851)) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 3154468875) (lf 927827290380107804) (lf 3154468875) (lf 3154468875)) (node (lf 1071978770998051014) (lf 1004393986301149204) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434528969722038816768052) (lf 8560118003799113007142) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624369291) (lf 112161125400616) (lf 13624369291) (lf 13624369291)) (node (lf 3825639445) (lf 1080963973643681832) (lf 3825639445) (lf 3825639445)) (node (lf 9076798001593970114710) (lf 122610042732604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 1098971775352274986) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 102265520816186) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 9298077846437966217268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337443753328672) (lf 7748398197666958622728) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1056833) (lf 107759387836476) (lf 1056833) (lf 1056833))) (node (node (lf 188431) (lf 6862891436130552741904) (lf 188431) (lf 188431)) (node (lf 13758931077) (lf 981890277923520576) (lf 13758931077) (lf 13758931077)) (node (lf 16712016101) (lf 7305712375291212873748) (lf 16712016101) (lf 16712016101)) (node (lf 3408193) (lf 9003002010946742485066) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 89619861667856) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 8043618171436002656284) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63228026216531) (lf 860288695038050342) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 8117459196424061763622) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 864786796906020910) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 1135012667535654952) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 1004421477447696454) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 7969939293626715226162) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805747849) (lf 981890282822516800) (lf 10805747849) (lf 10805747849)) (node (lf 68723570860085) (lf 9150566944242804670516) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 1098993765584617532) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 1116971880478474256) (lf 1826959) (lf 1826959)) (node (lf 14564253833) (lf 1135019264605585484) (lf 14564253833) (lf 14564253833)) (node (lf 8389501005) (lf 972858889278554132) (lf 8389501005) (lf 8389501005)) (node (lf 3162443) (lf 1098999263142969436) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 1116999919636250640) (lf 9597689991) (lf 9597689991)) (node (lf 16174669969) (lf 9298086840443081441308) (lf 16174669969) (lf 16174669969)) (node (lf 46734814781461) (lf 1004410480452206634) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 6789203553321033809962) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319057) (lf 878307492533633076) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651925142) (lf 138546787287080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 122610042896472) (lf 8389369947) (lf 8389369947)) (node (lf 140754468896988) (lf 972878680487854136) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1269787) (lf 1135019269370642508) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 963870381587464246) (lf 516151) (lf 516151)) (node (lf 827461) (lf 9002893888271801679880) (lf 827461) (lf 827461)) (node (lf 3440927) (lf 7748542345840383574084) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 837748701165731856) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 9298140911126400680014) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974385) (lf 9002920916466635718676) (lf 1974385) (lf 1974385)) (lf 3391835))) (node (node (node (lf 1188972292932182022) (lf 89620667334684) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 102816485367955) (lf 819754091852234792) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106587159) (lf 1099000916571226162) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283609) (lf 1044928579018129450) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 46732801187861) (lf 918841538581725238) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 8855274923874838855732) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718491165) (lf 9002677715489687502856) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 945857084065988664) (lf 2023647) (lf 2023647))) (node (node (lf 10478020867438799962132) (lf 131954482479188) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 581699) (lf 9298086856935755857978) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 9003001974662858768392) (lf 16577781959) (lf 16577781959)) (node (lf 3375413) (lf 1044942872938086468) (lf 3375413) (lf 3375413))) (node (node (lf 1035923583015338118) (lf 9298086833846011674640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996997) (lf 1004384089891045384) (lf 5167996997) (lf 5167996997)) (node (lf 16577896691) (lf 6789167522324991524902) (lf 16577896691) (lf 16577896691)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 129204361715851) (lf 1080949679992406044) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 122605479100436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 891803990382575654) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13758603403) (lf 117658683621416) (lf 13758603403) (lf 13758603403)) (node (lf 7852171285) (lf 102260219002920) (lf 7852171285) (lf 7852171285)) (node (lf 8120901719) (lf 12818677820) (lf 8120901719) (lf 8120901719)) (node (lf 16980599027) (lf 8560118010396182773810) (lf 16980599027) (lf 16980599027))) (node (node (lf 1761431) (lf 981891933633462330) (lf 1761431) (lf 1761431)) (node (lf 138001260044443) (lf 8855364995867386429492) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 801715504489578504) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 990900775847247932) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 7895909104260166680592) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 8855419045659984740416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 801722104780570644) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 972892975481421906) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122437) (lf 878307490117713936) (lf 1122437) (lf 1122437)) (node (lf 11745452175) (lf 7600923335263932383260) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 1004411579695415334) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 945847188461338662) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 107214061338670) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 981896874993221672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 1004418179181199434) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 9002956961756329164850) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14563844233) (lf 1116999922857476160) (lf 14563844233) (lf 14563844233)) (node (lf 4362575925) (lf 9298276004821570879540) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 891787497708158984) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 1098997064119550012) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 7527082309176361648144) (lf 4362346525) (lf 4362346525)) (node (lf 15637979273) (lf 9150666036628746534988) (lf 15637979273) (lf 15637979273)) (node (lf 7584210991) (lf 1098959680723976212) (lf 7584210991) (lf 7584210991)) (lf 3178833))) (node (node (node (lf 11208351879) (lf 783715955829489692) (lf 11208351879) (lf 11208351879)) (node (lf 16107552912) (lf 1116978477548601372) (lf 16107552912) (lf 16107552912)) (node (lf 51133264076821) (lf 1004421475568648234) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445950943288) (lf 9002812842170206535722) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 927848737702264884) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 1080983764853276712) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 127558314983528) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 1098979471933276216) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 963883583041880142) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 7527136375461634375738) (lf 1564855) (lf 1564855)) (node (lf 134155989721284) (lf 9002920909869565952008) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260709) (lf 9002920942854914785348) (lf 3260709) (lf 3260709))) (node (node (lf 1315106070263562244) (lf 7527136352371890192400) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 129206509478091) (lf 1080981565829988436) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194665) (lf 945837292856688660) (lf 7584194665) (lf 7584194665)) (lf 3408225))) (node (node (node (lf 1122439) (lf 981891931620196380) (lf 1122439) (lf 1122439)) (node (lf 8929061901273753084066) (lf 927840484519739432) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713690646) (lf 1004413779926663224) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905641107641) (lf 882798992701292586) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981059645083369476) (lf 963877534855512118) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 7600923348458071916596) (lf 16711622839) (lf 16711622839)) (node (lf 139103053652125) (lf 7231871349203642138632) (lf 139103053652125) (lf 139103053652125)) (node (lf 1827007) (lf 8560280143281303289912) (lf 1827007) (lf 1827007))) (node (node (lf 10478164998020038606868) (lf 1080981571400237142) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 8855419042361449857082) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 6567788569145960087572) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506487) (lf 7969939304621831503942) (lf 3506487) (lf 3506487))) (node (node (lf 2751782921) (lf 1116971880478834704) (lf 2751782921) (lf 2751782921)) (node (lf 59929625469003) (lf 1004403881100640264) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880275) (lf 6789203551122010554406) (lf 16577880275) (lf 16577880275)) (lf 3195245))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 3825541129) (lf 9150666003643397701648) (lf 3825541129) (lf 3825541129)) (node (lf 121509793849541) (lf 1004413776705437704) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 8560090982201348735014) (lf 2007157) (lf 2007157))) (node (node (lf 1171595) (lf 1135014318951071772) (lf 1171595) (lf 1171595)) (node (lf 3825639475) (lf 1116991671687872552) (lf 3825639475) (lf 3825639475)) (node (lf 135804116164807) (lf 105015709368376) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 945849387484594218) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 99516339626131) (lf 1135014320695902262) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 9150449850652492824628) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138553297830044) (lf 8560036922513145774088) (lf 138553297830044) (lf 138553297830044)) (node (lf 1056893) (lf 1098979471933669432) (lf 1056893) (lf 1056893))) (node (node (lf 14832378013) (lf 1135026965952036954) (lf 14832378013) (lf 14832378013)) (node (lf 46734412128261) (lf 9150503900445091135552) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196226605860044840) (lf 8560036929110215540756) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3391803) (lf 9003002008747719229510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 7527082315773431414812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 630801) (lf 1004421474092253204) (lf 630801) (lf 630801)) (node (lf 139104664461493) (lf 1098969576328626214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85771571773572) (lf 138549404860456) (lf 85771571773572) (lf 85771571773572)) (node (lf 134702591025301) (lf 918839882200645672) (lf 134702591025301) (lf 134702591025301)) (node (lf 2040025) (lf 1004418178778546244) (lf 2040025) (lf 2040025)) (node (lf 16846315707) (lf 990889780730888242) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 1080962874132299828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 9002812823478508863496) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 990902974870536252) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 819734300642836496) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 7896134317226884448332) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 8117396136133673811988) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 1098993765584830546) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 89619862028304) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 9298023790048298139676) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 105014501408806) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 9002983976757023670310) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 1116988376039227438) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 963883575726948392) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 1099000918181838922) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 8560280139982768406578) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14564139145) (lf 112161125466188) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311901) (lf 9150449851752004452406) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 1044909887320457224) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 1099005860212703292) (lf 3375389) (lf 3375389))) (node (node (lf 1319069) (lf 8855247882485865283600) (lf 1319069) (lf 1319069)) (node (lf 1044953874094915720) (lf 1117005965339295822) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175194287) (lf 8117450179329202356244) (lf 16175194287) (lf 16175194287)) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 837759151358033948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439284441139) (lf 9298239962830412316700) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 1004410480989077554) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554793) (lf 828755797172748330) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 1116991674574110772) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 810743596075876398) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820701) (lf 7305577260705321746440) (lf 6241820701) (lf 6241820701)) (node (lf 2105567) (lf 882806689282687032) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 1117005968225271886) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 9150449853951027707962) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6912794663) (lf 9002956938666584981512) (lf 6912794663) (lf 6912794663)) (node (lf 3522857) (lf 9002956971651933814852) (lf 3522857) (lf 3522857))) (node (node (lf 10847144907794660253702) (lf 7600977371862391160848) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120410416439435) (lf 1117024657037197396) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541480) (lf 9002983966861419020308) (lf 140753663541480) (lf 140753663541480)) (lf 3162467)))) (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 10920940896786378440712) (lf 837755296490520604) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120960038027460) (lf 105012488142856) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727329169461) (lf 7305739406784581795878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476787339) (lf 100066497314856) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 927841584031383592) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191327264458147414166) (lf 122608834625596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 990885383758381098) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 810733704834072708) (lf 918841538850160698) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 67624059232299) (lf 8043699249423435006004) (lf 67624059232299) (lf 67624059232299)) (node (lf 761945) (lf 6789167505832317108232) (lf 761945) (lf 761945)) (node (lf 8658034753) (lf 972885277557686332) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 1135043458626453624) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 8855365002464456196160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016103) (lf 765693307761541140) (lf 16712016103) (lf 16712016103)) (node (lf 3522875) (lf 9002956974950468698186) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 892989) (lf 9297969746852769595420) (lf 892989) (lf 892989)) (node (lf 50033618231379) (lf 860280998456541222) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 8560172046994641551398) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 112160656146564) (lf 819750800632234030) (lf 112160656146564) (lf 112160656146564)) (node (lf 1098979476296319124) (lf 981890277923356712) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765561280206010400794) (lf 1099000917779185732) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9298289549712696230074) (lf 882803390747803698) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416376969) (lf 927848738507571264) (lf 12416376969) (lf 12416376969)) (node (lf 68723839311931) (lf 8855401024664405458996) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 7453313342881852227592) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 990907372917112892) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 79170474672144) (lf 1564823) (lf 1564823)) (node (lf 15637995717) (lf 981896874993287244) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930637) (lf 891794094777925652) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227975) (lf 9003056061838852423768) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 1080953530431176720) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 8043708243428550230044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 105014769451050) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 1044926380263669798) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784712) (lf 878301994975412276) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 117653516222504) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 1098993770618060882) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 1098976173398786098) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 972878684649324680) (lf 1080976071694614604) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8389107741) (lf 7896134305132256542774) (lf 8389107741) (lf 8389107741)) (node (lf 893029) (lf 7748515291257270468616) (lf 893029) (lf 893029)) (node (lf 3522845) (lf 8117459212916736180292) (lf 3522845) (lf 3522845))) (node (node (lf 1581217) (lf 7896026197850478526480) (lf 1581217) (lf 1581217)) (node (lf 50033081294923) (lf 9150548944137946316878) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 7748524305053594992660) (lf 16040911023) (lf 16040911023)) (lf 3424599))) (node (node (node (lf 1188959098322862084) (lf 918841536836894748) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816619602099) (lf 963865983540641832) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632852) (lf 1004421476105519154) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775456441) (lf 909820588183748650) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 837769597188259894) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 819754093865517108) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556749) (lf 8117233999950018412552) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056415) (lf 909828287046959160) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 117660831105108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231119008) (lf 927843783457488954) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 9002983960264349253640) (lf 15638257831) (lf 15638257831)) (node (lf 3277107) (lf 9002983993249698086980) (lf 3277107) (lf 3277107))) (node (node (lf 127005338427527) (lf 927820693713305616) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058123378647646346) (lf 9298276037806919712880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 1044916484659019796) (lf 7852679251) (lf 7852679251)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 7181033515) (lf 85767544438812) (lf 7181033515) (lf 7181033515)) (node (lf 999912930287337614) (lf 1004396185324437524) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676543674628493180980) (lf 828753598149492774) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624500363) (lf 113260637044776) (lf 13624500363) (lf 13624500363)) (node (lf 7852204085) (lf 1116992771199516712) (lf 7852204085) (lf 7852204085)) (node (lf 1777753) (lf 120959097602108) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 828760191998033970) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237139) (lf 107214866645050) (lf 1237139) (lf 1237139)) (node (lf 102816351084699) (lf 927840484922605620) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 8560054936911655288840) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 1098986069003108412) (lf 17249050873) (lf 17249050873))) (node (node (lf 516111) (lf 7084252365015470014480) (lf 516111) (lf 516111)) (node (lf 1026932878448541828) (lf 1080969471202066496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712081641) (lf 7748434233061047418900) (lf 16712081641) (lf 16712081641)) (node (lf 3440961) (lf 1044946171472969802) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 810737552788455440) (lf 172037) (lf 172037)) (node (lf 11142328850567594852366) (lf 8855274910680699322396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 1004403883113906214) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 891803992932794406) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 878307492130979886) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 927853678659469352) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 1004423676470984774) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 8117513246216660074546) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416458901) (lf 981891934036115520) (lf 12416458901) (lf 12416458901)) (node (lf 4094124061) (lf 9298140896832749518900) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 828737105475076104) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 990910671452045372) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627507527822) (lf 6641611572038928285712) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637995657) (lf 8855401037858544992332) (lf 15637995657) (lf 15637995657)) (node (lf 110016824881924623630630988) (lf 990873288056471572) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195211) (lf 1099005860212736104) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 1134996725959720976) (lf 10134560903) (lf 10134560903)) (node (lf 16174817425) (lf 963856087936303132) (lf 16174817425) (lf 16174817425)) (node (lf 64327135158293) (lf 1004411579963850794) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305946681) (lf 801734196187250730) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1204243) (lf 918833290969448500) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 981902372551442472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 1099000919121363032) (lf 6241869853) (lf 6241869853)) (node (lf 1056891) (lf 990893079265771576) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 113260637093966) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 1080963973643927606) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 891787500258377736) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 8117477227315245695044) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 8855274904083629555728) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 9150666037728258162766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856946281) (lf 7969939277134040809492) (lf 62129856946281) (lf 62129856946281)) (lf 3490139))) (node (node (node (lf 1188972292932182020) (lf 107212853379100) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 133603213615283) (lf 837768490630152232) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104419557713788998) (lf 122607895019576) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956283577) (lf 93465736609834) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182836931262867980292) (lf 927841589735833654) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416639157) (lf 9150422829054728552500) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766861) (lf 6272640657369000624136) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023615) (lf 9002956965054864048184) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875818004) (lf 136352529055828) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 614467) (lf 1080966172667183162) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1044909887589253128) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 9003056050843736145988) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981061849222) (lf 963849490866536464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241755211) (lf 1004393985495842824) (lf 6241755211) (lf 6241755211)) (node (lf 16846332147) (lf 765703200144965670) (lf 16846332147) (lf 16846332147)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 1116978477548240924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647245) (lf 1004410478975811604) (lf 647245) (lf 647245)) (node (lf 139104664576181) (lf 972868784883204134) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537279621) (lf 119857706909736) (lf 10537279621) (lf 10537279621)) (node (lf 93091568025198314593337364) (lf 963872580610506792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901717) (lf 14966161468) (lf 8120901717) (lf 8120901717)) (node (lf 16980599019) (lf 828760195219259442) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 1080966176089964602) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 9150512901047276126260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942187) (lf 7748434226463977652232) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 1044943972181000252) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319055) (lf 8855139796094808195088) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 9150566950839874437184) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 9002812830075578630164) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 9002984000946279481426) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 918823943845543952) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 864776895999770652) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 1004413778718703654) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 9002956955159259398182) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 963877534318641198) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 1080976068271767592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1004421477716131914) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 8117540267814424346674) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14564139157) (lf 1135012670153392192) (lf 14564139157) (lf 14564139157)) (node (lf 35738221977629) (lf 837769591886659638) (lf 35738221977629) (lf 35738221977629)) (node (lf 8929278100447367282850) (lf 909801896486076424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 1044956066809086012) (lf 3178773) (lf 3178773))) (node (node (lf 270365) (lf 7600869285471334072336) (lf 270365) (lf 270365)) (node (lf 15638143113) (lf 9298276018015710412876) (lf 15638143113) (lf 15638143113)) (node (lf 7449731119) (lf 7305793440084505690132) (lf 7449731119) (lf 7449731119)) (lf 3211601))) (node (node (node (lf 13355835527) (lf 878297595318222876) (lf 13355835527) (lf 13355835527)) (node (lf 131954281660560) (lf 1134992876326518812) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610181) (lf 105014769844266) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950812216) (lf 828755793951522858) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659219) (lf 107214463991860) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 1117012562409111592) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398229021) (lf 134155384815724) (lf 51133398229021) (lf 51133398229021)) (node (lf 14093889000144529899582) (lf 7453367412465659838520) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10537361547) (lf 981897979403911246) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 7600923351756606799930) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 7969939270536971042824) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 7969939303522319876164) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 7600923328666862616592) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 1135024762163740756) (lf 113813212455051) (lf 113813212455051)) (node (lf 8657969261) (lf 9002956945263654748180) (lf 8657969261) (lf 8657969261)) (lf 3440993))) (node (node (node (lf 1122437) (lf 1080953531236483100) (lf 1122437) (lf 1122437)) (node (lf 8929043885775664726162) (lf 98961684070440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748167) (lf 1004418177973239864) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956185305) (lf 8117459198623085019178) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 83418980840616371454885892) (lf 981884785264377910) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 864790090139303988) (lf 12953526453) (lf 12953526453)) (node (lf 138553297944780) (lf 7305658325498614562824) (lf 138553297944780) (lf 138553297944780)) (node (lf 9445859000902036996286) (lf 990893080339775544) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164998020239958036) (lf 1135024766928781398) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1663171) (lf 9298239979323086733370) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 747678906030800916) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 8117513257211776352326) (lf 3522871) (lf 3522871))) (node (node (lf 7046766631) (lf 1134986279256752144) (lf 7046766631) (lf 7046766631)) (node (lf 6241755205) (lf 74771019038728) (lf 6241755205) (lf 6241755205)) (node (lf 16577880243) (lf 801731997163995174) (lf 16577880243) (lf 16577880243)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 7046897705) (lf 9298239956233342550032) (lf 7046897705) (lf 7046897705)) (node (lf 13758980293) (lf 1004418174752014344) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867093) (lf 801732000385220646) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269899) (lf 95668450738216) (lf 1269899) (lf 1269899)) (node (lf 4094074931) (lf 1135006070465789992) (lf 4094074931) (lf 4094074931)) (node (lf 135804116164759) (lf 122607895412792) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360888) (lf 9002956957358282653738) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312389) (lf 864793393975787578) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 9298023803242437673012) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 747672312182259720) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 891820483057057852) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832345237) (lf 1117024662070427760) (lf 14832345237) (lf 14832345237)) (node (lf 11953940565911115702338) (lf 9298077853035035983936) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13282196226605860028456) (lf 9002758786880050085908) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440955) (lf 1044943972449714246) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 499755) (lf 810733700471226396) (lf 499755) (lf 499755)) (node (lf 925713) (lf 1004423673115541524) (lf 925713) (lf 925713)) (node (lf 1135043461982863588) (lf 7453367402570055188518) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918820095555354756) (lf 138551552344104) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 101167217918100) (lf 927847081589604392) (lf 101167217918100) (lf 101167217918100)) (node (lf 1794139) (lf 1004421477313478724) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1044932977064640562) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659209) (lf 918839888039215168) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026805) (lf 1116991671688134708) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876163) (lf 828737102253850632) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1044946171204288572) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 864770297587630096) (lf 1564827) (lf 1564827)) (node (lf 15503777927) (lf 8855365009061525962828) (lf 15503777927) (lf 15503777927)) (node (lf 16846250155) (lf 828743702544842772) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 990910672525819992) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 107212048072720) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 918820091528314908) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610195) (lf 122606687453222) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781975) (lf 8560280133385698639910) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 1135002774548742190) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 1080977167783411752) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1004421478253002834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 990889781804892210) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828750302433935496) (lf 112163272949836) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4094074909) (lf 918834385179476022) (lf 4094074909) (lf 4094074909)) (node (lf 860261) (lf 74774038937608) (lf 860261) (lf 860261)) (node (lf 3391773) (lf 134148204101692) (lf 3391773) (lf 3391773))) (node (node (lf 10805813393) (lf 9150395787665754980368) (lf 10805813393) (lf 10805813393)) (node (lf 127557845958792) (lf 1135020364117213262) (lf 127557845958792) (lf 127557845958792)) (node (lf 16040943823) (lf 8560172037099036901396) (lf 16040943823) (lf 16040943823)) (lf 3490133))) (node (node (node (lf 1122313) (lf 878304192388087836) (lf 1122313) (lf 1122313)) (node (lf 11289920813158069854226) (lf 9298275991627431346204) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 64327672045589) (lf 1004411580500721714) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554777) (lf 9002839863767970807850) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161207443) (lf 1116999922052169780) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 9150395804158429397038) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 7453151213295266594824) (lf 8389369933) (lf 8389369933)) (node (lf 2105535) (lf 9002893914660080746552) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 1117005970372755534) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 9298023806540972556346) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 8117540244724680163336) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 8117540277710028996676) (lf 3359023) (lf 3359023))) (node (node (lf 10847144912192706764806) (lf 918813494458548240) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634058124478226456770) (lf 1135039055815114836) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 8560280123490093989908) (lf 1990771) (lf 1990771)) (lf 3195235)))) (node (node (node (node (lf 155659) (lf 3375481) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 864776894657396764) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 122604674187272) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389300) (lf 7969822193439333613606) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624270987) (lf 102265520603176) (lf 13624270987) (lf 13624270987)) (node (lf 4094107701) (lf 100061195714600) (lf 4094107701) (lf 4094107701)) (node (lf 9076798002144061571222) (lf 122609103093820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 9003001993354556440618) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 927843788759089210) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 8855355988668131672116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1056861) (lf 765686707470549000) (lf 1056861) (lf 1056861)) (node (lf 1056881) (lf 990899676335603772) (lf 1056881) (lf 1056881))) (node (node (lf 221207) (lf 702640709391581200) (lf 221207) (lf 221207)) (node (lf 97926681115943859833552900) (lf 9150512907644345892928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803301) (lf 801722101559345172) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 972888577434910794) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 819740899725983772) (lf 1433647) (lf 1433647)) (node (lf 63227757764691) (lf 1004396186532397094) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135041812513980596) (lf 882796793678037030) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 112160656195716) (lf 878301994572759086) (lf 112160656195716) (lf 112160656195716)) (node (lf 134152566751380) (lf 1080969471201902632) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765696388745191374874) (lf 1004413780866187334) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2072701) (lf 9002893911361545863218) (lf 2072701) (lf 2072701))) (node (node (lf 14563860617) (lf 107215269298240) (lf 14563860617) (lf 14563860617)) (node (lf 4094124085) (lf 9150548929844295155764) (lf 4094124085) (lf 4094124085)) (node (lf 1892547) (lf 7748461248061741924360) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1044950569250865212) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 963849490866176016) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 1080976068271833164) (lf 13356277897) (lf 13356277897)) (node (lf 8389533805) (lf 909808493555843092) (lf 8389533805) (lf 8389533805)) (node (lf 3293511) (lf 1098997064119713880) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 1080971122617221136) (lf 4764803079) (lf 4764803079)) (node (lf 12953444497) (lf 8855364982673246896156) (lf 12953444497) (lf 12953444497)) (node (lf 51132995624981) (lf 122606955495466) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 9003056034351061729318) (lf 2039929) (lf 2039929))) (node (node (lf 1187983) (lf 837768497676632116) (lf 1187983) (lf 1187983)) (node (lf 7010591510958326464662) (lf 131948912214056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 1099000918718709842) (lf 6241869909) (lf 6241869909)) (node (lf 140754468946140) (lf 882806686598266936) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 972878685320429704) (lf 1080976073842098252) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 532543) (lf 9150512902146787754038) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 7969876220142187741192) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 891820485607211076) (lf 3359007) (lf 3359007))) (node (node (lf 12953329809) (lf 9150404794865009737744) (lf 12953329809) (lf 12953329809)) (node (lf 58829174300683) (lf 8855419053356566134862) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040714415) (lf 9002902902068126203924) (lf 16040714415) (lf 16040714415)) (lf 3490135))) (node (node (node (lf 9740061023700435124228) (lf 927831143905607708) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617462112403) (lf 1080959575597105192) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 1004423675128807474) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 972870983906459690) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511056563710617616424) (lf 9150404814656219037748) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 51132995575837) (lf 8559955857719852957704) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056383) (lf 8117513249515194957880) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 119857706909780) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 8855364999165921312826) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 8560280116893024223240) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 990899677409542212) (lf 3309875) (lf 3309875))) (node (node (lf 819750800901554310) (lf 8855364976076177129488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 122606687084582) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 9003056024455457079316) (lf 7852679219) (lf 7852679219)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 102816082649227) (lf 963856087935942684) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 1004400583371014164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187076642734132) (lf 9002839861568947552294) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10537279627) (lf 113262784528424) (lf 10537279627) (lf 10537279627)) (node (lf 4094074901) (lf 864793387331960872) (lf 4094074901) (lf 4094074901)) (node (lf 5973401685) (lf 122610311200828) (lf 5973401685) (lf 5973401685)) (node (lf 8255332443) (lf 7748461271151486107698) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237127) (lf 963877535123947578) (lf 1237127) (lf 1237127)) (node (lf 138001260109995) (lf 7896134304032744914996) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 765686710691774472) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 945864778902454332) (lf 17249050865) (lf 17249050865))) (node (node (lf 10551816850932691550222) (lf 7600761199080276983824) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1630279) (lf 1116998268757901376) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 7969795161945964691476) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506497) (lf 1098989367538319434) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 878304191582781456) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 9150422815860589019164) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 122606687060006) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 909818391442309158) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 927848737299611694) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 112155823800360) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 122608834936902) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 8560235103986494619698) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14563942549) (lf 1080969474624847936) (lf 14563942549) (lf 14563942549)) (node (lf 8389107771) (lf 9150666023434607001652) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 9002839845076273135624) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1044953867785797692) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 6862999522521609830416) (lf 1318945) (lf 1318945)) (node (lf 15638143173) (lf 9150548943038434689100) (lf 15638143173) (lf 15638143173)) (node (lf 1957999) (lf 1044916484390223892) (lf 1957999) (lf 1957999)) (lf 3244363))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 11208302727) (lf 11208302727)) (node (lf 12886327440) (lf 981870486714220572) (lf 12886327440) (lf 12886327440)) (node (lf 51133264076869) (lf 1004413778987139114) (lf 51133264076869) (lf 51133264076869)) (node (lf 66527500640313) (lf 7231925411090868355114) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422724115) (lf 918841538447507508) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1080981565829988392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 122610311331932) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056887) (lf 1044936275599523896) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 113262784577614) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 1135007169977679926) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 9002902895471056437256) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 8560199085085080240196) (lf 3195173) (lf 3195173))) (node (node (lf 434217) (lf 9150422809263519252496) (lf 434217) (lf 434217)) (node (lf 99740291233316286277107722) (lf 9298239990318203011150) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211053) (lf 8117513229723985657876) (lf 7584211053) (lf 7584211053)) (lf 3318163))) (node (node (node (lf 9731907719) (lf 963877533110681628) (lf 9731907719) (lf 9731907719)) (node (lf 102816619585683) (lf 864790088797028392) (lf 102816619585683) (lf 102816619585683)) (node (lf 12617969311018801217558) (lf 1004410481391730744) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 136905641238745) (lf 1098971775351881770) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981046450943836164) (lf 927848737836482614) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 9297996781644673400884) (lf 12953526455) (lf 12953526455)) (node (lf 121510733389981) (lf 6789149491433807593480) (lf 121510733389981) (lf 121510733389981)) (node (lf 1958111) (lf 8560262128882793775160) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 138551552344148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1135009369000935482) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 9003056017858387312648) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 1098986069003436100) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 981863889644453904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315497035) (lf 1004396184519131144) (lf 7315497035) (lf 7315497035)) (node (lf 16443662547) (lf 8560054953404329705510) (lf 16443662547) (lf 16443662547)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 1053944579064422562) (lf 1134992876326158364) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 925775) (lf 1004411578487455764) (lf 925775) (lf 925775)) (node (lf 139104933028069) (lf 990883183661121574) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13758505093) (lf 119859854393384) (lf 13758505093) (lf 13758505093)) (node (lf 101716973740181) (lf 1080966172666970152) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885015) (lf 134155384815676) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 9002839868166017318962) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 1080971125435793466) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078634) (lf 9298086853637220974644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13060808272824844976194) (lf 7969795155348894924808) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17248952513) (lf 108858899480636) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564833) (lf 9150287701274697891856) (lf 1564833) (lf 1564833)) (node (lf 14430101703) (lf 9298140903429819285568) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 828743699323617300) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 9003002015344788996178) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 918841536031588368) (lf 13221568645) (lf 13221568645)) (node (lf 11745419407) (lf 8043645193033766928412) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 1004418176765280294) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 8117540261217354580006) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 981891932828155950) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 1117004865827602472) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1004423676739420234) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 8560262125584258891826) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416458889) (lf 1135014321366990912) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311925) (lf 8855274924974350483510) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 945830694041911304) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 120953527566396) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 810727103401459728) (lf 4362346513) (lf 4362346513)) (node (lf 127557845958852) (lf 963883575726997582) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175194347) (lf 7453367392674450538516) (lf 16175194347) (lf 16175194347)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 11208417415) (lf 11208417415)) (node (lf 131954281660560) (lf 9150548916650155622428) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972254741) (lf 122606955888682) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643491687329514818043960) (lf 7231952432688632627242) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403094675) (lf 963877534721294388) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 1117024657037197352) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 6567707497755597504520) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 7748515317645549535288) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 981897981551394894) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 864793388674187322) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 8117513223126915891208) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 8117513256112264724548) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 864770298930003984) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 1080983764853276756) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 8117540251321749930004) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490145))) (node (node (node (lf 1187977) (lf 1080971123422527516) (lf 1187977) (lf 1187977)) (node (lf 8929061900174174208146) (lf 963869282075574312) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415315) (lf 972882535221231672) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956185273) (lf 891806191956049962) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981059645553156100) (lf 1080963977066709046) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 136902151184565) (lf 7896071253637961613364) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510666272924) (lf 7453232278088559411208) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105473) (lf 9003002001051137835064) (lf 2105473) (lf 2105473))) (node (node (lf 10537361557) (lf 1080983768276009050) (lf 10537361557) (lf 10537361557)) (node (lf 1728707) (lf 7600977398250670227520) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 7231871355800711905300) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277113) (lf 9002956972751445442630) (lf 3277113) (lf 3277113))) (node (node (lf 31338833174537) (lf 9150548910053085855760) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315497029) (lf 122604673794056) (lf 7315497029) (lf 7315497029)) (node (lf 16846315731) (lf 7748434242956652068902) (lf 16846315731) (lf 16846315731)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3309941) (lf 548869) (lf 548869)) (node (lf 7046766601) (lf 810733698323644444) (lf 7046766601) (lf 7046766601)) (node (lf 14832738507) (lf 1004421473286946824) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867061) (lf 828753594928267302) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1400971) (lf 98966985670696) (lf 1400971) (lf 1400971)) (node (lf 3557187605) (lf 864791188308672552) (lf 3557187605) (lf 3557187605)) (node (lf 135804116066455) (lf 1099000916973879352) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812229816) (lf 972870985248866346) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12147990677) (lf 878307492936286266) (lf 12147990677) (lf 12147990677)) (node (lf 33539064487979) (lf 7600977391653600460852) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 9002758780282980319240) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 909834881834975292) (lf 8658034801) (lf 8658034801))) (node (node (lf 990879889489084564) (lf 1135039058432458864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953868503918561476612) (lf 927847081992372288) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136905372803303) (lf 765693304540315668) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473723) (lf 1098987168515063878) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 892971) (lf 8855247889082935050268) (lf 892971) (lf 892971)) (node (lf 1513271052682756112) (lf 122605479493652) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 9298276040563618513076) (lf 7748515307749944885286) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112159850840196) (lf 810743601377476654) (lf 112159850840196) (lf 112159850840196)) (node (lf 134152768102578) (lf 105558753935400) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398278219) (lf 107764958199876) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 97863783120946) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416376981) (lf 918841539252813888) (lf 12416376981) (lf 12416376981)) (node (lf 4362575931) (lf 1135006070466052148) (lf 4362575931) (lf 4362575931)) (node (lf 1876131) (lf 7231952413996934955016) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 111057922768956) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 918813493921382416) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 9150512914241415659596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 9002839851673342902292) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 9003002018643323879512) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 963877532305375248) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 8043699236229295472668) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369429) (lf 1099000915765919782) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 990883184735125542) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 1135014320159031342) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 1117005965339246632) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1004423677276291154) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 9003001997752602951730) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 972865490509791368) (lf 963882483530252364) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8389107765) (lf 9150503894947532996662) (lf 8389107765) (lf 8389107765)) (node (lf 7852630117) (lf 1098953083654209544) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 7748524331441874059332) (lf 3473693) (lf 3473693))) (node (node (lf 12953329821) (lf 9297969740255699828752) (lf 12953329821) (lf 12953329821)) (node (lf 127557845942408) (lf 8043744299713359953998) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040943791) (lf 882786898073387028) (lf 16040943791) (lf 16040943791)) (lf 3359063))) (node (node (node (lf 22541129293831) (lf 864780749122306076) (lf 22541129293831) (lf 22541129293831)) (node (lf 11289920815357093109778) (lf 918829986595848232) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327135043605) (lf 1004413779524010034) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554745) (lf 882798990016872490) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013756563) (lf 1135006073083625524) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 864786791604420654) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241755165) (lf 7748299118475156291592) (lf 6241755165) (lf 6241755165)) (node (lf 2056439) (lf 8560181064089500958776) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 1135020366734786638) (lf 14698111115) (lf 14698111115)) (node (lf 12953526433) (lf 8855355991966666555450) (lf 12953526433) (lf 12953526433)) (node (lf 16577798375) (lf 8560262102494514708488) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 8560262135479863541828) (lf 3457327) (lf 3457327))) (node (node (lf 100617059360903) (lf 8855355968876922372112) (lf 100617059360903) (lf 100617059360903)) (node (lf 8043708269824413548682) (lf 1135043453861691476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986913395) (lf 990873289130475540) (lf 7986913395) (lf 7986913395)) (lf 3228003)))) (node (node (node (node (lf 9518817189505810874372) (lf 3424633) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 3959808043) (lf 918820090991149084) (lf 3959808043) (lf 3959808043)) (node (lf 5302214727) (lf 1099000913752653832) (lf 5302214727) (lf 5302214727)) (node (lf 112434676557187077582258228) (lf 8117396146029278461990) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11476885643) (lf 105564055535656) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 963870381587218472) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061472918) (lf 122609640030268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 1044928579286925354) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 927848738104918074) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 9150503893848021368884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761889) (lf 7231889363602151653384) (lf 761889) (lf 761889)) (node (lf 8657969217) (lf 1044942872669356092) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 6641530507245635469328) (lf 221199) (lf 221199)) (node (lf 15369609413) (lf 9298086860234290741312) (lf 15369609413) (lf 15369609413)) (node (lf 16175145189) (lf 7231925398996240449556) (lf 16175145189) (lf 16175145189)) (node (lf 3375425) (lf 9002983996548232970314) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73733) (lf 3539327) (lf 73733) (lf 73733)) (node (lf 11142112669538808283150) (lf 7084387479601361141788) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026200147) (lf 1004400584578973734) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982748852) (lf 9002893904764476096550) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1171471) (lf 837765199141748782) (lf 1171471) (lf 1171471)) (node (lf 134152768102548) (lf 1116998268757737512) (lf 134152768102548) (lf 134152768102548)) (node (lf 12765696388745191309338) (lf 1004418178912763974) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 70926889558125) (lf 9002902918560800620594) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14564139159) (lf 963877535526600768) (lf 14564139159) (lf 14564139159)) (node (lf 33539064504349) (lf 8855419039062914973748) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 8117396129536604045320) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 115455969345596) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 1080943082922639376) (lf 1564815) (lf 1564815)) (node (lf 15638143175) (lf 1117004865827668044) (lf 15638143175) (lf 15638143175)) (node (lf 7584194637) (lf 945837291111677972) (lf 7584194637) (lf 7584194637)) (node (lf 3342663) (lf 1044956067077619804) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 1116982327450206224) (lf 4765048839) (lf 4765048839)) (node (lf 16174817455) (lf 9150512887853136592924) (lf 16174817455) (lf 16174817455)) (node (lf 64327135158341) (lf 882810541734133802) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077785) (lf 1098969576329019430) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187977) (lf 878304193998700596) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925158) (lf 136347495596072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 1004423677678944344) (lf 6241869901) (lf 6241869901)) (node (lf 139105000128732) (lf 945857082320977976) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 972878685320413320) (lf 1117004870861127756) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 516155) (lf 9298086854736732602422) (lf 516155) (lf 516155)) (node (lf 958565) (lf 882780301003620360) (lf 958565) (lf 958565)) (node (lf 3408159) (lf 9002902928456405270596) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 7084387473004291375120) (lf 1368227) (lf 1368227)) (node (lf 58829979607051) (lf 9150566958536455831630) (lf 58829979607051) (lf 58829979607051)) (node (lf 8855513644349823500462) (lf 7748542319452104507412) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067))) (node (node (node (lf 1188972292462395396) (lf 927848736091652124) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 133602945179827) (lf 1116988373152940072) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587207) (lf 122607492759602) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283625) (lf 990885382684377130) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220629) (lf 878307492667850806) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750364200) (lf 7084387492795500675124) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718556701) (lf 666607518889443336) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 8560235107285029503032) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 119859854393428) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 9150512904345811009594) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 990866692060708872) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 9003002007648207601732) (lf 3326259) (lf 3326259))) (node (node (lf 1035927981531652258) (lf 9150512881256066826256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 122608834625599) (lf 1679437) (lf 1679437)) (node (lf 7718199347) (lf 1098959680724369428) (lf 7718199347) (lf 7718199347)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 981870486713860124) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 1004403881905946644) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028083) (lf 882796790993616934) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758505099) (lf 13086916648) (lf 13758505099) (lf 13758505099)) (node (lf 7852236853) (lf 927843783054671912) (lf 7852236853) (lf 7852236853)) (node (lf 66526426882133) (lf 127558314950716) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255135803) (lf 8117396152626348228658) (lf 8255135803) (lf 8255135803))) (node (node (lf 1499287) (lf 981886984287633466) (lf 1499287) (lf 1499287)) (node (lf 138001260109979) (lf 8043708256622689763380) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 9002776794681489833992) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 972886377069330492) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 702640712344371216) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 1135012667535818816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 8560090972305744085012) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 8117540285406610391122) (lf 3522881) (lf 3522881)))) (node (node (node (lf 565253) (lf 864780748316999696) (lf 565253) (lf 565253)) (node (lf 11745452199) (lf 9297996768450533867548) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 1004410480183771174) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 7969939287029645459494) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 95668451049518) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 963882476215304232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 1099000917913403462) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 945853785531105330) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416360585) (lf 1080971125838446656) (lf 12416360585) (lf 12416360585)) (node (lf 68723570860061) (lf 9298239976024551850036) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 882780298319200264) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 118754504278076) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 7084360451406527102992) (lf 2214830097) (lf 2214830097)) (node (lf 14564237449) (lf 9298140910026889052236) (lf 14564237449) (lf 14564237449)) (node (lf 7584211023) (lf 81371108704276) (lf 7584211023) (lf 7584211023)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 89620666974236) (lf 13355786375) (lf 13355786375)) (node (lf 16107700398) (lf 1080949679992766492) (lf 16107700398) (lf 16107700398)) (node (lf 64327672078421) (lf 1004418177033715754) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950943320) (lf 7748434245155675324458) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570207763) (lf 927840490224205876) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1117010363385823272) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 1099000919389798492) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 101162318004280) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 963883580894396494) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 9298239977124063477814) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 909801898767892488) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 909834884116725828) (lf 3227941) (lf 3227941))) (node (node (lf 827433) (lf 9297996761853464100880) (lf 827433) (lf 827433)) (node (lf 120410416455883) (lf 981902372551442516) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211049) (lf 8560235087493820203028) (lf 7584211049) (lf 7584211049)) (lf 3375457))) (node (node (node (lf 9731907719) (lf 981874339434151964) (lf 9731907719) (lf 9731907719)) (node (lf 6863008549520194945170) (lf 918833285130780712) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788950) (lf 1004411580903374904) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905641238713) (lf 8560172049193664806954) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182981059645553156114) (lf 107214598209590) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 136902151184567) (lf 7527136372163099492404) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 747672308961034248) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 972878681830260792) (lf 1958079) (lf 1958079))) (node (node (lf 10478164998020239958042) (lf 981902379597906006) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1614019) (lf 8855401027962940342330) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1098953083654602760) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 909835983628353606) (lf 3424567) (lf 3424567))) (node (node (lf 3825541159) (lf 1080943082922999824) (lf 3825541159) (lf 3825541159)) (node (lf 59928551710789) (lf 1004400582565707784) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 765703203366191142) (lf 16443662515) (lf 16443662515)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 6862999529118679597084) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 647185) (lf 1004413777510744084) (lf 647185) (lf 647185)) (node (lf 139104933028021) (lf 1044926379994873894) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13758603409) (lf 131952334995496) (lf 13758603409) (lf 13758603409)) (node (lf 134702591025331) (lf 1116994970222805032) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777879) (lf 1004411581708681284) (lf 1777879) (lf 1777879)) (node (lf 16980598971) (lf 882803388063383602) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078618) (lf 963869282075836468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 8117369107938839773192) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281792) (lf 1098987168514752572) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1826977) (lf 9297861653864642740240) (lf 1826977) (lf 1826977)) (node (lf 15503843527) (lf 9298276011418640646208) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 7231952420594004721684) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 1044950569519480914) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1220741) (lf 927831143100301328) (lf 1220741) (lf 1220741)) (node (lf 16040452263) (lf 8855301932278463594524) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 1004421475300212774) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 8560262118987189125158) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 1080959579020197934) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 1135019264605519912) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 111063493083210) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852565098911132447113276) (lf 972875383295377458) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14563942537) (lf 927853684363739212) (lf 14563942537) (lf 14563942537)) (node (lf 4362575901) (lf 7527136373262611120182) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 972852292208787464) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 1098999263142838332) (lf 3293461) (lf 3293461))) (node (node (lf 270353) (lf 7896017190651223769104) (lf 270353) (lf 270353)) (node (lf 118760544960648) (lf 981897974504915022) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175194343) (lf 7748515297854340235284) (lf 16175194343) (lf 16175194343)) (lf 3342673))) (node (node (node (lf 13355901063) (lf 878300893853155356) (lf 13355901063) (lf 13355901063)) (node (lf 16107700368) (lf 9298140883638609985564) (lf 16107700368) (lf 16107700368)) (node (lf 64327403610133) (lf 1004403883919212594) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445145505848) (lf 7748461266753439596586) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013707411) (lf 981891933230809140) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 1135039055815114792) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 666607515668217864) (lf 6241820749) (lf 6241820749)) (node (lf 2105591) (lf 8117450199120411656248) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 1080977171206242382) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 8043645209526441345082) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 8560235080896750436360) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 8560235113882099269700) (lf 3162407) (lf 3162407))) (node (node (lf 56628540153895) (lf 9150449830861283524624) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221707) (lf 1117012562409111636) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194345) (lf 8560262109091584475156) (lf 16175194345) (lf 16175194345)) (lf 3514795))) (node (node (node (lf 1138699) (lf 1116999920441557020) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 981883680853491752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748119) (lf 1004421476508172344) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956054201) (lf 909820590465564714) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537312403) (lf 1080971125167358006) (lf 10537312403) (lf 10537312403)) (node (lf 16711622837) (lf 8043645206227906461748) (lf 16711622837) (lf 16711622837)) (node (lf 138553297944732) (lf 7969741112153366380552) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 1044936275868319800) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832345243) (lf 1080983770423492698) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 918839882737614912) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 7748380189865518874644) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326265) (lf 9002983994349209714758) (lf 3326265) (lf 3326265))) (node (node (lf 57728185999399) (lf 9150566924451595370512) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628109) (lf 1004410478170505224) (lf 7315628109) (lf 7315628109)) (node (lf 16846315699) (lf 7969795171841569341478) (lf 16846315699) (lf 16846315699)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p33314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1844403c38b0f46201a87cc0d5212d42f66bf90bca1ef08e4045821ea1eb0164878903884931bec12481b2a1e701842ba83a6a1e3030405e802a87170dbc1c550ef86b218fc08b82d0a1db1c4428849e38842278a713ce27088a117c22d8dbe9eb70ca48744e279c4e114c2278dc09c4f374c2338f5a9b031a7427b86ca88770df421d4d7d9afa38a42338d809afb117c22d8d7c9aff43b46bf84671c4d43b6229844f1af943ae19f90e989c642d2873c1b90652054c0ba50e588a63d727afc46708a63d7a871c70921c210ac3e787d11052207c3eb87c920ce062c23b474b8f321d2a85ac1c1216943860ab869721bf10ac25650dd80fa436e0e48144a1b31a7c18e50d78b7e16f429d50d586b2045c16650d382b200aa868c1bb09c6433e38490670cae43363ed880f9022203a865c1bb09c61442864caa7155210ac55550c78ad61652862c7690f35430e6e48f6b088e3d8a860cde91ede11447ce509786de00d407c87dd071510ee300843a946b425c5208327146942fe2838fc72142191424750bd9b0a38ec2288e2ea17730a46668451195542e66dc8f3108a23c4a21dc0eb087542de38a901b213a14ea85ac7110a2240b41b150b382aa10ac25550b192720ca448f50af86f6169c29d50ad807e3f927fbc0411fed0c7e1ab831e8807065c0d081448727100c1c950ab833e06b40a250a9a132429e0e181a1030d429684e90a0a1471b8436650a180aa07ca84fc5050a0e10da84ec5730ade1bea84dc44708a2353284cc1c30289425e199833f16c5424e1be80e108754246848846308a23caa848d0912125425634f831ea1273c3479583b7088e3cca848c459089a05bc78483b71e51406e38a901aa11f1c5c1b5508d86fa10ea845c7f50e6b1f5439a508983920532843c11705a53d3e7a7840f1eb142160e7856b03dd420e1aa81cb06d50c861ab8320a1030d5c34f8320a0ff169c0498220a0fb1bfc30386baa0f7150c2c050798b96171c29d438786de0e1a83bc543071541d637386dd0d1541ce38086baa0e30464246506f832e06840a3506d8a920e323d1c7d50f4541ae0cb81a102991cfe3ea873e9f6b17842ef86fa8fbb1e943a0c78d0e811d163a28465089a358a3a2cd5d08a635c2154c711065206e40ab834f0fae1f643ee8829103e1f7c3c087450f2a407c0ba8fb504c203bc16b82a89f8f15d47e3506981e205d2833c49b0a21419638b86cc8fff207440f87fea0c71c141b0506186de0ff42a48388a0bf17b422f80d501f209943b4873aa0bb02b438986faa0b70de42848507074d4166335867d0df51da640b8768a0af080c0fc8e08829f153c2a58f748297052c0cc814ea0ab03ac21f42b986a20ae2829c031071201ac828c7310f39409e1a69026a09f00c41c4504d86f2016c06283a683e3073c030823f03e1412e15e8fc6a09302241f3504782be056c1f350458a0e048401581590365278e212841d13c5410e3c7876590521d92820c7d9207f207c3a2503d839640ee08c814c815b1a6c34c853a815302a400980aca073073c0f8503781120fa27e3c1cf1f8d0f962d183e907ca0094350853aa06b154c33b8594a0671a7427b86cca063055425744158a12031420a502f81120faa816c79520571f7c3ee502986a20b7c813c1c106c940960e481470112408e01f80db0055408608b81cb05ea053280fc69702ae0c3a80ec3570d4e406e2de86faa03314141ab86a90df5405e30080eb04f540562a281d8a027158c027839aa0231d54398c8190e61403e026806e8d1b1a7c37d46898d1a1b7c344500d8e461e6a805c6b108ca184a804c039019e029a803c1c302914016051817d030206ca801c0cf1fc940063cf87fb90161fea77bcef704563b427ffc64902460b423d8c7b1102e1e6a7fec131024a06ca7fdc54d006a119c1c64ff98a6e148c7fbc40907253fd62ff86a904f93fce22980d701f53fc6324812309193fbe0dd81950a221d3441487d69fdb03ec7f5c7590e7b1ff439e4fe98cc619bc37d4fe78cbe1dd4414880c9fcb021c05146698cd219ec37d4fd786f63f5a7f1c56b058601740f94fd78b4e024c1f440dd810e08dc10f40db81ba036c0d9475f890e192a368cfd70ebd10562e684148d9f1b3c36e86d09fa7017c015400783a60a847e24003800e000c7e94fe18bda09927efc11705e605127eec50908291d867e581b28e5b1cb43b047ad8faa1eb27edc23704b13f6640b87b08f4f0ddc1c947238e461e9a7ebc8170fdd3f461bb8fd09fab1ea43d947f1823206ca3bfc72d0efd1dae2af83988e4b1c943f847278e4e1daa3d4c7250f513f4e2cc83d29fa3155c1c94fcf81be042a7e6c8170ebd048608e81210055046e08f811b00553f2e08a811300553f2634e815f09893f1e03081f296bf14141eb84148327064c0c7869306221af45a1c7811052206a1b1c34d06c518be14e80df04f518a631785230c510b6e16d82e705b20b9454942db96be2d0c16d8aae96bf0b741748a8696bb0ce45ae832d099a2d7a5aec32d16b927ce4fc849913e53f1606f85f704f53f0e0e1811702993f060ad815f07d53ef637186e106f20dec20c4e9d9d3a3ef414982831d513a761468e9c9f7f10ac4a34fbd9f7a3a7614b82851d393ef674982891db13eee02c805d03653ede0208fb69f7300fc0854fb7880a0e4a7dac1c106c1) (ReplayFast.packedGroup 6 0x1a3c19051a38386061a8d0c7cb0fb5467e1d08416a33b1c54366519b8d9a1b3c37486990bc646662a9862aa32f41fc20551958fa21f628c9c36302ee46463a48794a31f457c1c54fc582ba1a7c0d9831f030e025404d8fc50d9545b60a9916ca31b05640ad802aa2db0cdc8b64d819b02061c8c5c5f5212546260ae90809f8b046c7e251878aae18aa8c2c6df0dce1b328c1caf323031a7c366517f8c821bea8bec6a3063e17ee2fd86faa2f716ec11951798b0245de3928754a2eb054c1948176a2730d0c89c51738dde092a8b8c4cb09a61b3434e8b30a2df054c8b6c69306211fc628387f0a2d71c148b4c3630d7a20143c85167820a45228b2c20f0621458e3e58478a2a305540a98b3115e61a748a8516183b2457e3ae87a4a2bb06a40a244af8d2e0f2c257515b82360b4a8acc6a90991455e31b811108f1455608b82d0a2a71f3c3a1515187ae05a4263474fa07e1d3a8a7c74b104945360ab8697062142961ce90a52169452e1e483d716621a4425486bb088a2c928a4c0ff0055414e5878b1b0b82414c208839d2149414e1e483d720a62cc28a3c19b0352051a8a2c56b2287015481c51418352052289fc5c30bc544f62b59038a2770bd484251398e0a0d8a89bc15f098d44d60aa84dd22671a44257513187ae1052897c395077d064e34986bd0326206c3b28232a25b0f5c0b486a9098d44ae1ce8412a2530e7420b86ef091d449e0dc870f06c5449637d91238be218aa890c71106c5447e8208176a1fb01f40e481bb09e62cc4592815522362cd41298b030e220d8c85a90fd0f2a12543a48b2d02ea046488ec0ef028d446e0dd870d083a2c6c05d840702ee104c81f839d0fb22cb424a8510a233052c08b8302a22f02ec884511582a605da889c0890155437e0aa869121bd44162b590a0a1eb1a4425650e38f9611da868c1a90299433e40287d8a0c7170488490631fb9430e1c487a30e9942968528b2ca17f1fa43eb50b780a2014c0d947298e521d32852c4951649421e2e08416a0ef153487d506d8b82178a833c39d091d418e59883c920a71a44818504f8e0613a4288502981d6180413e502580220074085501b86f64092805c1cf216d09261ad8248a00b00fc80242a989a60aa2417c1cf220920b60e790be905718cc87148298936433a413c359210d207e0e790a4903b0dbc8294819839e43d240bc49b21a1204671390c290171c2483345478a8e402a065c1b70195200e01890768fbf1a6c80d439386f60e4a1a6c34d20c51f561b7906c8fa70dbc827476b86e21daa3ccc71120510f961bd83e481bb074406e4365869a0d92119c35304650e6e1b8839a85770d4415d423586a608d2117c353045d0f4e1b983d2856f0d4415b430d869e0c32118c35304610d861a6836086bf0d341af438986de0e221c2c36f07090e361b7838c88670dd4219439786e20e5a1ccc37107311e5e3cc87968f171e643c5477b8f321dea3b1c7990ec51f163ef87c48e931f7c3a4478d8fbe1f4a007c78d001d1d763c6875c8e6f1e3439b476f8f1a1dba394c7d50e51200640188008ecf200c3b347c390221f0a3b9c8110ee51f2e40887ca900b207c40e47d1903e1f423c1c81f0f051fa641487e88e5720a439547cf90521f3a3e3c8290f8d1e0641487808eeb20a43ba47fd8ffa20123bec7fd0ef91ef640587bc8f6b202c3da47bb90321eea3f1c8170fc51c8640b87208f83205c3e046db905e1b6a3f6c82d0db51fae41586da8fd3209c36d451d8fd214723f3c7e70a391f963f2851c8fc71f8c28e47518fda14723a6c7eb0a3906563a881948e571d340ca400f8e56003a394c729001d1c86390800ea223010c3d3430f869e0c3a188c34f06210f561b983d487a30dcc1e8443586ea10d287bc1d121ed43b60e090eca1b30d5c86c508f86aa423a887c6e9214542860e790a09fef0ddc7fb50718a0e41c2857c1d1215d42561ab9094a21b0bec841504b8aea412a885c711204d411e1bd9046a0930dec82450558c024152817c37b205d3fee1b78ffa9feb074c7fa501f869e407a81bc37b206d404e1b890129ff301047fc4fc989ee3f22125c35b0495106628484188437074410d421f83a2087a10ec1d104393ede1bd8fb68983141426043ed86f60fb21f3c37b07cd18be0e9862e9f8b074c7e244138a12104a208c5090821105e2848416859f0d6416742d386b20b4a16ac35905a910de1be843686470d5c191431d86ae0c7218dc357063507ce0e781f283df073c0f741f5839e07d2110c1d1044109de0e9827684f7074c13d443f86fa10fa21cc37d087107b60e781ec8923141c248448f8a0e123a246c50709190b361ac82cc85a30d64168427f83a609fa13cc1d304f109f60e9827c8447074411143a786f20e9a1f4c37b07d10fae1bd83ea887b0df421e44898a0e1222245c50709150dae1aa836aa21317045af44c98a0a1322262c5050989130e28284c2898f14142634fc186f63f02879c37921e543be17c90eea13f0df484f507f83a241fa7f8c5071fe1405e0e990169fff0d647ff4fe3839e3f8a883c0431fa144167e381f30ad60f0a0f8c57503e11d3e3a781949b0b35f46c28e4308ba38ba07dc0fb0fbb1f741c5510381ae425a880c5530b2a43fe2958626a17f046485f81468ef31de43e6c7df0f991dde4088776a1fb124c8748b24a1f7)) (q (ReplayFast.packedGroup 6 0x191c16a51b78c6e044415d516f8696083c8b751b589d205da8d9c4e915a146c62a8838aa35f046c015826d05a1408e04381d1204546b60dd815509a6447e88f8510a14b06ec85251a5a34a3bfc3298fb2a34b193c32a8f02a33f09b48aa519b824612428c1c6330cb5039607480e5036545f627284e7099e297a8bac4e509ce137c52d49ef8846106c4f7517186ae05740d95163818617048cf515182ba0c828a6c15f07ba131a8a5cbc3083e27e25e7cbcf083e27fa8a4c1110c6e458c3c94ae5843e1714572513ba276280c20f8bd2a277109420e89eea243173406284168f230c9c107914c8f07070410783270d2e055c89083110f061e42821d043046544960e09120a237057484a50fd8bee18aa869c15509b241a2852c1530d2e134c4e2c311138a05da840c0390145407e80f816304ed418e02581e4a03f405c80f8278a0a71a4435e501f8bfe13127fac6e71fea0b427e2c263203d2ce6091848e966b04642474b318a22433c35d4193841e064a596c37d06f6130a58dc15d030d0f7e1ef8167098d2c0e1eb8b02961f182c0788de896071b743708af3898e068c7ee49c58e921e22472c03f0145238e08c90668ec3055425647398346131a376c7250fc912a62f287e284631c943ce40cb91ca238c06584a90ec21bb411889c5038a094c39c8b031636142405d8341064e2ce4579871506ae3f12118c6ed019608c459c8b0f038e414a118c4a904612c3e06584a90ec2107c58d850908462c3c37688e511c62cb4579835702ba061c050809906822c0c1278fcb0366030c01580df063e0c6c353821e965b0cd4376c0cb09521d8447288e30dda071439c8b1b0176170420b83a1012a026c015815901fe061a39cc0cb08361ce2376c4a90ec227145968b390e2a449437686cc965b27140658b2d0336071c5988b02965b032c25489c5083e2c6c2118b0f11ca238c0508099166a2c0c5968b318ec206fc8908791100a1e543c6902b0e06107c58d85c108462c3c8848fdd166213448a590ec966b032c2548761138a108c58780990142107c58d85c111ca238c1aa8fcb164a2cb60d180c32292061a592c509082e06cc1d090d28ec32cd421289c50196108439cc09f161d12a606584cb0e722c3c3b089c52102094c58190a520c62ce427b8b31164a106c0e08711163602ec2e08fdd082e0f241ca839d165a10ac24a85110fb61f5c3e587cf08e61b5c25450a5a1021d844e2825316061ce458784cb08362c6c05d85c1214a105a840c739161e108459a47618e72108c58747398ec21ce2831c25320a51d8604f80ca8e731ce406584f916721d84829c3411605324e1ab917c950700ec85b802a8ec3032c4e28425166a107c58d85c111ca238c0e3871d15051ce606584f916721c0c27a8b310d222c9426587611606070485a8363092a1e543c88b2d0f1a201435d844509520f2439c8425083e2cd458d85c115db0e7420847618196239447181c70ec22cd4129871d138a107c58d85c11507178c2038185014202642088fcb075e0ecc0a34a299e7236c42338f0a8ec3109439cc09f13890736867851081971ce40e680cb160628a43b08b0f09ce108420d8b35163602ec2e0841707420e7c19f8251019e40e454188019a8207e470e47618ec22ce439c8a2901962c0c0dc833f22421e543a48801166a1c5436691710d3e45d4579480181962c0c51481cd067e1d8459c87110e7206e420e8b1b017645448c984d316620f5c7ee86e122e11d860658b030e2228a40dc8343227213a43c88761161e108459a8aed0b62464c0a891a48ec328a40658b0303721ce41a184e91926325438881cd11ca238c06880cd013a025c8c981510ec11ce60658b0314520cfc8298b0f01962c0c3888801166a1ce42658a290372464c576815102a64204579505381962c0c514833f0e72132c0e690fd1451200640080cb16061c3c39c84cb145206e42798b3102aa30c619f919295db021c0e6841b1636094406685c1043e2b962d38fdc9003108458747399452032c58181b9167244e43ca87490686132c0e690b509262c9403e8495165a072408c814701de05ea118c425166a1c548cd41cd839a27140658b03084a107c59a8b1b0e2a170489285e306b60d642c48ae515da0c0c0f78a8305be077461841cd9672271451480cb160606e489c87950f1a40ac212841f084613a487690531669032e0658a2904a62cd40e6835511ca238c0dd84210e1a10745878b1b013a025c28480bb0e722ce438b824d019e3f2c5418ae503660544831917104620ccc8c147478742104a118c5b902ee35043a18747040e07e43b288010462089c2ee506382a21084587841d163602ec04b809d11ca238c265840708262c941d0911b00560ccc0b08af28e73094c59a84e9069616b479e8253166a107458d80bb08422c3c20384151fba104c2e483a1019e40e45418d4503f23882065c1cb138a28a42128b350e3a093c57280b1235a2ce41a580a906d6107c2748b1b235e44ec0658d410e7200e43e780a3017e418a89dca83040e07e479d913b1c3946be4e2841f1636170405484071fba10442f181a9017e0ecc1d780a3007e051a8d6c355084a2cd438e912591ca238c20f8b1b0a1217042f185890b1e02b489286c8a3573f1c1e251a9822e05228d3c5210a6218aa8d2c705207e20148ba86bd15e6) (ReplayFast.packedGroup 6 0x4a4c2af83b1195e04e496893050066035c28980f90e7a1e841db838b25894c1622883b725894c0e2af9289195e114422692c5260347cc95a52fda5fa06b437882d10abe15842ad90ab07624bfe8508c38a5fb06b437882d10ac2157c97685130ab6081409c92f9005e07643ad873525f630e4037804503e54bee82d804500dd4be62838509180243cc5f952f78a2607643aa87250bb2161297ac6030abe158437186f10aee1a0c8ee92bca5e7322c977c5070a1243cc61a52ed8a0e142463b90f318654b067e6872ea38f07ec1038bf2a31f00dc8c74c27810e087a612c0e1027631ec1468c8e97a32f44141828d18c12f46639828518bd1f9e5df84e117a11d3602591c68b3704e41e04373984e4bbc9608c970a8a166c9688c2925da0dcc3f387fb0fca1c941fa85d90afa16cc3a686b11836336461252c18b364b02974c5050a1202241f6459b8b32166c60f929d18254b069748c970dea1b8c28285092582306c8f98c2525e2307c25385e30bb22f34207850b183a0ea461152f18a0a14242029048a5834b04977cc1f253a089c60952c18a8a4b441ba803707ee0e243cd87e30bde30543ce87250bb215fc1138c13040a07ec1038c1718224b045f8474d8fce1d343fd87a30b6618141c252ed8a0e14142f585ed18424a1c60a423184121f4c1189224a5d733042538cc88ea303642f78750a5d34a2461052e78c122f92972c5eb0c214b6e28385090ac2157c96d52e3881e4aaa970c13718ed4a5e0b6929683c71584025820103c54b7e2a18388a5bb141c284804d00964b6e65a90f318894b6636492d7820e13fa96ac1c10e220d9481690eca5a70ea40a352d18a0e14242b0855f182243cc60e52cf97be134c52c52cda59a19443278c7ea59b334c32a8c86a59704e460252c9a1e60f02963c00b08654b1628385090ac2157c961cc3721e6327a960c055057a08dc0f652bf81c2328a95ec5070a1230fc8798cb0a577081c8074bd789322f5a95cc5070a12311c8798cb6a56f037c13e52b58a0e14242b0855f188243cc65952b3894618a2958c5f701be0a8413e52af800e31ba3f5c80f0fd54ab62039048a557013c2b1839894971414284840f094e292a954c5070a0a10e484f801d0a56416a0cac7cb03294a9e02b905aa54b0a2c84b4cd98dd61b8c28284090d9213ea1fcc59907f2129c1e84c9799b208ac64b52a3845a032412a52a18a6210fa94fc50514b6134c5f0529d8a0a142494dc0930b4e0fb294cc5f704f94a5e35684fea52b006c05152938a0e141494351c383f2470a948c5f70c5945ee059917aa0871bac37191070d91409e3889027016616ec821528f8dea1b8c2f14be9809620725e3c5070a0a14245f4841d178d4a36387835ea5171e9439b900e81c3141c28280e0a51317d484f40e181c210e2943c37d20a94a1614c81d88d831c0c360528380fa097a940ca5b24ff134452a527d8d5205a419051698e0a1a448b4527b89c2181440590cd0cb549e638c868a8d1b1c543465277846215fa93ac0e5211949ce1828220a4e3013c0f1526f8ad64942936c28905323372935c531044149a638c868324cf1bbc2f152658d3a1302931c529207149862d383eaa4bf08dc81c525d828204bc0d9525b89f6057c281525989f6140c92bc15f09914956005806ea4a7157c0268398a4a30af40f9524f8d3e1b22926c56120c5492e2af8580a4930af413d52478232122a922c6e70dbe490e31186c8a33719248cd5241874e015c1e350fd854243f291fc03f0216464e01180aa993309943b48752989f47946274c5b8372464a625cc5b193247946254c99844e326291ec0d501e5316e112822b23ca316a91dc6790c5548e633c86288edf1e5c40a475184ce1dbc3a85237902a1e5c1b252358e160d92919c7a50e8203d2918c5210a621892396c72d0f4948be3d2874101f148b600a8023014d48ae00d80a6a45311441c551d186b60d5412e4c2b8dee1b9461591d0a44f157c912c5d90afd488e0368ca7a11615fa627cc4f044e329a910c55f0afd3f567ea83d2a43f17d484651f7a3ee076290ec6750299486e2988222a43341441c552178526076290ac7a50e6e01ba8fcc35706b20d6c10e91f90435484e06f827ea42312c421b520f88ce43e283dc03720f60762905c04d241548360198203238d482e10391c6a41314c4313507b8eaa1c9483d518fa31e07628ffc031009a47fa903c35706b648162d38093044547f60178289202945de8bb857e985747f461552038b3a0f4a900c75303b145e62a29179202947fe808806ea3fb0d641ad9084a3f7164c34151f98a52006c0fa51f78eb61e8c1c451f5a32205d28f9c5571fed47461ad835523a1310e0d5819d028930ae8f28c2b044e310a8f8c3b5028d47be2fa8624a3db00cc07c51eb81d6180413f51e98aaa479e02087a6a3cb0d5c1ad91daa3c717dc13c51e1830a3ee23bcc779236d477e5108a1f065628aa8eec64f0195476e043821aa3b300cc7f5c0f91fd6076283dc55f20f5475e23d9092a3ab17bc06c8432a3a7124c0a351d18bc6095a8e7c35906b6473602a81eca3970d3c34987e88bf717fc2fd46bd8d261af28e4c119028d471e03791c5a02207628e1c04b006201bc82883869fa706cc0728fd2a38305a435484c496631c0c59851bf816a02dc01551bd82a646ee349830ea373))) (q (q (ReplayFast.packedGroup 6 0x403a0cac6c909fd01262bb804906e6065407082ee832b082497c802f0a8a011c1ba8231257217ac2ae8c3908661f8c3a9819521f110ce2cb92e9086632b22aec5070a1243cc11892b90bd60dd42a28047188a15e43f187ef0ab915e62cb859925d230ea118c375009208c42bb85070a1215e4220855725e23fdc94786ed21e60ea4620850b25791bb62828cb50efa32b425385d917b915e6024823104124be41038545008e141c28488030f3a1c942ae90f3244a32d22aec20925f2081c2a28047244a3112220c5070a124b0a118c57706e6151410492f9008e141c282850901c20bbc22090f30aba327c2218449257a32cc1188cb48abb15dc1b980e105de14242838545088243cc2ae837504124be4103804706fe4bc43be8cb5195a4a3c2538599178e489421686ec8abb4ae4225844f1966336464f44418aee0dcc07082ef1872110495c8445089e2fb495e44418aee0dcc07082ef04124be40238505088230dc2218449257a310462282318276061497684fd07de08c2220cc390aae3fdc62083a908824af2024c5070a1215e495e80490aba0bbc2298451089a4ae43be90f317db0ea461b477d993e47cc659455d8a0e14149448439213e4ae400e852b08ca119c82d8cb31ff2327a024c04904124be401782070a8a1df47f5404981ae03542ae82ef0c0201223bec29525e51cfe15e83028af308240778435833e06b48e94209886a30e4104852901ba156a2aec5070a0a034c06b843f05dd10d6284850721e631141158c348867167406e8c5284130824024843325da4a9c8b092a7086a156e6298225191510d6104804908664bb41028545254e30e402a81cf0aee10d41b9803b01be021c0158377193e00dc0ec875b0f464b7c94e83f1195910d69538209009210cc97682050a8a4a4c177803303b21d6c3d184352452327a21ac20900924a4c177843325da00cc102854503b21d6c39f8435076e4af221ac0d7088e03e2104d2a7187201540d686f104c2082416881f284cf1da43f182670b2e49ca104d2a7187242841048033050e0ac42bb8143257a0ef482f92b923e6142c65942098aee4c32023c5770ab615842af804725f24a9c10483730aba012421a813725d915762ad85610abe011c97c92a725ea10ce9539310841315842af804725f208242ad8c39050e0a44024930f25d9011e2b0855f008e30e4219804904120a149774047808e124c03285070a1215dc87983c4886b0a0c1044433808e124c03281ad033e0534023849300ca06b40cf911d0abe15842bb837325b610cc95c8007057a30e411592ee886715842af8209032b0a5c97940478abe15842bb92bd17de43ec2af8561008e15e495c40498a0e142497e40478abe158495e8bef02764b443be92c500622fb42ae85130a324a24177845101ae0e2c3cd87a50f821d0439b8433086a03d40aa820700e601bc0db8049008e065423c4bef8abe158410481ad0a0e1bc4284857725da2fbc95c92f706e60a0c95a90f305a64bee0038c2ea5ef0194984477d8abe15841d4877d25eb4bb495ac2090abe45861468c8a97df0a4c104477d8aee43ec1d482090502157c2b08579257219e42ab862b0bee0a1c6324579853208262af85610aee082495a92bd02864be487d855f0ac21df495c855b256a4af42bc92c5075230e410485130a32141c282802d21f21d4c3ad87690e7e2fbc8b082ef25ea10e28b0c0d708a603e23bec579258a157c2b092b5257a144c94483b705de4be406b802d0efa03e439e875921f3081c0ec477d8abe15e49628561256a1df495e45798abe15848b0857908ce114497d92b88af345842af85610a26141c284857921e643e4617929322060bba2bcd161006a144c104855f0ac215e495c838b0f361da428c855b18722fbc87c8c650bee0a7c13d92f5803a07ca5f7c2b1057a319406a82648af3458401a857897db141c2848bef21e62fb22bcc5130a3215e28b0c55f0ac24ad495e82090aee43ee09d83728af343ec1c5857922c14ad62af8561256a4bdc95c92f526064b1297ac55f0ac24bdc95c864f09261bc42bb86e30d064ad410492f506e604dc567820725f14bd62af856125ee4ae424992f50412156c07781ad033e051c17983ad25fd4c4661c930f80aa4942981c64f0a26146498152f78abe158497b92fba5120bba97bd2f7256a4c3c2b0855f25f2124c289855b0aee00bc10381d90eb61cd497d83c4a61f08242af85610a32156c2bb83ad1872428402a92510562319406c82650eda1cfc8f6930d826e0dca97bd2c5256a0824289857725ed4c163cf93018ff616ca97bc49322060dcc09b83c6a56b157c2b092f725724a2495a82ef08864b1297bc55f0ac215dc222845f260a0bba95ac55f0ac24a241778441260108262af856104124af497b82ef261a11042218445256a4b148f992b8a61b15842af92ed0aee081410492bd0caa1bc4371868b159d4c2e0c284fca5ef15dc97b930581c20dca981c03721f54bf663290f3185d4bde0d6819f041203bc0a44209a60a4c24104477d87524c0a177c5070a1230f48798cae84134bdc2b0855f25da4c1497c820925fa144c37586e30aee0dcc06f8007054200fc01782b1021607640c287590efa0bbc32686cd0c514bde2b0855f25da4c1497c82092572194401792f725b54c2607790aaa60f08140ec5305a5fa) (ReplayFast.packedGroup 6 0x364414c8eae986342747dd81f2985f17ec13e4b9989a61442525c49914952e265c484d3147328fc20e8a3897132e2420e8b98984b098c14d4c098b8a14ea601c6e91fb92fbe0dd871118612fb62fb8624979b021c1104bc98e261a0a5e3c1c706d5166e223845f08ba166c6554bbf82aa2ca25a4c1bb02e92ca60dd817694971c248c1423187ea103c5d2416f84624a240b7804923e64bc437a86e30a0e14242bb85e30a16331c65e8cd50bb2103c2378bc882df08c48f992f1251205bc02485050a1215dc65d8ccf198a129c9478cd10bb2103c5e647e5a09232ea3f1c46f23a91eb614f827a8f53035414390968efb0bd40a4477989322b2a2cdd289194508c60b78049072a15dc1de416f846205bc2cd8ca88ea717dc313472780663fb40ec459b846205bc2cd45e5844e31422cdc22b191110ce20f806c82df0124219804d0aae05bc94485050a1215dc947859b005e3fdc9788cd519824bac2079253179a1ebc212873700d9166e219816f0a7e012491387ef0e46494c20792f10af308ac64644338aae0edc94480490a0a14242bb8c051fee4bc49478c0d1812300c2ec840f094e2f32216cac1083a2b320b7c20502de15dc1b9813b0af232120b7c20501de08c49448049033e069c103859b08662ffc5fe92f123e6300c604818702de292a1e6c7c7101908c60248543046210b4104803507161e943ae83cd040a0f3e14881d8879b0124118842d006a150c104838b0f4a1d741e7928918f6166c87c8281050e0f34634459b98f6050c602442d8a8615dc1b980e1027631ec01b8c25040a07648ff92ca846301242bb842d04620dcc09d8c85040a1c9c1468c9a8463179421685430aee082401a838b0f4a1d041188207040a166c64242318092150c01a820907161e943ae83cf03b20a44143928b190a31bc1188c0c8e4f150c2bb8373006e07643ad87350272403c60645e5850210b402485430dc6141c0cf85050aee17941b9813b054232141b58c6f006e081486485ef01b2076483d82e11931179614085430412440a216c577085a04ec1b980350a8608241c587a50e8217942cd46ed850e0a5463045e5809200d42a1820907161e9439b92ba879b1bac0d385f7057a09ec13c801d0799166e0a1813b06e6035c8f6829517f910b621682050af31bd437185090aee081c5fc80cf0272178c1b985d9041210be5e0841f13ed10b602485430aee10b42178373006a0e2c3d2875d03b2157614a829118e510c60438237043510be1bf83950aee166a216c0490aee08242248373006e10b42178c81051a3252217c281007e06147e78bd0885b150c1b880470862480439187e3008e141c282842d085e17bc1cd8b29009a0a8409c8bf68863150c2cb859925d207648ff813918050f3e0248371008e06b437885770aba30fc1e7837301c2151461e84310bca1bb409d8c3305a608140038c2f0bde1c9c61b803703b231143a985790fc51c9e2bb83cf0aba30fc1b980e1187a1794376813b1866081437a86e30a0a4bc48f98c3b0bc6310462284a70bb22b62376cc47089e112c61b8cd9188117962bb83cf0aba30fc1b9813b1866081437a86e30bc631142ec8acc886310c46238293027630ca218c1ad0de204ec61982d305064bea1e7c55d187e012410485e5079e30dc2a1803707161e9439b9097052230cc0a18bf3238e403a1e7c6ed187a1794104855d187e01241db8bf3005a4bc461d83cf0a7e31121e7c04d06e2011c28385050a12103c5de8bbf24a610c43d787a9001e0f3c3f246ed841203bc2ae8c3f009206b428386f10a0a14241be842920aa0b543768c37076e427c21c90ab0a62008c16b83ed1876103c5de8b490c6e04443bc84768ddb141c282837d20aa30bc2f282090a864a249528c468bcb141c28280d701aa30f49438c2e8abb157402483950aee124c1de455d8a16310428ed1f319b108c637581a700aa0af492881ed0a5608c413c4433876e050c63a43cd83da08c611b83208413082411883cd052a32249448451191d0f3611880330a8a082402483cd0866482c5ff4433a51200cc2a28451241630121e6c231251200cc2a280470a120f3422e8451198a050c63d820503b21d6c3aa87a30e4a0e242bf807d07de278a1e6c231251200cc2a282091946111c652814318ea08140ec87550e4a011c2bf85d9195108c60198545041201241b880470a0e14142848231186e32ac14c845319460df482a8439213e318c0698023003a14ac2f2853107da32841e68bff21420ac481c82650e4e147411b859d18a108c62a2820901de01241b880470a0e141428484672176311c1be90550872427c63880d30046007429585e50a620a1c1f68cc30462099415881f2879b15141b8804d21f21d4c39187210fc60f3492942318e4e14742cc8cda84130824291909f0aae33642ae420984120edc7fb8230841301247fb8433041211346028545040e00bc026806f0e6e1fdc9138cc8841330242a2820704121cdc3fb922719a915762ae8cd708a6331a2aec465089a3332219c3770a0e14142849055251210e484f80230a620fb42ae8465181e31c46618545040e00bc143840f086607622aeccd7181232f46368207081e47f4219d2530f5a1d6a118c231251210cc66b845f199d10ce232845919a508c61188459089a3312118ccc7088e333a104cc09005a)) (q (ReplayFast.packedGroup 6 0x1b249e7d2430c36435a9e6c329274d4b0e9618adca79717148178b60a7933abc12b53c7840e07e46fa53c5809601a29e1c04b27810916122935ea783152c034c02f00d14efe73c82251e214ef67e5814ca777110c22d8d62a52b1f4c0189294a773089479b53b7a76e3da47ba84451ec14ede9db844308b63e8a9dbcfad089e3e62974c1d325d14ed6026804b1c654dfe300937ea76700cc67053b18a960762039c02f00e54ebe6a28f411e2200c466b915f2191342e1138d0aa75b089c72e53938dd21b84364924327254eae24f903aa753134c5d553a782a6316a9c7c70b271e0d929d2c0e508714e8e19f832714654e8600b802501554e7e6ea844f1b854e7631a82b6a67b436499e9094a73718cc2395399a7320fec1f98f06a7333c8c1f88f0ca72f0de41bb83bea72b1a440aa84dd09594e4e30d9078a6db4db45e953198ee630923c5c15126311dee1a7863505ba098c36d877b0f160c3e15c818d061d4e46302849b09c22cc29c7c76f0cb94e364f08349136d079602781e4a717186c1565389865e0cc452153878e821fda9c2c76f23054e0e2688a3c9d2736741438e92a703201435b52e9a5d200aa471c49f11c54dfe075843ca6fb041c84c537b89fe102a9bcc107055d4d561359355063d4dde13982a4a6eb4dd419e8343131d4dd64cf833b138d4dce1d08062a6e30c4c15341cd89d20732974c6f70dea038c9744de59bca0a1c761536f8ada0e9a9b2c5f704f52d8605d8412947f4d945808b61065e28fa9b6c421083a2e9a9b5c0b700c54cb61a48b9e973b290c2698b9c8dab4cb436a4325864a0cec19e8a3697032e0420e842116f94da62a491fe82e346440b8536786760cf45325365a6ca289c1948af0a6cb0cec1928a32a6c3167c1f44cc7810a020c0d949a9998e4d844d453638082028a9b0c41b134d4d7e2d0821ea6bb0f041e3849f074d4d6e04781b2a6b3127c59a53459f964d1401550e38fb610a4871535782fa02aa9aac1a105a14d4e008801b01554d4620d892aa17f42fc5cc4fef89a605547f7534f86fa47044c1504189d2410486f534d837e49d29a5c5a1043947f613991fca693074c16a50d38676434a920d24107794d1e06f91e0a68b04040a2426f85e609ba9a1d27d09f94b9e17392e6a68314ac29885cea67743f4168500b8dee1ba437a86ef21ae402c0e881d326754cfe16882cf023e40e299ec165043d4cee99d82d4a29f13bc8a7506982a60cbc834533b83420c8a3b6c06d0e6a1db299cc1cf03a60b3a99bc5a1184d4cd637486e10d914cce2b2859498131724604533184e60c7a6eccdd90886371a997c019004e02aa996c37d06f21222995c17f01554ca61709200a64f045c17c908884df09bc8aa53258d2e055c25646d58242123a330c5f50c55197633086d50cb94c8e30286baa643031c0d9531f8376264a98ec4f3098d4c6e304860715a14c6621484c8a62f022c10f5315a11a13228a7c6bb229e05d2989c60b019507360e686bca62313e4366530f80460074063530984d63ffa983c12305a9331e2118cc68d8307343605303822211da820d0410a214bfe3848adca5fb1c0c2708510a5f713a41a1902ca5ef09ac84a52f583420b52979c1bb25df0ccc88a52ed898e13040b1908c97a72f4c20d8bb8a38b18cc23c4069a38a01a2845c04d21164882975c31303654ba607381b2a5cf0cec81652db82d2058421e52d182460b4a938c03703b146de2b192709fcf3f9c8db52cb820e2392936d2c103c50d360dc83430699348e20d8aba82f749b467882871a4505e60bc818902f5490e37486e124854b1658c841f13854b0e55682e115214aee4d7841d13514ad602e81f2976713cc3634b8b977212645d94b819702106c5c552a782d20c8a952c06120714a568288072a49b0174926528f8b5a16bc55f528b8ac2078c368c6d10afd27b64f6841b13cd49ee3b7865ea4ef181c97352758c6a3202939c6ff0c0e196a92fc0112529493616181f2a47f1e4c3bb91b68577203440a87750f2e0aec0c58360a45318d432d522781be09ea816d0ed205a3f3a845d08b00d948963288faca17f1a5c85f520d8046028a905c0e5087d480631a865ea3ff00c403690510fa547f60ae831ea3ab101c81b47eb8fd6197a8e9c087014d473e0c2923ea37b0afc071827aa36b00e40535161957616c456f514d95620cd454a51399f9a078a893d27707114476558834b14193f8606a8fe0a21b006c10f47518a46147c15e9251003a09fa1bac3750ea1440e9449274a1f714fc9124c818dfe320287cc2912419437e0dd91b4961f13bc587482b893220aa40fd1cf103d2e660dd8b98977f134c5df50c98a8a43e285dc0cf21010f3e01983ce8d1b0d5c346504389f2410a859c53f244d12be0ab84aea13f136486f507b89b242ca66cc55119b1417e19f9126a0b708049265055866e46f27f6c4f522993fae0dc913890070dbc4014fcf8e220d7a7e4c0bb210d3abe38b910c9b2314147e44cd9806e0e2266bc5430fa5333e02084052225331e20f8ab2997b036c0854cb387b602fc2094cad8a8600dc9834b398c922ce264dc5650ace1bea64cc5f7053e18aa646c56b24bd320624d927a857318d415c4c6d82be1312634c59f07d9314e27a843c80b7016c0d94c41852a0a146ca4c3f838a02dc0d94c3d987a0a241438dcc987b) (q (ReplayFast.packedGroup 6 0x3d8235cca4509d22ec22e9c7f721f50c3e1f887b119b10c3664a822b19a90ae638186c0856f3dfc2278f78821f043c6cd844f1b25043e23384511d7103d616e82630d261bfc303830f10361ae407a8785044e0c3207ac6070d261bfc13182dd061e206c35c86bb0c6a203432c853f0ee2309493980330eee0adc15c81fb0ac2043c3bd85d308b213a407a93870afd0c3e3ba8781061d4c6698c87848fa313a40dd8b308ec313643b047c98fa21f2288fc1bb223d41c624f907082cf059ca3e54938c7a4d62a48c119291f070c0a3548d85ee2f1aa44c16922b210eca44548b82d25226354831ea90f0c048414825904a1e5c1b150678c7a127483354818ede1962576d48107ae2bb2a42c5270a721892a41c5530c49520637788e2a86f1b8436f9436a8ff0e7447186ef082151f60b1802aa8f70bfc0a5547387ba51ca601c1a10352300c2645191891612240d486ef082d0d868c88360a86350c429d5479873e172420b547788222d842e082588923104420986ef03521242a3ac1a3099151ce279840a8e73104420986e90e7145660b49158a8e31a84352853aa8df17047ee546d8176105aa35c5670c8214ea3dec2371fa51eae3de87aa8f671eec3d954698e32178aa33c0892011485e1029216a8cb05b400254638112029aa30c18511c9517e1168258a8bb0154646545b810e00aaa2cc08301123f72a2bc06d0e6e1efaa2ac205079d485601892150711514e2f78264a8a312d421e84390c822cd203ac0752111513e2cc83d4a40b4d2c9028fdca4c30d6431f86fa8b1b024c93045878b1a161c29d544d802e00940534fbb9f7607d2a25c2990512363aa24c645091d511e2fd8278a88b51144ba898b0c1223a2a22d31312e6181c46d53138c0a4c4aa21c5fd0bf21bea9c2c56b03e52d0e5a183108be71ef43cf45f18be617c437d4365837a1c2c9c28364a88306dc1a58176a87f1a4426b86b6a87b164c2f14c7f863e03b435486a3086d2c5628385050a122c5458b842b162531f663f8c7d036550ee31d86390a750bf638d82fd178d50e617c8826a86f0e7483381a9082d50d62c99278a84b03142e69425082948de38482e7246e292aa19c39d224150c601283ea964b02ec7e483790b823f742848715038a0e741cf85e30b26027c04a809b189650c4a1985310a6a192c08d8b24a8673f0481781b31b2217e408b864aa8631c543ef86fb0d3a40ba5e4c617179150be31e848ea85b15c437d5429a63650a2a15c10501fe0d6c87881b302b6459aa14c0cb159e182c5705427839e092aa12d07f049545ce8b982d4a84706f41b15421822e0512a0fc37b06ee102aa0ec5f5086d506e6f68f72a83317dc13f538f85d64e3a93dd27b06c9505e17d8bc6a82b1ba436e85e2a82716242c780ac81fb16342c380ac81ef05bc64b400581fa001407b53e985f618aa968c32b14152a565068ab1066e2a5251ec4e3099a28f2952c4e327d120ae266882aa19300bc864426f8c8609ba8fec6a323f93fb632492d09fa715d49524ef58d4a3fb25a3c3791fa52cfe2e685c104ad2a265448b47167e2e0a5a3c2df05d62d1a59fc2e3167d383677a81fb1c19504610281f71c7d503e38485108ff316cc3dd87f89db70fd476d4e1583f63852889c407222550364bc897f085625c2785cf0b280e47da61fc12b0365173e03e8c3e8acb15942e7540b873a2ce2a04c8111c4e11742218ddaa80f3cd40fd8e1a972328ec2698b90a80b01549f651f78aa200dc8fb540396fe0cfc5224ded9f4211446f653f99e8607ec7114e459c2e07ec7874d239a4610849fc4a8d85c22a32680cd01040e07e4722456f8ade07baa00ce1b03f234fa9ffc26b21b14f569ea8aaca7fb089c7304e439afa390a9fdc545009a01a2544cabd15460b845444d679ace080c0fb8d049acf34cc0fc8e1299ff359c0fd8cfe9a47348c56253f9883a2aca9fbd3f71c9607e46b953f7840e07ec682438d88c20e32901c08124054fd622384591f394fae22f8457088a3752680cd0103f635b29f4c4cd142d4f9e10181f91c294f260fc90bc9c233f2c86d4c3f987e1ba437093c91c224cd29e4c6e90dde1bdc37a8fb50b8216fc1e08379266a4fa49e74da19b3e369c2278da0a727035c2289096a487113c83b50458d9238468f986cc9a6315147d94c3f8dd21b8461f904508121b32681ce111a6208140fb8d029a634f9c6984e1184063842822d243266a187c99993c9078215b41bc85cd27d24e4a708c20703f2384261fd24323ce4cd488793f502fe025404d92430c3e4ccc30d86f70dea0f041bc8c3f003e3abc9f54c3f981241149b78fcb187d41161bc8095013607141d180cd20894fd6921933527424cbc30d8c0926a6187c99983c10ada4d729f9c3f107fa355a9f8c5450a9615447b853ef87e238d29f6c56f20714fae1e0856d26ba173412b53e9803e4d729f3c1fb19e94f969f2846708a23bca9f2cee508a63b72394c04f01021ca29f1ce13044e37c2687c2271a1d33c69f18ce119ce113c67853e3a7c6119c2288d62a7c735442298d4aa7c31cdc03553c583f24f129efc5ed0c254da61fe9368a32700548c953dd9a2607ec67953db8bd6184a9ecd3d91a8607ec67b53d983f2081c70f47b18f620f4a9e1c1f927854f5e1518146a71f15ec9c753d5953a0ca450c53d3840e01a29e8c6e90dc2) (ReplayFast.packedGroup 6 0x1f62496c92d1bc63fbc24a89711bc63fbc24a849306ee0de41df807d20a924b6249837706f224b46f193511fdd508e1a193869b87370c22d84431de550260d08148a6a312549a84fef89263fbc4ac939700fa107c4235351893225ca938c37706f224b2923c42112e147d617a827aa32b25c482ac42510893fbe1bc837b1fde2d844234fef884a548c4bc4edda3ea508a6f1c4931bc53ae648a915912ed38fe34887050d75378e1bc837d248d35fe0d386fa9693232c8cd88dc927b0a0431549398aa249c249bc15d063524ce00c83ef2a3924be14b82951bc524b62c983bc92571c0c820492783f238fa459c6e70dba1a1a0f2c56303c921a61ae825e9073378c2288f9a8f8f1b9c364460b9206466c4bd42b3804e14cc10f9188816720e40148021004e006447793511d72027c43481bb0c1602cc3eb82b3127a008400c8029004e20e447793511d72241c499807d272e128c4968939099a202a059c7cf0f8e0acc49e8021003200a4013883911de4d4475c89071266453c459892b01660d4c03e93970926128c49689390e1210ac266939b013e21a47f7818d081e12aa483c4f32a2123be1bc837b16c123462499408907320e4212841f126e548c49542b391de234449b82b310d2548c495841f013e20e2477c92711a224dca91935083270cd40c948d191a20de41bd841d2a2523462128838856723bc15989390dfe54248a788b306a60dec1be81bb09d2234428887d720561fb48e5950091df453c459837906f616d42dd84111255234624c860baa0e24ba159c4e903761c0c8a7802106ee14b41bd837d125a46548ac890702a60cdc349860b11a2542c49784950a222cc43eb87d90f0240fc82a8b4904c203bc229846721de0bfc76e81f511de0acc6bf5195925a0df4499909f091a24ba84fc4e903761c0c24a909f232a1442a91c37906f653d2a89cb611255543ea8795131105453e8a7824d29fe24ac8a78251083a24daa4cd4991b35547601380a6aa2b0b140f9514fa29e547412794ff2a29548638b90828d7b16b435e551f832e0daaa8ec24f109a53fc20e8840aa371c243868984aa3325a420d89508d6b4fdc68086b527b1545e0e3908eaa2b107c2128960aa27134c4c1551186f60df4932550f89d2134443c550d89d21384439550b86fa1232a84c37906fa18d431988ef233624baa1ec7192879453e41c94ff083e24aa305c0f10c16453aa83c37906fa541608c849f0915540e1bb8379272e0f0425187b0a9ff1734a7f5501920e1a448ac8932a9ff0de41bd80c5083153f61bb837d1f2e3d942278fa6a9f73a2c79e82271cdd3a2e112822b1d152cb60af8b2ca9f313ac26a8982a9ef53bc43954f58b821042a77c8db03460ddc1bc837b0826255420d840b1289236ea7788db29e7070c0838186a9e323dc8cd896aa9df075444b54ed9b5a36cc2538dae820705640818186a9d70be48d454e9838645c2a73c32b272153966db82991e8912ee37d84bb293917ce2f98426a9c7188434454e185ea4352a6fc333223d5376271911ea9b70cac35e51c5821a471252ac4cf09ce137c52a54d981220fb2587cab5157e29dc5878a0ea9af139426f8ad0a9ab138455f5321998e4c82a69c5f50c5936566f182891b29534619f899ea5d7126c53d42c7858e4baaa67ca5717264bec5f254cd8e261a2aa65c6210ab1532620a8774a413148490454c7883e2b12a62c0eb1fe1530e148845d231d5306389862c887b17d421e54bf811602342d454bd8dde1b8434554bb8c2e187429d52258846270a7d4d2251f5152e60e1942b029128a651494b91b52116c6dc54b988ba117c78954b78936125456b54b58e2e493a6e1cedd088a3b9222bcdc908ae370a6f0d4b51bc2116c6f754b588ba119c7d654b3843e086ca2dc5a5063d015e0e8805706f200e4a2d4f5587fa3d52403c8070c253d561fa8f549ee7371422f8f72a9632fb415254af806a0e22a56c0bb016a0fa2a55c5430ac2449a4d1c9a505c2268a8c7c551231d52a62e0936ea94f02eca37448d823218f4250848ca94b15aca5147ff85c62ba22eec7ff0bb9528e08b92b48fbb1f7400253078c924c1aa50c1cb28411dd63ba90f2896f168c25b83eaa93f024c2d3821ea93b510c21e549b8bea12c421e549985120a5c14c8d8c9b37366c14382951d51366e6dc82851b3550a61409428a92f3cfc2338f0ca87318fca1c549582a60cdc0bb54878e36521a988c7172621481610d80bf24094e2629085310c59477e8f98186864b477c1929389145d2bd657a8327160952362049110a8fb3f441565453806a48ba8bfc50722fd512e2fd827ea84f08f481c4487890e0e9a44ac92b112a0bac4b25263846e498c06e53e5833a06ac0a353878e0a055426e8c5a95e70f5c27985c115e54cc63519330a6b71a7c83252738a3e14ac316510d83de07b4294910c81eb0cc407a4f998e3652327bfc21b01164d6a7bcc4b3086d3d266d284511dc536869f28da09d73249c492802a9d5b0364a294dd98dde50141694d93a90a0a9a5b4c341064e2da266ad44b1d5a0a1c6e44c958b5e16c45f54c258a5214842ca42b7856e3d22406cf17081e3c823fbc40f061d1ec629685250b291e1629785270b291dee0e894268eeb3fc47e3457f8ac215fa3b8c35706b20a7413b46c18d8237847b484511f311b066ec845d088e))))) (q (q (q (ReplayFast.packedGroup 6 0xcae1838157061205cc1f782a90052140c3b0832b02ee02ca195c6dd06550c1e0ab830909d605cc30285370a4a0aa4312837706f60c1c7c885bb9ede0fdc7d8430782ae0fbc15484fa83170bac44e415782ae06260ba8173061221cc302950d0dfe1a4c0c5833527221aec0c48b42831705d40b9830910e605dc8a7820f10b5055e0ab817529ee2cb40b983090a6e14941548625060a00a401385330c0a13840bb86db229e09fc1118ec71d1a0c1c79f415786f60df4154815709f6495c36e8173061225140bb80b30052062c195c117282e0bd47fa418b86f60df4154815709f6495c36e8173061225140bb80b311e203d4a0b88d482af132c27a815682ef1a4c0e094e682af541c18481730db6055c30285370a4a0aa4312837706fa182c47c833501ea237408390b882af05cc18486ff0d260d3c49684af12de25ac47b874b02ae25540c587950fda16ec45c914f065605da36dc17306121bfc349834f125a0de41be919b0db612bc4b7896b02ae1d2c4aa818b0fda16ec45c914f065642d20c5d02b0f9a1e3428891330316103c23c474b91de548c8ca46db861205cc302837906fa466c15886ff0d26182c4bb8157066a4e4435d81c11036453c3c091651159182e1848173066a20ac31986050dfe1a4c9c886bb037e070440d8849229e472c47788bd0b7625721b1c4cb165a53e2184c2a902e625d41b1830913050d8e154817511062cb41b184f52a310d8e154817511060dec1be92570dd20de4208430ba83e2542184c82b2a0e25ea0bbc2e11f9d05d629b8525055218941828173125a00a401080270a660ddc296837d02a605dc4ba84e30e1206ec28887d70fb21f8481f879706c6182c8a78223118e1b6c13f890303ea0c240ba80ef217a0774452430986ee0df418583091caa39642278e568db705dc154860b229e231c0598173037624b4384897509c614443eb87e10f2e0d8c347837b06fa1a5c4c184c90346065c3ec903f20d223a43b282f10db60c2c1b58fbd22f625a236dc177055205cc4ba84e3037624b438485110fb240fc88a460b82e60aa40bb81bb125a1c244ba84e30a221f843cb83291f9e0bac452436383761c24305834f0fd21b6c463914f06520d8a36dc5bb0b7225a4a91898882ef05b4a8681bb0db621bc4aa84af02e61bfc0bb88b9229e0cdc0b986ff274d05de19b869302a60d3c2dd81768db721bc257833702e61bfc3498153069e53fc4779523117221144b881b70b7205de36d874b02ed21be29b8525055218940b983370c0a0ddc1be90b90d2605cc37f83370c0a1aec411874901de05e2278c49112d113b643784f109da25d2437c95109de2512154c2a906fa3644483932e9083108c20d88408b6f22a446581dd11110f2e1bb837b06fa3d4c7ae83cb08562562257c17306f20df448f42a982e60aa42578709125a0ddc1bd85b71292548c4ae841f1092027c20588790996054ca6f45b78b6e108c42445b786f23f2420d895c895f0aa42db84af0166094c2db80270032029a369c25308462112257c84d125a43b43eb87cf10de12bca9186d290df21340b9892d06f20df44a2882b128e466c4a088f0909b133426789448da705cc4968955105625322dbc2a902e624b42db86d310e62e6426987d9207e4bca2dbc37706f616dc27c840a8b6f05cc41585b72a0e21d22dbc92d0b6e3d6c8a745b7899a06ec496817317321f6481f90691056548c43f85b71d5e22a22dbc1730e120d3c49685b711ea16ec85f8eaf169116de4968709069e18d485f85bb1d5e2362154c17306f20dec1be951b055216dc4b8897f105613344bc919b11fe2134437914f118216ec248896090df24b41708327205921361bc837d105625e48cd88ff0c6a1a5c266834f125a42fc3f4887d0fae202c0df809f109916de15485b7083a257447784251091214621593028b6f05cc496842510a223bc43785b70b72255445a882b099a453c4a6c8f512830b8496a491f8c6618d4a78486faa361094428841d11de0d3c0b9892d12aa20ac47a8635217e027c437485182e60de41bd837d108a20ac423841d09222102154c85105522534212883c855305cc1bc837b06fa106c154842112e225fc415849112f121fe7ad80b290a323bc154841b083a2532154c961084225020b9c85102e6253c1bc82a91f92106c4b2485190a205cc211894e8ec30dec1be84c924b61302369c4f9283d05ce0b982a9930a1094428841d11de25920b9c92d06f60df40b99159120e247c4c58703283e13d443f81bb066e054c8204173a83e260429b8525267a13e443f81730c560aa475780b285530cfc4b984cd125a42d20b9c87f02aa06ec38a8973099a548c4b2892d21620aa406580f102e61d0c81f87cf0fb2432c3698761206236ee2078dba855325cc266952312ca24b415490ed0166107c129885085531c5475780b30d920aa434f891ea16321fc0dd892d00520064077810b1d5e02cc87687d9207e05d492790b0a67b13fc04f952312ca107c4284dbb86ee0de46e6844f1b75372e1bc837b06fa373c2078dcaa3eb14dc0148533267a47d48474b998e122e62305c37906fa18cc3054b4986f20df4319863516914e0636f8826a6a30bac97d50558e3a2f1a47ac37906fa23d48cd895891774564491460b8c6a182a456c37906fa22b48cd88ba9fdf1b741b54de3a702) (ReplayFast.packedGroup 6 0x55c0b984cd2a0e53cc18588df0c1248da1c1c4cd09c621e21b6c173125a25bc5cc88728657072c17a908e851f0aa40ba890702ae244c48c842b2a0e24520c4c80f0f8606240b9892d06da195c23584690abe0a3a15bc0270032028a147c0350a86430a0bac18902e6009c00c8945056e2134a838947065605d441e81bf10161f6c14780a482eb0624a83832b128e0adc426815712160aa44968383051e1f6c8768174851f06240ab890b02ba0aa40b98633056e21343848945125a14dc292837d0f961f0c407885111e24bdc31588d50c123cc432d828f08d50e0e0c4807d019205cca8389470c660cac15b884d0e120df41bd815712164564496837706f221ac27e8b991ef63d746ae87db009a2074407854d0a86195a1c0ceaf23e90cae0c489451f7e0ada185c37b06fa3ae215bc18902ae0dec1be890b22b22522159c42b08ee063487a42a98312055c0b9892d06f60df41548945122625d48ac86ff12de1d2c4aa82b310e60d2c8d642b3883e027c42242a986560e0c228838106160acc15485370a4a18940ab8173125a0ddc1bc837b06fa13fc8ac88650796243c20782b71b9a04e4a8383c1122a15dc319881687070e0418582b3055214dc292862502ae0de41bd837d1efa103c27f9159121e548c5b0838287030acc0b9860506fa0dec0ab892322b213fc185c2b306560aa429b85250c4a05cc013837906f60df4185840f09220e04302844f08ce25a46ea8b6111c90e0615985370a4a1894248837d07023e72248c15706f60df4a87950d11750e0619582a90a6e1494312830b081e055c1bd837d089212444879159070112461bb837d218224b4a7e81392a46540a185c37906fa0c2c230844f1ef50c2e1bc837d1efa11247c142b383120acc18584d9165a0aa429b85250c4a0de41bd837d09c23e0c7ce840f0702548c5b08491281a1094a0f883c87030e04215895c89b30acc0ab81730c0a136449142b3865605cc15984fb09b61814a22844f08ce041c6e58969013e14b226dc32b055214dc29286250312136c275803501de0df44968f9b09da358c09681c306f20df47be840f19963334299817f1f4606cc830879b1fb243dc9018e8489db0de41be8f7d081e00841bb8fa320c21e6c3918fd924a64aac9018ded217a323474244eb8a6e1494312837d09b606146ed44db85660cac15485370a4a189422884eb06f2103c0c28dcc856706240ab837b06fa0aca195c18902ae0dec1be832b09b60acc19582a90a6e1494312817306ee0de41be84ed0c0a51144c184f11e8e103c4b488ef0a5b548c42a8425131113c6302837906f60df4229842b12f612440838dbb12d113b629b85250c4a0ddc1be8f6306f60de47a784eb89da10ac2759523070113ae1c0837906f60df4477849109d6211a276c37906f60df44ae88ef2a46124442484eb884a503226dc32b055214dc292862503120ddc1be8b2d09d613647b78f63094e507c4a444d982ba53cca22432b855214dc292862502e60ddc1bc837b06fa0cac26d84eb09da1814441934f09b23d747a5842b081e13c44bd44ed86ee0df47b78f63094e21e4277934e89d714dc292862502ae05cc1bb89231232181426b8f6e89b714dc292862502ae05cc1bb837906f60df48ac87391246243c3028f4e865714dc292862502ae0ddc1bc837b06fa0cac7a784ff22b2243c1e5c8ef2a460e0e41a842512390cae0ab817306f60df4302892322b213fa154c5370a4a18940ab817306ee0dec1be82a91ea23d64302844b288a114c491832b1b7a456496b42b389ea456448542a98a6e1494312837b05660aa41be8f8b08920cac22881851ba10d8e2a8881c85670aa41bd837d288a113c23381071b9d0aa629b85250c4a0aa41b1846105650d8e15485370a4a18941bd837d1f161124159c4ff06550aa629b85250c4a055c0b9892d06ee0de41bd837d22b2248c432860509de3e2c7c784511ba206ec09c9507078224542bb8633105106260c48363056614dc29286250552548c1f7815702e60ddc1bd837d0706456427d9519065618142dd43638552548c1f7815706f60df41b1838322b213f48c48841004e14cc128821e8707106c4874363aa220d8c15495230312106c4ae838307e2541c1e54383aa220aa4a91841b12ba0d8c0c4837b06fa3e242158381aa0e25621b1c4df03110cae1bb837b06fa3d4c7c4844f1f210c2631a82e10cb50c1e0ae85370052446ca79827a855324cc067837906ee0aa2159c3ef09da13ac1b1888285531ec41e04189a48e05cc0c4870b06fa0dec0ab891322b225bc49681f510e6057446d84cb112e0bac96a41f582aa136c19f8c5a83131b4c0594175a29e0aca0abc18902ea21cc0ab83ef02e60c2437f85370a4a0aa4312892d09ca07d4a2285b1060e02cca7b84fb0ec21b74a0b4307a9b6433c87641f586ee07d42d88f7483eb0fc42d8837b1f2906260ab83090a6e14941548625060a05cc0148021004e14cc1b683770a5a0de41bd837d0c0a13ac0c4827f02ee453c11181f5065605cc1848157031205dc8a78305005214dc13f83ef0a4a0aa43128503060e061415643078552062418481730c0a14dc2928625060d0cae7c88f9d1ede3e0c7638e8d1c9217bc06c83810706158c2ce8728860f008429681f500520ddc1be91e1217242f419885b683130c1c1958b2d0311)) (q (ReplayFast.packedGroup 6 0x20d60e981cf1082223441a94e1111520d619781d303a2083c7298263290e1f244434365908220d41b2484592020cd44754843839e07441128cf29083074c01281d1002e20fe49b80a2907b0cbc40b834b03ba218241dc1cf03a207e46f9483983aa233241ad4870f9120ce0af94f290570cbc0e88335041e343240bc1d303a20d2c19a888d126e215a3e6c5270a5e1f34692881185ee16523f6d4111c191f360e793d88f93074c17d8eaf1b251aee35d832d068a218a35dc8cd066621721b2c365119a0cd44734365868e0cb4490432f865e0d943e486bb083e20c23e4c69504a21ec6449841d113d1aee34a889286cb0cbc35d85c306ca50f40e782510d2a07442e1824b03461ec44298251049e20dc0e0884f05d6442c3ca902b1086126c97e47b1907e106c41d8025002e075441980a309f253ca1b2c1cf03a20cbc35d85c3049606a4127869506c91d2e2bb86da86cb107c1b246db8e2a178a1b2c92903a6073c36d9307059a0b544ab82d70c7e258c24c836505e6235c30489528db724a40df88f30f321e4c3ca880f205650f447989630c6a24a416f871112a6202c24d92750996196c4b386030d9d1aee35d832f0d2a1b6c49f841d12951b6e19786950842106c4af46bb8d761d2c1978695084a1b6a3a5c32f0d761a54425841f12bd1b6e20e883e8d770cbc12686db06da1d2c35d809f0ec324d43888987123621ec27493cc8d770cbc35d832f0d2a16b420e89668d7709343b0809f0d751de670981fb1dfd1d860e78e2103f2033c6a2474b8db613cc19780b9221e1dea36dc32f049a1a5404f86bb0e9e1d2c36d474f8e9e21dc26688708e9f134c271896c8e971d2c43d897d02aa2fba3a5c32f0d2a44943ca841d0e9221b45df895a8db724a420e89348d771aec365886706662412365c327067e218a35fc93b066a241235dc1d303a20c6c18e81a30dd21dea34ac0c50b9a1dea198c7c921c10cbe1978255039e0cc435d82271c42033c34a8d448d770cbc12a833103a2073c6f980cf1a1a1a560fc888486630cbc4588327068222bc35d88c4865f074c0e7832f29c222aa197c32f0e961b2c457833106021b6c4538eaf0ec2231442c869302a61d3c8b690df0e92208c11386950d7d1d3e36588af06620c0436d88a70ec221640a98eaf118a0cbc3c4874921bd0cc60e583310e9e22123b0c1d3020e0a923a7c8c303a20b8c39488bf0f0a15ec73082271dfd1ca638e836a86630bec394432f8d9622bc197832d114d0cbe17d86cb115e074c19788a7054e3abc462833710b20bf4a42432f8d9622bc197833110b2545c462474b8e52180c0e982fb054d1ca645386db83aa221235ec7010d791b2e0e981d10d960c6c0cb831d0dba0bec1b546cb83a6074449b85390a4e229c86c831b063a23140cb86dd06d61b2c36d862d03a6366a36dc8c50d96216445383490a72149c0e78137290e189c44286d39c4607e46a346cb914e181c18088c286db05a41b646bb83a6074486c469589de22da305c5c7049516ee18082fb0c5116de00c809522cd14de1788bc68a671b9c36f951f063d14b600c809b2319149638492008a2315449e244f1863e0c6c276c5a5184d13ae00c835b018a10540d980891f95136e11b825689b3199433886fa895f145c982449189361de2239c46308a23bb21e5c5c31bb10e0e2b0854503f616021bdc03506f50e0621289bc86fb00d406b837ba4660e2a1bcce271022234441c437780321a8c353858686db074c0e886a906450cf606280bb04a90c2e26484c30d3a140a183d43720d90ade15b833d0676296a15bcb2706862892154ca13154e4bec568428fa79233c20c5c30104bd062638c91fa82eb342c69941738c6e21420abc4e320d102ce2a8814e803302cc00c8157094649c400c41578032128c9cb8259229e0d7494140b3803201f4251939680530d0c85a40278e061442010c0b10e9e510200cc1730e12062401381750552027c483892d06ee0de403e83c10aee00a400c84af06da1f6c407865f05d6225a00cc2a9004e062401481c102ea0de41bb807d078215dca8381730e12027c4838157125a00841c190ed0fb61f64407903f26520064185887511f2434c08b88dd04d64ffc1798c8d059900661548175120e009c04f8383031200a40e0837906ee01f41e0857702e618cc00c8828805307248a78381016500660b98633055205d44838027013e0e0c1bc837700fa0f042bb8709125a182401487db0032203c46f865f1d5e062c0594029925a43b486580b31d5e217a00cc42b02e618cc1548175120e009c477809f07060de41bb807d078215dc496802900321f6c3eb87cb101e1f3c23984770cbe04340c682d721ba12ac0858eaf081e22520c4c02702ea0aa4477809f120e055c0b9892d1226219448c828f121e1c2486595070fb61f5c48a87cb0f9e18cc239840f20f5009e1548175120e055c0b9892d004e14cc1bb837906f60df415b84f929de0c1c48c8835051e088438484cd037e541c7c48f7b1eba3a0440589150b3a1f6c3eb86330f961f3c23b818d095a1a540c4860908ce233c0838dd4860f0aa40ba82b709f20f2c18680270a660aa48c4821f02ba1a7c1ab94ef125a14dc29281c3060e53cc0c381170c564014a7e86cb048604ec9c043cb855205d415b84f9004e14cc8c4821f229e07040ae94ef120e) (ReplayFast.packedGroup 6 0xcbc0e981cf03a21c5c29b820f1be6394c0ee82630d9514de42382b501760cbc29381cf0a5e0744445820f0d7a37ca15ac5dd0a6e0ad22eec1d303a2063c86c80170bba223438a94171071177640b8537802e027c0e981d1031e436429b891b121202ec2d788348a6f074c0e8818f21b214dc00b40bb802e074c0e8818f21b2177404f80bb064e1d9c29bcb250f0d02ee05d85dd002e027c0c786bb124a2c9420d8928817700642ee8017013e063c0e981d121b20cbc29c8527004a14d40e7852f04a61c5c3b390092066083c19694310ec2173ca4380bb0f0a348c3c193c70a6e210a3c3c90d0836242229bc18f0e2e005c0e981d121b20cbc48d889f065a0774470853711f91e0e210841d127d02ee05d8fdc8ecf246c21089088ec3238421088d28d7724d421089248bbb0cbc3e6818f002e0ad438a85dd0d760cb4365d417110d1aee00b818f056a1c542ee832f039e074435d81dd041e211235dc32d0d1f505c42388c88bbb205c0c782b50e2a005c0e981d121b2505c41c888c8b633abc12e436d8bba394a188c2851af10ad6a2f832e802f0ad401280170622089c05181d303a2063c86c88348623074c0e8818f21b20cbc1078863067e1aec7578904856b074c0e8818f21b20db418889050d960ad40e881d3031e436435f888c8623009400b80a303a607440c790d904a62234188832f039e07446f981dd0d1d0db61b68333056a0cbc11685b104ae1afc44791250f061e3c44d876522f6224c88b93a08d7f074442745b186da0ccc15a82530b621a3e0e881cf1be6149c297868f0d7b07ec73894870b291a3e423888a8bbb0a1c6c345b183a20ccc0e98e53039e37cc0c7832f03ba098c757888686db0ad40e981d1031e43641b683270d763abc433436d865e0db411681cf03a237cc12b885703ba2044430436d83a607440c790d9065e073c12988670d9644946f9878f0eca215c8bd81fb107621b473885dd1a190c4675786ba856b005c01280a2831f0cbc11682b504aa063c2d8836d10960ad419786bd0d7e083c188868e8d7f13a443146bd89d2219a188c84b031e16c442886bd06da1afc18846bd831e4e82347c18f06da1afc42582b503a239cc2d6876086230cbc892878f0eca1e048bd9117121a45bc436418f8d7a0ad4197822d03a21afc04f868f041e096c2d884cb109614e40c7883709a2142c20f89311cda24a40af85c10ecd063e197868f041e074435f86bd056a08b404f825b109616c434984cb0a7244943c787650f0245ec3c88311031e054411985b509c2142c736895312da1d9e88483d70822066c26191d7030d1af6197868f041e1afc0e88e730d7a51323a4c3fb1e211a3e1b6884b0b62138448845b186da212c15a832f045a1a3c3a487670b62242404f82548ecf0db43a4868f0d7e074c01281cf002e1d9c7538e211e7a0614a2690091b6e03246a282870a222334a3e8f108ecf0ad41b68749120a1a3c35f884b1e7a13d448b81c122d11d2634786bf065e07441078e73065e0ad411682550d7b1afc197820f109616c4067809f105620ec448468f86da1afc425832f004a005c3478863041e028c067882b1076215a347c36d0d7e212c15a832f03a22134482820f02a645bc73787890f0e1e043a487671036510435e8837126a2104347484d90960cbc7f5878f0eca1e048b7884d044e009400b80a306da1afc41a4841802e2102426c36d0d7e0cbc0e88e6f22f62434739836d1096009400b85ad1236028c420d113294d1a3e8bd892886db1afc42581d303a20db418d884102ba213434788fb270e2182347c1d303a20c6c0ae836d10961a3c428c4e910a11a3e0e981d106360574197884d10961c140a8831d0d1e1afc0e78c5b10a6215c0ee884890a707048b5485189a221da426c2b503a2210447686bf039e20fc15a832f03ba223a35fc84b056a074c0e8834106961afc49b886690970ad40e981d11276212c193833f124224dc440484b9096214c19781d1114621340ee890110822484107884f9076033c686484d839e074441f484b865e0ad49514817865e1f3611682548bbb0ecc7e444dd822e0b521b2c32f045a095a15ac5dd0f9a0d9419781cf03a20ad442585ad106a205c0ee84dc90970ad42ee832f039e0744451892103ba083c6f98845845637da15ac5dd0f9a0cbc0e781d1056a228c0ee8845107d21261138df2908b0cbc2ee836504a61f3415a88a303ba07440e780cf290e210c3c293f7107b08a49e342b583a6074418e868f126e0db4158832f0b72073c38085ad056a20f426ec2251bed0ad6197835303a6073c7108ea703ba0ad444d88570fd2137440d90528bbb0cbc3e685b903a6073c0e8884506da24dc42088fb10c2222c48084dd06961c042d68e2103f61772422c7cd06ca211c48088450b5a20d2408c527039e14bc0e88df303f607dc73888111cb520d619781cf03a2388473980cf041e35140fc888c8f9b0d94129832f113e261c41a81dd11fa210448d820f066a20ec0fb80cf0f9921060e981cf03a20c7418d86e725e920d60e981cf03a220d448d893710f60d2c41fcdf3044e388241ac32f039e074410783351be51f260cc836a8bbb1774829436583a600940e8801706ca20d4a4387c9108220fc41c484783a6073ca704841865e073c0e8820f1be607dc0ee81d5290e1f2472d82f51191))) (q (q (ReplayFast.packedGroup 6 0xdb429d83210cea085c3e4429b8926233c16b81ad033e1bc414d81db05a6235214dc8cf05ae06b40cf80f70aa6052446782d705021be437581ad0dc6069c37888cd26720b4416985f721fa4ac41b6853b0f92085c190415b919e234416b81ad0de203dc2a9815b0cea229499d88cc82b7141c28482d70de206b446b82d321e60b442fb88d101ee154c140828d11a64a243718507033e1bc41b5855d1922322c64790fd08de056c554829b1429235e16b81ad033e2356466814891a30b5c468855c91a71b8c37886290ee61a2a468c2d70de206b40ed82d3119a233e149828d1939233616b800717a1232e145920e91931da4756455d8aba305c1468c18918f15a41d348b98aa20a4445c48c58522308a461d287195d0a261448c9d050a31c2460d2a107d91f7601a87dc912f11bc809428985120a5c63048958a0a141c44a9287112e308245fc54f05124f7a45ec5070a0a319c9438cb89177141c2828c6f250e332245cc38522be24e245bd4531ff522d649c855122be0e12458c8a5029122be2838491159d22b6529849914b1224e0ed91c687e7224c1f948ab98ce103c63248a9899a138c51e832714610fce1f988ab11524a7a455c4cd0a0a138c2708a5e91530fcc28284e924fd229e4ee841f170d22960d6819f0776051244fc07900551f9e24c8be687e7224c1f9809f0a121f9c26684d1178a107c4fd47e78a0a142444e841f0fcd22764fa84e11401224e26586eb0dc61b321f9c4cb034e224ca79850507e6227c44e84cd03aa2ae244fcb0b099a2c2244ec1d51569226e44d84e1099a2eda44cc89914921344523489b976213445d5489989a613a45db48978532333244ac89518520a2460a489585320a1c638489387e61414448c89109c64ea2448ca47099a2912411c04b009a0122410c0112455206e2f585ed19464a4c63143f390360ffc1f98cc09037141428490488fd3126c86547c985f218fca1c868b0ad6450c81c814b1f864092159c8230f1a20843e582b28c6f18dc981453385e214cc9aa82d10dba1f222ebc70320e6208440d880f0fd2175c32b488f811e04f461f488988a2114c78891f31e89201e31086190a75122e2a88037089e201a244d27d04fd0476244811d0915221e2a986770ea522160b486a924fa0c7ca4f901722b1220e11986d922c9220634e8bb2903320c40a347738aa618b202dc05f00b513ae0b486a9238210ec18f429b86ba0a6c56a82d9894650d214dc425135a108455b841d158602740e485090e1a174444c8aa904ae0cfc275913102a22b4c2698c5a84470fac2d186cc82b7088c30f8a7d0e26056c55488990386041407f829b05ae0b645478359022e50e487781db25621a7c8c4815d06da21b440c82170366450c90e80f686db076c84e856b01ed0a6e8c58d9115a6088c30f8a7d02b62aa430180ef22161e4c3b983390536098488d90ef15362214547422382b62aa48c58d9115a62b5c0838acb092229f426682e725a9056ea8b82d71102221c56988890c06056c077836d1536088c4418885a6323f121b6c88526b5088e196888082b7221444081c7030e057454d832d038e22140c3815d02b61c5c366869b1102221c444828102b24a643748699087e223c1118a6b1536083c1b6488f838e061c0ae8a9b02b605640d18ad311322f34196824b1116098c54781e700560284817828729d9222e72982271d4d2226367888589f2221455b4887838e1c5c0af8d9109ee3602442c42108462b5412989ac91070bd454748819d5e29f243fc0c3005521f617991a890f7057c27b94f290f306fc9c84641812a026c418448989122ce4320827a90ef101481b85211f6d0006000800b01f114be297856b0ad2018c015487590d605aa439c86b063205aa438c69d0d910aee385818f05c218d415d4685810a4d5a2c2d1c123aa45622c1c6ef0dc21a12289c5850a26160a198c56d285905ce198817290df0d1c83e4019803252e2436c019297521ae00c947090cf0064a3541678032059a432c019231903f600c80fc90c70064a1d4861803250aa42fc01922b5217600c94128b0f00642c3485b80324ef242cc0191c21215600c92e890a700649e7485180324f42427c0192689213600c8c08909700648054847803246fa422c019235d210e00c916690830064811483b803241e241cc0191505206600c8818906f006486b483580324172056c0190159046e00c811a906300647e5412180320482015c019005514ee00c853a905752f4a1e48178b8250f2408c54910391f362698bee8f234f1c9ee45ef8f76109a134c0d90bde09a23c4cdf103f639823c3c1a51afd07360dd81cc8f0706ec49541578376055a3b8c545242d121e2b884868ecf17f47bc47618d3a4c72365c2f529411afe2a2945480eb045403a46bd8c722f2235dc0df0ee11a3e00c822d065e43c20e6c703039917769e5946c8a7317d48814537840e4fea1b2c45f27e90ad60619372831f1c2c99440bb8a9216ca00bc32f045a073c0e8818f002e02ec15a83650e2a083c6f985370d7e07740ea868f04a914de29c85dd0a6e20c22eec5391122106c4188365002e063c59288928a73108c448832f056a083c0e880bb0846063c1b28715002e14e429384f91cde1b3c366850b0dd239b436d83b50cea399c49e91f68a6f027c00b436586ca0ad405d8017031e) (ReplayFast.packedGroup 6 0xa2403f848b992e0ebc8078c9e86c717ac245419586c606541f78067040610d40ad91f7088332241158ca886c7067c0d6806705ae0512144c06705ae2252105d289195d06561f9830d0a0a4c2a033c06702de15e4660416f87e60c3428285092559019e1f9830d0a3a019c64b804702b6151403f83f1006e0e248fb879b040e224c8e387231fb24be42078399240601149318bf480ff011c0ad8bff040e43243aa872521f632a2033c16f07e60c3428e8289075e019c5ff8c9f032a01fc61b4195805e056c0fc92e30f5e1d749d88ca880ff32a4113807f18a1019e0b783af05120fc40338c010aa200dc20783890f361c8c7ec92e324062fcc5fa807f810e0652033c3f102de0a240ad91f703f2019c2cc822b044e0ebc645840f061e01fc6268c35032b1bac0d3836280cf05bc1d78cb5051205bc0ca820b02b60fc466c879b1fb21c8c8fb806703f2103c1cc92030a2e0c3c03f86eb034e311462e8363846e421410d82bd063d082e1f8815b0a2233643cd879d1fb21eec10588c5075e2332105c3af0416103c65a420ba406109c62e85d11fb631120cac3f3061a1474064819507de082c60683631951082e0ca83f3061a0fbc064816f0a3a0a240ad820b075e1a042208bff193e00bc2a5804d278a30dc2c093e10f7d160620784270ba2309406e85e4888305bc14483f3061a1474064819507de082c34083af0b32152422083af0456322c1f788b08883300401b840f07120c3c3cd879d01021c8c3dd8bf525c6109c5f985d1184a0372105c15b192e4fc42ec820b0b0233648fb879d11261eec97c840f084d082e0ad8bff10464f4a0cac0c907e60c3428e815b0dea1b8c28481950416325c3f285e327e217645ff8231278a1102105c19507ea03240b783f3061a1474249828902b614241d7820b17fe327c2a5840f278a2c1c61b92d516fa0bc41269084841705bc1448681075e15dc0ca83f50192124c0ad85070a1215244698c01006e103c1c491f717462e9c3cd86330e12197c391881525c61d8c10548d3918a23361158c8a918b0fd4458c04d10210656064819507e230341b1d2dd06c51f961f8815b0a0e142464b91f72592471a2c0c54307e2208c10391fe832b0fcc186851d195105be0b78195119632920cacc0702b60dfc1df8395257a07e48fb85050a120fbc1f887e482df0a240b78581181e22c40ad864d0cee325c0ca804722f200dc4658bfe916306b40cf93d7118916060d6819f028e180c0708c050bd6111445888cb17fe00dc2c048b187e60c340708c05088a180c37586e30a0a4b644584195992e224c07b416f851205bc46283f3061a1bac0d686e3033e14140a3810705460652462c15b0196126c458c15b0a0e202624c8b1e8c23148c2ca416f8c9a056c0b78677005e232c37c88d30a9e22c440d861110121d740ec81f9225e1102458c64d0cee234c017815b20ee17b42f58803045622ea401cc8f2526318237cc59b0df232ac614844301c2333237cc59b08b6111495f8c1a86db056c95c8cab0aa21d320b7c64d02b61b8c3788c970d06011c0b78893005e45e2144c1ad033e0a24077814485132fe4017815b07e60c3437c86eb036206b4371819f034e1bc460b880318fa22c44658c750aa223146438289075e154c63b90fd009a0b443a68c3306da233403580c903e6006ca3048cd805e1cdc3d2906119091d3601781f90e990a260ad8c9701ee0a2486448cb87e6147418648c587e60c340708c7b0bd6056c282848b0d5a061427f48b1982e038463d802f02b619344588675076a321c63a85eb248522c6017815b192e011c1039178915f15344654895835a067c0a64803835a067c249814c8ddb14ac315458182b62ffc83b8c0e87074a4c624429b805e46c482888ce85134044467415b82b60a2414d8383052a4c321c1c8b1053603dc64b81fb0a8a056c1448143112a141c64788af192200cc223843519120e2c3ce872509220e0a21ac3f323e60c3214dc8b10aa6056c1448677119a3264376813718290a26466828107e60c341448bfd17ee0a549a38bf085130a2421a88b101ee325c0ad88cd05020fcc186829b06e604ec9a38c6a853722c444a815b119a0a0414a8c8f192219e414d8557119e322439b84510f4a200a21ac289192e22c407b8201008e056c4668545086a03bc46288d50b021fbc7e6905b056208ac95748d58402141c24842899162154c0ad8677119a235407790fd051208ac63748d5886a22c42a9815b0cee2334140829b19320a54635813b182922c645888d3993a08ac66d48d180aa49ba458c2971161233e017804b03f201ba458c8cd18c20a6460c80df05020fcc8f0830c912b10a494480e1112915769498c7082b7056c2ae8c87052e31ca3e4c023044115760ad88cd18be06b437887c901ee076c16980070ab91f263e481ad033e22c23e4c55302b6233462f85f703a60a0437c86eb035a1b8c0d386f1000e4ac43e482d2919b0a14143826105130a24457cc1902b631cc45788c5983204ec64883f3061a0384647850501ee47cc0c28c8909fa110c1f7813723862ff2457c15b18e604ec648867703aa229628394b7115d0a6e31585f718c1056e0ad88cf0536325c0ff80f685370b5c46688a505362312466c8cf0aa60b5c14086f90dd606b437181a70de2233499c82d105a617dc95887c9a1fa)) (q (ReplayFast.packedGroup 6 0x1f422fdc3e907ce168c26245f18c7a1274345405b85b629c406582e114e90006000805a8663000419845eb8002223a26cc00109b1179600094468b37000499044bb800212ea2c0c001293915f600094e88033000400c42c780020b1a2bcc0010cd11576000925c8ab700047bf451d8002512a28cc001274914260008c2e8a0f000443045058002331a245c001288511be00085f0888300047dd4435800249821f9c00119790e660008ffc872f0004618438b8002326a1c3c0011f690e0e000868c86e700042fd436d800245c21b1c0011081039600080e486c3000441c430f8002324a186c001216d0926000824885df0004802428980021f7a132c001213908c6000881e8417000482c4209800220d20ffc0011fd106ce000901a8363000480e40db8002036a0d6c0010df5069e00081b2833f52dc567416f8dfe4c8a0adc1b906520d8487340f78002510c90540e185d6126c96a407f882a2b92033c40f009a515c2134049a2fa2262023c00120fe527c2d3809303a20104202902f199e474c7eb94ad238205a40e28b4722410006023800100fe019c0b780490766038460f8c1d07e2103c66c879b0e463f6497192031822304c02a926281c3019c09c83f3061a061406790ad01c233441138c5881c30fcc186818500ce033c85680e100920ecc0b7807f088607fc6648cb918ae103c2cc8081061d012600083f3061a14141b9818509fa0fbc000837301c201fc64b837f00ce056c0d881ad033e069c09b813923ee07ec10280f71b8631f2023c07f00ce056c0b78551006e01240708047192e082c8c791b101ee08143d087fd026e04e463d8c87259a4b92023c067076605bc02480e100fe00dc01c815b231e46c43cd8769008e32bc1048c39039e015488282b11d5a319406f802b010e156a104c067076607dc970404780fe00dc8d8879b0ed21c8c0ad918f02de01240708067008e32e41188c3b03ee225c104423181c205bc65c80670072056c0e78055220a0ac47568c6701be00ac0438c55044e3302023c07f006e46c43cd8fd90e460fcc186816f00920614033803907e2103c9719203008e400c616404780fe0fc401b91b10f363f64391840f0512480c3e0816f00920384033823118ae04e462c846f258e011a118d45d00cd012603f85510002019c1b98c1f07660fc460e8385081e1e6c3918fd925c6480c608945d182500060b7807f00020ff41f88cc08003056c03f80350002035c228922f070d011e237840f072d0006023806700020ecc03f803506fe056c02482650a9241843cd8fd902de08c49448caf1972103c2cc83d3001a0eec1b1859b212d08c60b7807f006a0994830879b008e01246618ccd04621572132c04705de336a118c0d5008e019c00083b3196e103c0ad87230ed23f649718289188e08c413242efa5123322144c51b0a320db2118c2b12209012603f83fd07e205bc66d92891971011e03f804700920fc40b782891179012602482891175012603f854d006a119c1c5879b1fb2019c00083b3008e0124144816f0a0e141445e92031156103c461404980fe22bc023807f0a9a00d4233838b0f421ff43cd8fd90e46019c00083b302b6012494e88bd0b320bbc30985190462103c1b6c3d300120e62177c0470d66200a144c8af00fd011e03f854d008d01261c18c56800305bc000404782b64e4a000c07f006a325c14492df0f3a1c942a1804700ce000466085d90afa012407b8cc30c9e1944104ccbb028631e2024cc9703f60bba000cc9705de00040fd8048800301fc01a8c9705124b7c3d287410f361c8c023815b25c60824207800107310a2603f83fd05110d8e6699289198908c603f854d0f421ff43d28741046232bc94988af18c90bbe0ad807f12721d6c3d1803520c247dc144c3f102de3302118c07f08ce00d40ad83f3061a14147f9929727b5082e03f815b03f6463a0ffc07f06fe1be4221820a832b27bc5d3841f13d101fe22083f3061a10240ff844100ce0ee4371807f0de2065434186f50bc6325c28482310bb2336c327936c846307fc220806707721b8c03f86f1032a1a0c37a85e3192e0eb42848bd30c9e32dc66d823125e2330a0ffc441032a019c1dc8c970dea1b8c2f183ad0a1232c466885d904624bc465d4195876e019a03fc06702b606b4283819f0a124a2421a8ca302de328414481ff0766327c03f849308de05242078b15177a065424d8bca80ff07fc21a807f194907fe21a8067051231d464b80f703fe0bbc65283b1193e32a40b78ca10dea1b8c28485e3081e176456242ef8dc61bc4249868b11490a2694484351946019c0ad8143026e329460d80d70b3600cc8f6873d0eb20a2421a80670286329409b8c1b0b36056c9448ca301ae47b439d87c10766154c33b8c9f0fc632646314289992e03dc0fd9014832b0fcc18685050c3e4b5a03fc3bb00cf019c5fe822b1819019e03382d707e60c34282807f09f613f40ca9043215506560ca8067040600bc0ad828912721d6c39a82ef201e0db2177c15b00ce080c8c7850500fe0fcc18684fb0d5a0d8c233815b12721d6c39a8551005e1d3480782ef01c24aa460e42898a0a01fc1f9830d09f61ab4144819500ce080c017815b1956206c2a781d90eb61d6439a87fd0c1a1944245407f80ce080c0ad83ef23ee232c01781951956153c0ec875b0e6a) (q (ReplayFast.packedGroup 6 0x17bc5ac81f9009601b439787231f9a2edc78245efa93e032470c804d1162000c71242698456152c8f2825123b64cdca4f80cf294e0c1461385a50a62165c2e885ef019a17840688387090e05840b4831302ba09a466c8d3684d30ebc04391e503a21e6c3cf87690ff616cc3568d3f1a32142c6a08501013a00ac1d18ac301ee0ac41348d3c890f034424345ef84560944a4f85d1019217bc69c8bc50f731e6c3dc8cd9084e103c6a44bc5a93e1c8c9718d3a8bdf33e467d8cfd006e17bc8304bb78ac60e6c0f2846d05622b0a533caa3157a0b9c5334bb381a20e1c243c4ad0002121a5d5c02f1bee39f473f81f900cd2e9e5b08d051aa62e646ab4ba3812e20c25ccc59d17311fe63fc8426973302042078fd525c51fde3fb82251cfa39fc1f88b85881e17ce2f98cd88fef39cc78e87f71e4d2df673182251dad2da66fb82251c412d860678d1496b3012c0fc9368969320c401580db02912a6e2d2821c94872a6c51b8a2f066a290a559d2d515ed000e20784270f721efc7ec8737000601aa480c40f1201299e5518ab3204e299a5a3c58f0b1207442f085df191a0b1400d895704352d0e2d281ac965b0c8413f497f86ae0c4c4bf4b25811e00aa457cf451e2236dc4578ea682470d640918649034e0c640d647ff80b6032c17587fe962f4f6458ac22b27ed2b4e9be8978864b2a6c1924ac38ace192a55cc1c9135a436a23ac4d108e928de1938341146d2aa65b48b59066a2e1254dc33f06960ccc5b24a8f8e2a1b22541c46f06e60ab2535c339068a0d1c5214a5b8bfe0a9a3fbc0810b3a1fda52ccca700e5291e4989154947b06a40cd87df07760522518cfe3028d22de23388b6944716a429d4a0187b216a24fac08f0441228e1d58ccf16c122361c5903490af223445181cd10ad27be01f814a93db027404b885893d311bc31546278aa611bc31349cf926637a24d6c109109d1a1601f8684903f207c0d6498b811216a24c4c29323ed261e37786e10d0d2616a628ffe92af0d5c0d681b112ad26063738980930713a49c149818b5224c24bfc1a712fb038c420497b8d524a9a2f8c71b0be125e628280aa92ef00041d34975891642324b9c3db1fb91246237862b0a3e192a0cfc491033d25c637d81ec92df4bb421b496d926206b24b5c05903e525a624f949092cf127c0a3449d893a0f024b2c52b211912761e3849d26dd258e179915492c309940f9495f835a099449881f292bb0b140d6411da02e047248dc91b1f61256e231844892b3112423390c092af1a8c29d4645a2fe191429d495589d2288a4a9c41f16f91b5e0df88790dae3202037d2c100dd227644e84cd09a227ea4a8ca5925f62f9a4a7c1cb07e52476294891c929b10744f5494ba34a3ea24a4c48b128f03948464945a2424a6a4a0c94108c6119477249419dbe119c77e493f88c2368a49ecbe709d2296249dc4e114c924d623384651ec924ce22e845f08b23dba498c6470c8614ea496c2271a2524ae435892982ce131a492c2210a6209fa491c9e31245168e2d181ac9247108c4f649219fa21a2248fcde11ed12476298864a8ccf199c33981ac9237119c2328f6c9233192c0d649178bca03b248ac3730c5d244e336867f035924461ad88310f51194e2e3883b23fa0882328c08b018d193e32786511e86194c79a46518ca2195479c490f825204d40d3464f9db23b543278ed0921b273c19a89e09217021ca594909810a028a482c0170e2a217436448f78ae65452479c8f711e50fa604483e9015614a48238904920f0214995490583b630ac0d3811b0881240e38986c8920315241fe88ff8be61f4a47ec1a30336061a47dc18302fe069a47cc4a30c9523d647a8341067e296a47bc34129a123d65cb834b147523b604388ed11c923ce4c9834b13c10e061c08b2291e3021c2d3907f0b0a0fb2477d11d067e0d0450e47ab8f56109a476c08705de060402e836291d7070c3f848e99db20a646ce45ef8f3a103c2f748e79f8e0f02470c8310af9237e2a1912691bb04f4095850491b704f409581a691b30db49a948d78096158491148d5825a04fc0d348d38a0a029a466c865034d232e06f802a895b034406681a688eb1a4401387db0fae1f2c3e78475031a12b2462c495101646849cd48c38aae534a45ec1a3035203b245dc86b106922ae4189006914b059c262489990d6130244ac54f00664a12449c6f30dca1a1a447c091011a0e620eec63503b9218614c8f3890830dcc13d4839965e107458b48358b460fb225fc4bf0f0d208e43584c6903f21ac07b437786ae0ddc0d6481b86021c6c34348159b2a0a641438ec090073a5c06a8da282cb05943f2c16100551d6601f8125026214143ac80a502fa0c323f1ca7b269a29c20eec1dd05c63f9a3efc19b22b91f461ac8117034d1f0693e937e8f5f0404084868e8f53072405c81a68f4705a483f441987c21a94a3a84188ec70bcc9be453384d614ca3acc0170a0a00fc42180a482df13bc0b743858aa20e1239ec68f04951cee11b949e8df7017402c81a68df303ac300924880ef014c03b805105dd1bd622e8f108de315443d446eba1aa3fb421d428b85163f82371c3f30d6705f40d3468d891e50bc891463d8c7a128434344498d1a11246ed84611b7d1126224844b1b911a369cf8de88cd303148434613811e069a306c693066e) (ReplayFast.packedGroup 6 0x48460540f78192000c02e83ab0426529c12283e9013a025c064800300ba0eac06885e10bbe033412883af0b1e16240e88c2723b614c44ab848702c205a4189802b008a0e8c07b8ac3056212a47168f6903f2067a254c55119b204848ff879b1c0a38e40ea88c8848b0324001805d0756084ca53824507d30fa41128b6902423c421f4ce79024237da122c0d10bc2177c128805d075e0ecc2c7858903a2476c4ab848703421a140a34213800601741d583b3294e09446a78cd90f361da41098097013a21d406885e10bbe03341d9858f0b12074461391db0a62255c243816102d20c4c0158d451a420e8c1428ac301ee0ac47568d60842701741d98003294e21d402e83b300060ebc6b4850b1ade17842ef858f0b1207448ed8957090e05fc0b484fc824315445f4406d815604840af84ac80bb034412880cd019e3f24001805d07de01b40e781db048a44f4615801100361bec1f489070d0a053c1da881883cb39fc1128f2683af4ee4743414fa732089474583fb1cf101b602e83ef0b1e479c02e83ef0bc2177c1298251019e3f24001858f0b1203240eb949f07ca079401793b5042607e4036872f0952313c7a68e79029e0e1a254cc4b000607949da802f0192084c0fc806d00ba0fbc7e480cf04a6075c81b853104a2527c2c7858907ca1444140919907f61cc43aa872f1f9a1c8c1c38bb71cfa3e047c38225239e22546db42138192000c067825104a601740eb949f16d1079612880c90006033c129805d1162075e091802f276a075c0fc806d0e5e1c8c7e6821325c607947ab82b10a220b6c14083031dd5084e7a683f11eed075e9f78e2c82474fcc6a7405d81a2094409183b503ae076c842913d1856017437d804101a20334067814721120bcc0be83f283af048c7e488770b12163c067812300822f1400185d101922e9c5d5821303f2075a109ce331c6a103c21387b32405075e06485d10006033c2c4858f024601045e28ba7175608949da802f076a01b4397872303ae3c745cc90131f1a11b40cf41d79c66019c71a412381a217842ef8251019a033c7e480030b1e162406481d7039e076c842913d18560ac400880450036048c1f488bb070e0b14164864912620f7407b84a9005e084c7718eab1ec2080c141876d1d5912a66a78d331a421ee46b0412381a2075c0ed8c2b04a244f437d801d0036011484281cf0bc2177c12980cd019e000c2c785890ba20324108812313020e1c4ab885d10d605ac04f8aa90fee3c42091c02f0562076c61585e10bbe17448ed8123168e0b1c0b480f704263d347ab8ee30406019a109c55119b247fc3cd81d504061da474d8ead1de108466a98d4f170a355a0ebc0cf077e124c2f085df04a23f24001858f0b12174406481d70112527c47f809f080e236401793b500d61cbc39b8fcd0f4a33646278e2d1e9a39e40fc8371044a46dc108872101a6053c1c384bb117620d434e91c110ad053e6278fcd0e46084c5db846f029d084e7e6872306e2013c2b191b7176e084c25448ff8192174400180cf03ae02247e4903707ce14d447f809b02be20c4480cc4b095923fe00188d90192174406781d71f9240dc298808907ce163c2c483e504a2527c1df80d10bc20334055803f18960e1c24f8ac31fbe1f448cc8bd116d221c40fc8b0e91b303242e88003019e075c12888b1a93e21d65b08269844a35120ebc269005e4ed40eb806d0e6e1e9466c8f4d1eae22c471641d783ae07e47168e331c6a103c47f42699a0a354c4588d56800709a4001843f84a23f4a001cfc904d2073c113822b00060fbc1228251227a004402c80d107d20fd4735424587de033412880d1191a476c02e88d8800709a40ed8c2b039e163c2c4800304a24514842913d0036007402e8245076a177c2f084ad087e333c4c0878712ae21d221fc17d20dd0916134800304a244f402c801d003601140089085056216248a2822b044e3f240ed8c2b039e163c2e880c901a209141f488bb070e0b1416489310c8619241ee843f12022fbc72e8e5504060a0c9e04bef844e33649b4879b03aa080c3b48e511d5a397a480c2271a1e342c6848d110f73336414190c51d5909160648d0d1cce39a44808e6a800709a400183b504a232348428b4700e9000e0018251293d000e1348087048a08ac0ed8c2b0ba2032406780cd04a2178406880dd191a42148ed82c7024614c4022801d0df60ac45a38169087e1ee44088f071022000c78247b9819234e46928d191a7a1ee414188c897cf109c3d983d084d309a4020858f17ce0fbc3d34be78456089c13483ab1f920ee4020858f0b1217440648bc510ee37cc73488b11cd52f162f085df04a207448f28087184e476c2988957024212b49b587e4824304845e24bd3897213f25d9cbb317a3022420384b907cd2ece044858f0b1222ec5d94bc9813a00aa5e2c11b158509a6115822704d2399c13480c9178a2d64424c22b10912f1613480cf1747089c1158d0c94cf02745d148b1a5c6103c3d5426984a2527c11582690bdf0ff41fa8f0684d308ac2a591e504a2476ca4f94a704a6309c2d28597041a174406482690bde0ebc1c3848702c205a4189815d11622d649e181f91d3e0a041438a671b52478420548b19c36385c3e9879f0ff616cc28586ad09fe38722f7c02f0456094461385a50a6247942e880c9070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a415c425392a22e52128ce0903f63b82122c20503ee3932109ca8b05c22a920a7cbb105522dfc5229351175d019e1ab81a680b70b6c3ff40038006094403387190bc64cdc067805b1fa6174406482450ba2000c129805b04a23f4c06780d106ea019c38c906d0bc616fc99b86e90b7a121c0a7804101ee03249fb821311de027c1d48fd10311084e1f38545094d053e37480c927e20b1c24e809f22a2411c0bf8213094e053c554421390922e8c10983e4893b4fc425d93f711de129a243c01710da1b22163c0010939019e001837501a2033c128805b1fa6094c2e880c9002e019c02081e5058e4fdc24388ef012a20c4256817d25a5121e9fb8d451e8238842a284a8858f000c067825100b63f4c2e880c9058e09164248ba3048a0f9611582271ce1079638a85e30dd24112033c0170006034406680cf04a2016c7e985d101924fc40f28095013620c41b691db090e21245d1821300cd079600193f1019e094402d8fd304a6174406481e507ca14449fb88ef1a8a3d042548e208a2307941f2800327e2033c128805b1fa6094c2e880c9058e12ee4248ba3097620f49ec44bb91de12a45ac8f0e8953158452c43e580064fc41ba80cf01ee094402d8fd304a6174406486ad0e2a0a2483685e3184e1ba42e786cd0606475415883e5090f4fdc1f38b690ac2296410843e590922e8c0fc80730e5e1ccc7e687fb20c6416c28b8f550b65079600193f101a2033406780f704a2016c7e982530ba203244138d03090e079447784a710922e8c1f282db2789129e1f38b6904263512243c37501a20334067871520da178c2df85cf00be436c21fc03f07e5109e50d8a0905c228321f4c52900bd0f969f8817527c64eb41f293fc86eb1b9437b85e2858f000c06880cd019e03dc128805b1fa6094c06491e5010e309c8ed8ae50a521484298828903ca017c256857d062605a416a8303050209a402283a30c4a13fc156813b058e4f049ec8d010d6a23d42718305899a297a163c2c704564f62163c8ef033e34fa134c05f06c6259c1d3405f80be04641d341e5984e14c42908529010e2b948ed91e503a24eac1d386250022017c000885926e21b8a0d9c2010ac21b4482d41239cb6089c76b40f78dbe499a02dc00304a2016c2f1812301ee4cdc18240f78006033c091805b0bc6094499b85d1019206cc13480f706e906ce0648b6101ee3a3a091c00300b6178c1289337058e000c067805b0bc6094499b85d10192048c07b8ba282471744001825100b6178c0679337019206cc4964067844e2d6473b405d806e15840fd88de80b7000c12982510ba21b7c3728715019e016c02e81231aa63e1406880cd019200bc2a2820703ca38cc033830523b60db44778f1c824701746a98f8501a20334064802f0a8a07947198123060b39f41128f1c8247309c8ed852902450176064805d060a03dc1f3ce8f06eb08947a0430580ba08461348d1480bb034406680c903a2021ca4f8c2723b6165c298805d0782010441884ad06da02ac20480f707de3e4c7d7840f17ce129c96d8f9e81ef151407b405da3b60c1461385310b2e527c04381d101a20334064805d1ae601042af8545106212b41b683131a8a29ac690837525b6358202dc003019e1c6438a86e50dbe094c12885d10422016a1f2c03103c9016e02d82c7844e08ac73442118ba2000c12882530dbe1b9438a8719019e016c0648ba30367089c2a5822b01ee39c2033c1a1058606ca02dc0d1019a016c03382d7184e14c429091db010e074406880cd045634e478d820707820f140208493106212b41b6897908123c6431292db05523c7c2258f1480cf309c2cb91db293e021c0e880d1019a03242a5822b00ce0f04020883106da02ac1f7840901ee3c9479d840f17ce13443fc40f7805e03da033c22b23b6527c04381d101920f040208d43106212b40b08d3b00560fd420780450f561daa02dcc270a52476c04381d10192048c68183c10082084402d80671c163b9c69482458a96084e01781e4824707bc163933e80cf309c29491db010e0744064854b04560f04020821103de340c03392210fde1c8c02d8213005e048a109d49f0425016e02d884f10624daa109cd2b25c633d2033d49f00ce350a108c1d1267e0b1c42f4067805e01340f78d0327820b6c0338ee883cb080446b41b3839225c2091c53f2115019e1fa80668243147c295862481ef081c84540718122059c1f6406d93de216a02ec1230421000e2c9805d07660eac00180c900e210fc036407186aa0d646158c4f1816144414082db0606320a036c00300e2094407b949f00da07e45b4406d800601741d7806d073a094407b949f033e075a038c05d0766094407b949f000621d2036c07107de03dc044805d075e0ecc2c7858907ca40dc1f380cd070e14c429a848700da068400881b280e301741d983ab00061744064807104260482038c40d03ca109c3df87bb0e6e1e7466c8e2d03f2012c03841e58be6353a090c0170192000c02e83ab076603dc1d78bb303ca04847b4850b1ed904860908e410a16391a0f2cd690a1635ba07bc05d0756000c07b81e5189e0fc465f41e5848a000c02e83ab01ee4efc00183f103c90916a53805d01ee17842ef83ef04a20ebc1d9858f0b1207448ed8957090e1a1483740f780ba0ecc1d58003019203dc109cc2b189e) (ReplayFast.packedGroup 6 0x40f481081cb029a04549c281a901270efc049806c98eb26b41df80938ad20e9c60d84150126092a394c1cb0e5131ce25f81a698e3105c061913c98af315c6cf845f1dc931be2ec851298d744845e24c67871614ea632c5cd18c9075e0eb822b044e39b2632c0c504951406043824a843b08dc63082550a660874280821a8ed7092c12a45818bbe178400b858109061daa41ac0891069318e27f840b0151318611b910c866306b4198864a98bf006c0b586fa83fb21240fe8ba298bb448412c4c5b806201aa62cc5430a923bfa62bc45b08ba369a62ac25504be03341254c518b4216940ff4c4f882210542b74c4d838e097a624c0e304fd18567e983be8c1f0c4c0b5448fa56a123a28ac6150a2a183a60ac3c9182927664ec90f2988f093c7e94c45aa2e18a2620d51704bd30fe0438c3b84764d7a61cd1ab1a0530d63378663186930de19c90b4986b0824237877298671c6c38c825e9553038c13e484d8e362f1a3f2d28f22c10c7e4268410860b10944d84215863a0c7c10a87e4856f138c270830484af0adc5548afa84ab095c12a4c31850e3a7a22ac45508ad30be83f8414985b005c10a802b02362e12614cf370bb23cd24edc4230836276a611c5e320da4d82350d25722b21a8413f49f18b26097a4adc95b083a10944f8425384a6533c2bd82a8984352a42f14c1f84aa44fc12f42578006095a222cf1308b611147844c1d982e092a60dc5cd26dd30662c68414982f2cfc9b74b25964a069a60ac1550955304e1cf83d90a75304620a90f2981f02aca2c8d22981b21ac2624bd5a9923f4a54ac6ef1301281628f90fe92b7281420f8bd481f700d407d40e381c62a524acc40b082e5362372c6f30dca1a2a224c959089211944ad410f8506043a605c69f07152fbe28f852b2981279e4f38a72897f12fc07240e7a6ca17dc033c0e701c6019c13c43eb8b3e0faa46bcbef19b1168e38b88d68b3f167c2d14c0994ae10944cb4c07959a10944d54ba5a5aa2bea4f3ca85039a281a4f1c9e313ce107c5d24b0d884610844d74b07960e107458649bba58a109420e89ba980b29e420e8a809633106c58c4c01962610745914bff886a2582582c34b067e2c125fec41517892fe62d285a10ccd2fce14c91dc93732c3421289b892db2fcca4f435986b225b25fbc313243609fa5fac5a509b1191e32391428c93191c324893107b20e9a5f9d1211fad2fc67b38ddf08ce3eaa341c6e70dba1a0a5f7d00d25551846295861097d327942128bac97cf4b544ee4a4d949a107c4cd4bc5a576531c21292ba976f213420b4abb8dd2105a4d3cabb084a269a5d9cbaf156a15ec5d64bb19e7236c42328f3297572eac14a82851b2d2eae75282871b6923b68fc88ec80ef006c03b4047a40e011a159c4d705650df6228837c8a0f070c283475f8ae21d7a29ac3390a6928de19f8a36926b117c49a497d835625f2184c70b06112e9e2fb84889517005c32047ad8d462a2a2e2c1bb209d10662e284188f5317dc3d6435b86b61ea23b1c1170ec51fa638487e8910f0a7c4434ba1806e46c22f9c5ff0be509960ed8264804306dc0104b97836e3b725c2c16118fd2d86074945096b3070491b4b0f84024a2a422d3391089214600b885093b310547e9495392a627624e7c295052e369a1f8c3fd07e23baa22ac455139d24ce5d0841f13c9115e587893308ad2c3e7b28f6b08ca3702552cb0f15492bde6be8e2e9493005c52445eb811617aa568c2f3104d273e22d89ce8f073da41ff8f6485d32b443c18a1285cf2bdc17482e705ca2af2174caa305d22e0a57bca7705ca2bda5a3d32d1481256e226895b1ec52c3e1fd83ff1dc51dd61d787748a0314a400d903880931404154804912b12aa65cb83491475217e99c885e951b2b3c5468aa6954b3bec1fe8ede952b039c0d34a8b84e60c72423c017108d297e0808148943b287454a834306522a8250eca1d25a2283252ccc411b620a1c7504a558a62169456181ac949320dc5114a4581fa2a3a4acd0c112b2439422446b9a2ea1ae2072c0e50b011ae635c84e109c62922250d493023212841d9814c944320dc0d646458c8a06b20e6c3370399287ea5181c90df61ea481c49ef807e041c05549678b8615ba4b1c95704fd254637d9038925b163c29d492788de466247fcfd307810b9617282eb0195236634f8a8e91af1a740d648c98c2e187441b85e291631c54a0a86cc912333fc103892690ef11342328f3090eb080c0fb8cf690af215c436c2050406350a42bced5040e3492399c733040a07dc70f484f88ce114c784483d99be07e46bd482b8e160d7a3ffc109020200aa3fcc0410812241a3fbc59310551efe9f685e28f7711bc15547b9a0ae349a3d9c51f0f4d160e38c85e30b7a16fc40385828f57470421d897a8cd7076c0f78265985609920d8c5290a62192c0d843778e32177c33583768edb0f1402f81468ed721ac1c347339c0e07ec76a473182ce130a397cd41040e3cea390d1b314251bde5358a21068228aa296c0170a5a061a368c33314411ad6135831a8d0b1a1448745f3862e039c13f4535864e0cfc50f451786420584420831c8a230d6408d802b034e039c16a44bb9a5e081c77c44a984d6258a253c4e309c2287224eca551121121e96a8aa308362a921f3c70b27990b6e1e0833126b90b1e23786248573)) (q (ReplayFast.packedGroup 6 0x306625872904aa01d40018017190a0c3c0948c7d0a0a0304283430f80ea1ca412a8c4b093e163c2c485e10bbe005c20187df0496295429d830f1799321603a83af0e52095489084931896127c2c785890bc2177c0018017033604d40e1824b0152295429d846f09160abc478805b081636842658bbd03aa2e92641c0a1013220c263fc12918fb1414472450981be1422611c3f10112308a4c9c4610d62264a63dc3fd1b6d31e63668953055d31de38c8c758006307a52dd08d1b410d66681825506b208b446f48c98e32005c46440278e06378c0134485862a12122c1c0170b05254652d8950967f33a42338d6a93272cfc3ea4941a6ea4e344c9493f9282367c49f8da68f0747945a18bcc87f71e0c1fd83fd1f4927f64fe8a848f770dcc3dd48df9daa3b342a188de86b30d645588339150931465518341157d2f2e76f8ef91a5e2f2c7074c0f9dc2349c5878e08921b24341a089e1064e275a5adc33506822d6a5f7c00100552f2e01894aa91bf3b546928b0f1c0d0d661a3834114e90b3e10b835912620c5416744af871212bc46f4bbda5aa2a9a4abc01712ae1b9c8a84b7d943e21d259fd0010175287e1158d6693fb0d2c50349f39e923bc24c5cd670f720ff401b898a93b74eb4771412396fa08ac09149a3a3ee3b324c5cd670f7215249829060811b023406349878196125c53e4985891610da4a9c46f2905228e45189f292a30a9c90982ae91d7276c4a9448f9672123a404c41f1012126c24a8bca9147126c24a89fc9013452c20f849917791f8e43584fe8f63032c24d880887e30fc476d8ee28d57005c1ab89570dce29241b9831c8b6f09f4a4c44858b4a1aaa1cbc26512a107f62428946829b038c13d4093950a1f8c4d0404380860fca03ac09300ea52f42db8397264e05340fe91ab18a916de0a6825f072f521c03ac14d134607f403a839704be2cfc8448c55022e3f1c20b439783fa0e5a03ac1fd029a024c1cb825f00ea422408c83c521e6160660b8c54872f40f45f741fd802e268c0a582ef010e0724036419d8e3a41b20bac5c100065164472414d8296268c00182ef012606740a68689297a41d40ba839720aa1daa0bad2790c761c6483a94bd007e000c92f88e517fe0224125858104aa538c4a7414d8296268c00182ef033a05d4835814d11d62f520d5c119167251240f9414d8006052c92f89a305de024c0a682550b86092c0a589a300060bbc049819d078a15d44c28fc6829b40f438e8c210789024e2db8a1f035605348448a8b0b6e287c0d5814d03fa4c9c03a938511461ec49d08093290e09523d8c5b7143e06ac0a681c9012e005c036414d9346097c12c81cb0b9a0534a52824a835706ac8448a8b0356052c01f80752112046446381fd264e4e140e48a1f0b6e06740ba8591077e1ec49d080ab220e262c4c3871b18a91ec60e480970f6201b250fc19d1346052c0d5807503920d8a408c1d118a2201c61a41ab8b6e097ca4381fc833b06740d5814c8b6f164c0fe45818dce18e452442ef83a200fc04391e510620bba0fec9a303fa16dc12a825f00ea422408b8119270a16041259333182e15541df458183fa16dc12f81c900ea312c2c0814a8b6f072c2db86e106d516de0fe90210396053408a93851022268c125825902961e140ba85b7007e01b404b8c0e9023072c625814b029a04542c0c9a306c507f662588110bbe268c2c082550496163c0018a1f03fa2fbe0ba8bd5833e075a0fec1fd1671287e2b594a3029a070c92f93849347066c8684981934626c2408c58104aa08e4625814b02ea41ac4088fc311d6041c0cf805b1ded204600190ad029516062f09082872f052c8358fc30386041c0a6839717de4ad20bac58102ea312c8358811143e15d41e248118b02204412a823702ea312c11e825f130207a44c2cfc3022e052c177808901520f1c1e280f7282a2f541c791550c0229224c0c58102ea46aa2c0cd0302eb16040ba856b294605340e1906b1896287c92f458182ea15ac8358c4b143e204412f8175227a170c9c2856b294605340e1819b20d6312c50f81cf0296204464685e10b1e0bbc0448981070e255c42e8a430246080c108cba3042107f62b589850b023fc20bac14b1022312c12a81750036045403a80c181820bba0bac8110296095400b8c4b18ee31d42c9825f2112072405c811302ea010c0158363012e3154883898682eb204400b8c7702ea31d2049d089023202e40e4809282eb052c2c9825504be02e46b381c9189605d40fe814b04aa097c05c81c918960d8a63bc2550296045c41390d521120534377864301be097c0cd858f049624c461c82170056042495b4c759022052c12a8c4b18ea155463c825f2666072405c836318a931d64088c77033206a408c8c790296097c12a8017189605d463a805a98f331dc0d481991022052c12a8c4b0bbe31ea63bc8110296095400b90890032053412f819b0bbe42b4125498b835222cc4c3868710c60d8c4c54811a90e204261cc219049520464089021187120460e5814d022a06a4810814b002e31dc40885550086216c04b87a690234e1462581cb1ace31e40bac7b91ace03241b183fd02ea204402593e298ef072c0a6811520424e140a581a918961ca412c8c770aaa4ccc63dc363049531e61b181fc98ef1ca412c801718ed202640480ca98ef) (ReplayFast.packedGroup 6 0xea420946b78dfe1ada4f5c12123de0d6220dc41b084627aa664c449055119463288b0909c22c42328c4df09ca2c9a121c2430ca1231e46383be998f337c1038db4998b3ce479484531b6132bea5882ae98a3080c1028d6c917b092c45e873c976f0e7c5db472781ae11343934bf797ee36ca61cd0150a8a45da5fbc2871d452cce39a925494ab2ccc62844cf899e13945f040ed90ca03b2329c1d10ca521ce0e8887288ab124c22a4747811e2fda061c0c30e8d168e02c8cae86ab0d542d148cb817a30e2123c5a1048d12460e988ca86a71b7c248402186a60082296c5a114a907160e2852c8ca7194c9af46e3807e1b8a661c45d212d088e044822290e7023c439494f86aa253a4a5c2d71295330615b9280997f528c0a2427384e608524a6cc3b084d10be2178425129932f62e68c63949a25ca5b2c8e9244e3a72526c3a1194d26565268425132a2932517c5371a812896512834b164d14d61a28535065a28ba19cc339065a0d1c5b2427781be489c631827692ef4f944bb4cbb9d5e097a65cd22d0152462413f4427884e06b260ccc1918c931e6062825a981f281c1998a7292ef41bc1e191c912ed2c86227820719e12bee63c8cf08da314d43688aee83eb28945918b0915f62c8438781f4848f091c98b4b0b9616303a170c2e11749273e294864a91d3261c4e788e8913f01ec44f46458dbe191247fc8ff1a0532de0df931e930f0a4414682931b7113564c384d493930bac17189c8925f038c13b4861925e21825a3cb47019532d66d982991e7d327678c8f231cde2e6470e45c9873e17242084c4fa2a24d0a430c8611b612bfe7e38c4e95fb10547e98c9c95d3111c22f8f3082e72bbc57f8ae902e62bf2658cddd1f4e114c7cb4caf848607b264fcc9f060531ce23f847d18e532ae64589ba995303a40154ca790fe105a652c35704ed328e0b3835892e700ac43f89728e434a94390486785fe3ee22ffc8671669149613b85ff064111e624c8b2a879b18d424c811108f20f34292498b931600aa5b6c425083e2db2513c98f084a289a253c4a70e4124f657084e9143524ee49e84e31275196e384865a982330441e04ca1975e12645d44c9f9262137264ec4130822030c9f649e388f643ca491c92313c5326e12b832517b6112264bc2bf05820c5c3c381a6968f4d9c5a34c939aea07e47264c91840e34da647c73f2931322e4ad86072275269e58689a697d71c24381870d17d521fe05f887e9913038c28e4995883a265226ec4dd06051c1e53d8b1f15c62c8c3838aea990f4eec221845b03f238ea383c70703b9321615687c106f131e63a690bc98c717fc8a84317834e0c5c55444d594e229dc5398a7d14fe13540b94c51964e13445904c0f9642133c5844b33899a13845994b0b89be13345854bef891a3fc41814bdba4fa4dfc18e831b0bfa4b6a5e5d4971b652df6566842115692c96317827b0226051a587cb0f26fd25f6913897d028d2c3e93e9028942b49f480f4a099412285450b81731415145e28b82792682179228bc3210a2e068c9a0814c95e3405ca4c46458dce1bbc379864480cf019c13d4abfa2423f1c63247c18f8247aa4dccaa313711f9e3f38bda9557289c59b833715e12a8e210922486532754194899c895309ac25486e706392a664219098951b06044694a0d830605fc2cd48df868a2832060c0c11113128c03a444fa8363d7c6eb844f1b891f266db86fd91123cba213c5a5062a1f2428e435990d61322060c0c1084e0d64a8b86fc86eb1a3c12a435986b2030421381c301fe041446f800306ea0f1c09488d291bf005c1ba83c102fa02645f7435986b2237a4f9c71d04a9237e85484268f5f535455a43598e52109c0e1818528420d64001801700b61ebc0608d0315190d663948a99084e061462181c30fbe05fc3f880750926132c06085d104aa08b446f8d0327e20d641578c51181e14e41fe89f317792a6621380c1002e17443d78358951b2a242118980941f08b4587496595462afc5078ab5068643a2109c213158d109e0018427007e2394484808300ea312c487442781822c9421386fd8e2a31d2213cb2502961f7c001925f0152042454c80c10ba203dc2058c1f04aa209c37e86e10496340c24983ef093e23bc4b29131084e0aa49528bca884f109c54691ad21d62aaa4b2c8f112ca4d72592c0c118861c74001925f282a41b416d4a99953203041ba803f0006242447280750106243a54cc0c118861f7c201814b00060424054925f080e5054a37849f05b64d7438a852b262a13fa32bc7090cad0b860658afb05c22baa4d1c0ad0d91262e41880628f5f320c9be46eb94ea2a14503942314fd184e4189098861f138c96a42cf8116184a0dad3010ead042600a920c81831ca42f085df002e163c03a83af04aa312c06090d5104e045c32186e7036a508408492b7059e092c0d18320836b000c00b858f0182209c49886e70dd61ca412a8c4b0bc2177c0cb819b0386092c2d384c9036a249c5478c62836b01d4060819b0006005c2c788271262177c394825505021bac0cb86e70496169c2648217038604d40da85970c62124c62585e10aee17440548c63055e31e41f786ad0c06132c1878b7d0f5e20a450d90eb155d1ebe50983e7959e2a641f38aa6861f262c5de89a3045627ca084c7af020204240318b250495))) (q (q (ReplayFast.packedGroup 6 0x1b445d2895d24fa08a453f4511878218a4179829f1f8e092c374831d14850c5e12a8c4b039214347ef83170a1f4364368450d86063f1c2e7414d84aa0f0406681c900060534265850d27b230442038bd28a1b07242868fdf216a29d2286c25500063f1c55f824b1a46305c1f7804507a5053616b814d0e5e14349d78211040e0f920a6c50f0a1a4ebc0a68abf1fbe29d450390eb14f505360a683e48a1f36cc7958f0d08a22ef2174c2550782312c16b80cd0392000c14086290dda0c0c17484cb0d8a1b0c4ae8c6526ba01149a983ef07a64b5411488de87a74fc406493d9042201cc8ff8f0e85d30a0418186290c060c5c86c853505d10c5e15e85f704960c5c85142e9a2e62eac5fb90f305d2331c28683d308c632421e9c3d322622eca286c3ff0e910f4e5c892cf0af62d645ec42e985d22f242ec8db708c63c42174caa715962d6456742bb9896127c06681c9001e14e4301855d002e04bc09d82d70946124c0018ccf075201048f985d30aae1d1c64c83ef05d20a0417982fb04aa0aec1e98e8b0a1a048431288990f5a28dc4c1450da4ca436451a850f17124e3c9d143d3885a3a2c47784cd09c6499450b42bb82a2005c00180c907a64f64663872f03b6143422682bb02ce07ac44c450d9e2a34f429b8f2c87a7005c1e9871f058e048411f88990e4232721e9c42d24ca43641b8c3d306e10ba600b80030c521bb493290d9015a419417486d1180a300441c84cd0e5d0ba6001859d16ba2eac0a68cc7050e081c68c414d885a2f242ec870f1b6d003e0668c4b0aba04bc09d82d7093e128c249800f27e20f040a6828105e60bec1568fc70876173c57d8229055105361e08c4b019a0724001850d05ea3f1c0a682e9125e52642888229181d1446a4c93d9115e222c54042e9a4fa2c620a6c3c105ea3f1c0a886cf029a032c38482e9045227f2174d3d9140e5374174414d87820bd47e38369049a07246258505019a5264578814d0a2e28540718345056a1d3c6808a128a1b0b5c06681c90006032412a8511099614345d285ef0da249f45ed8b2114fd17be53b85ef0e7e222c45745ef98ca08a4602450d860615649f8801729320af421d8c6504962f4437086e90b96268c92c86f707de53949ec850c8a230c0c12a85591896005c16b86cf19361c7c2889173115e08fc16281e9103e0f9422482528a230b5c15e843b27b23322007c12f0392312c28280cd0aba005c09d849f0946333c1d480410ba61fe43a383ef071e003c17982fb055a095421d80e30be600ac260936b03d6317c11f87ad1445003e3678c4b0392000c28882f5049a0da428b949901960d7c0f6801d124a17bc4fe8e8b14aa1eac555857b07ca003a2f7c003180a300466388770e5d0d7ea4c86cf002e03249b58167005629545c28d01181e0d7a288c6cf1896005c0e4800304aa1c7c18186f7152a144439f823f03ce526425f873114aa1cbc3754511a6d61442074c7b70bde36dc37e80e88f6f2eac9f880728e1f1134797459d97ee379467f85d9147d143603983e4829b07242828003293232d40a68a1501c60ad43a7435f996a387441f93c31a81003e0078d7285770d7c5c8870f251a1e4c40792cf0af60aec32f863316a1003e7c2804d001d0f4e2168bc909c6107450843719792282438694dc86bf2e4c5ec8b530a1a48fc1af4081844e3a22007ce8f1f0a3b247c98d731bd60dc406a859d0102103c016800f0f6e0f4a5e4caad21d2286241fcd6f1f0214dc7d745d3999e1bfa039c211107e01cc94a85610e6e174c788474f8e9e2f2424e4c51970e10745c944739dbe11cc6d14069a3ee01a46a7444183b630aca108403088112ee62884ba8b9f000c75785cf18a924964a3934112e91bb628f86ec889f113c189ccf1051e341485e408f811e038c1898924963352d427f495d847e2572588c08f062649ac5544a77a16a2c020a6c0e30299230602688c08a234d242884a6b844e3c424f3c313125d2556112822b1cf11bde53586f682e3417c0dc8170911717641f245ab84c6222a273ca7715022a142d589e689cb255427284e692ab2554588447988f2032a460cc5b006248620a6c14d2682210245bc1f71c550a6e298833081b336d47878f431d4a3cb406c88b681d33c446a2829b1c4102460748090897b06940d180e30f51024604884bd118129961a0833f14c928ae2be8187034a056455482f304fd139e2738a2a8a2f072400182f5049a0da428b4b07960e108458c4747989625e2307c08f0c1d1a968e0907f04421a9426045178e8e17cc28b45258a4a2c922c0c003078a3f1c2c04d05a4da01ca3a3c1a701c61d1a67fcde7050e3b12550c32d068e2a8230ad1450c2933ee42e94148ae34064160948a874f15c41d34b9d864e0d04550498393062e7267ac2271ccd1e46826825484534fdc3c8822927b1047659c811c8ca319445594cf38152060c4694ca59a9a1d347144b058096078237bcb050ded2bc65788448951b0e7418f40ed802e00ac07680a2908332944204a79815200fc54645fb8bf6130a4d0c9a1083e29e253fca7514fe133496a4cdba5aa26da589cb13083e26f2564c41f1591294e17d825e94a3294420f899e947705640c34799945a28ec52991490f31336604180c699a7122427d4cd189160cc2666d2eb0195282e1a2832d1415332e03c88188dff) (ReplayFast.packedGroup 6 0x13f40348a1f1a450276007808703a201cc42c8041009227b44b681c9028a044c201942123ca0334001805b078218444a3919916ca296c18581f4812f309c485853100cd01ce007808718764794066855d021e01cc17a824d05c224746134073801e021c61d804928da072406691e50aba043c03980971fbe023c097800309b64dac12a82d703a2124c1e08c25179a0c640b48161042a1d3c04e92d5170101a64008068812f072400791e5019a157458880871876043c039812f05ae0124a36849300060f043088c2504aa136c0bd8303128e46645e6936b0dbe1b9c4789159293230b436484ff013a1bdc9cc865080e7003c0438c3b019a47942ae810f02a204bc024946d03a2124c0e4800300820ed43fc80ab071e136c9b5809702ce00ac7ef816100e64f6468088a9056d01ce03993d5083a2a5c1998a10812f07440e48b1102f6327c1af9185271101ce1b8842c8093127c1d4800f010e30ec8f281d1019a124c0e4800300e650840a2840313da045412984a3075e08b412682371a06025c0249377055e0a943af8947062a06b438f86c50d4a306469140498392000c064805b16fa0a6c84a948b0c521464024429b81ce10ec2274097a0fe08847ee83e880e7003c0438c3b23ca03342ae810f00e60bd41268369184e13b414d4073801e021c61d80cd23ca157408787bd025e0b5c1d481d1092607241d780731fbe095404782d5012e0f4c28f85290a562edc1568bcd0c4a05a406c849d1a02121a16ac5390559025e0e48fdf0006479415682d50e3e0484541864b012e0cc216ac2ad23ca07449c5862301b2102c60988f081b31b0c362833080e70724066808718761ef416b91e516220c0c16a91b904aa190c116894707a60fbc18b86f70c5201cca4c80d887a7021c9a9935d00fe1e8c60c431780064614265840709e63f7418b83d3162a29fc61b88de87a72e9461b8c50862f000c9ec842d14fe2f245d585d90f910c4e8f286650ce2025c26c42e9812e1e1a170c087187609341b4826989da1e1a129d1e5010e309c572852904d105ee58884dc821f4794336867f1226025e18c8782808b3d141138e74801f128c00782bb021e04a401f81c90e8e003c08781c9019a0ed409d817b020200fc09480970a5e0fbc059800301921e142ca89ad008a0ba20bdcc4b087d043e00783b5019a094c17084a3039250840a28115270a09342bb84930006184415d83af01660abc0e48c43028a04644a3942100ce07240a28119284205ec6d08afb021e33520bdc003019205ec38380ca82f733540bd88c118790b86129800f076a124c25183af05760724a108003002e0abc47489ed05c2140c27e88710dc251b458342e18d9e1bdc2728bcb05c1094e0078577019a124c0e48003025e1a0424f83b5075e312c308855d128e0aec12982fb05ea093403390852932032c38380b315f50aee00186110aa6466431290c70b9d094e12a91210392033462580030c22251c2828785184a0b5c06482bb05e60ab4071848929b2094c27e84ff07de02742e7802b218e011429e82e985d214f4108881d12a90ba6108881d14d6399a129c6cf0892102c0a7825327310aee0e480cd1896251c16b83030576132c174873f293205344578ba52172089c73384671b0d0ba612a81c918961414066800318aa4dac8b986e910aa2aa404e8c4e8577095489082d700061b3c22482a90dee0aec39f949918010aee001883d0da60a6460042b798a24e8c193841d16d5053637b94990a1d03a65f590b5223e28e2034cf3d1e1a35049cc85492529003e00780cd0392032407493f10782312c0a6824d11fe3f4c15b803f0252253c342850505020fbc00b8ab9008a01a411583d2856f053400781c9284205142018113056e0dac15782a50dba17dc59642b7801e100c074814d049a23fc25184930392000c00b836b2a4227b436e8629064223a427341eb89aa29ea0a6c00f01d2312c1e0849f019a0724001814d007e04a428289790dc6036c1f7816b18aa173c6818c17008a23bc1e9416b839e0184015414d87820724a108145022a09547e38c1c81d3003c24f84a3019a124c0e48ccf0752174c62581eb049a0daca9086dd01d20aec09481010d0a243c2828409029a130421d8539054d05361408003019205ac254814d097624ec15b82e3024505363908e8b02990aee15782a50aae2fb2074c1c906d61b74a9080170082000c4a78629080603a447489ed0642340c27342b7856e13842748a2c856f2d3c20e8b5683d7312c02083a9199e003c24f84a3019a072412a822d065e0aec29c91f30aae1e9c04b89ed14ce2444371810105422ae49b581eb056d0aee12a822d065e312c06680410752003c24f84a30392000c15d82af054e04a40808685121e1414015840926d607ac367823f03ce1c7c1b985f312310aee0e483f32842016c09142b7913205ac86c87ad0c49094e47a82b71d15053678c8a2f1e7503a60e78041039211044f687b280e7000c064831304a5003e09781c918961414066855d02760b5c24f84a30926003c29c82bb07820e540a682fb05ea16ec7e384bd21b201cc1148a0b181d01ce86c800301924f6403983ef232605ac34e9065097203a42108a8080e74f649f887b7019629c453e8073079905361e08c4b05ae03340e4825505d20534288850d062e3f7c26586c50d86)) (q (ReplayFast.packedGroup 6 0x320c8e940e981d209ec095857d06020574191831a84f7128c074812b0afa0c0413d86830a234544191c23904a909ee0e1835702ba03a400784a329d60bfc180901717de04ac2be827b23be49cc3c883bc84f7057488d86bd030e09ec08ac4f9245903a617f84a303860d5ca75811501d2446a08ac4a306ae523c0898115228e0c0417f81c329d6057428887a90a2e0c8c374927303e61daa28bc3750a2219cc18082550476178a288c301001e097c251926886eb0c04185435781fe04141ab8301024e0dd42be43998116091c0b5820a86af0d5c0ae88890732070c25180ff020a020c1b0c01706c2216a287c15d04ee0c6a286c411048e104a283c15d080e53ca229cf611eea114c6e34501840a0942273c301178d139611d856480cf0dcc03344dd91d2032a26dc1f30a5631220c9c5b90b5a064a153c121054d099629d883b119507be37386df04ca07ba160c6df0582210226cc72904b1135638582eb24f5130600b861f148912f683a94bd17fd12e60c2843e89531c6489f449d835229e44698039228d12260ca88eb05d626a2243c19b22811216635825888ff0bcc850444fa932463a1e7c1f7079d10fe09a843e81db01540e78039019e04dc095813d11ba03b465481a6888b2ccc3ad4441801e03fc084443f801e31fa216c00f04b11086765822b1d51107636f871d09b90fce37d938487d310447ee83ad0752451a1e9c6df0f8d0f3636286c30c3e0e2c2ca43a58d8a1b0c2378c6687471c2c32c43a1a45a09f21b8c73d04b10d8e4c2891686bf01f40d3435b8cf23262198c5870d050cbe01d8148863307f40d34317824a141a033cc9700cd0c56554827d00460932072c4b301c90c4e2e8830b801e097a170c49322c615dc2c483af0776197c33482d72072030216ac70d25fd0b3646383c6858b05ac0d642bb86ba095215bc463080222d215ac1d11062088410f868f0af90aae29d8c0b17990a6e0078a52849b014406341ef858a07ba0e4c21d1121071627c86ce82e32534a59416b8b4a087a0a2c90b02ba476a06cc4090d9d02de0438ae4816b29945cf834b148102060408fae813f0af4033409b857e2c440d34097992a2eec2d68bb880fb11fc4a3405f86e612140d640438cea02e2007cc4b002e010c03e800f012a027c04d81c90c822a6442c8ad3016e1b8a021c07d001e025404d81c90086005c04b8819016a1aca021c00f013e017c0e48003076a0ebc251849f027604bc3088c25019a12b42be894711f628ac0af89f50bba0aec1568042816b003c05a80b71086451a05cc6112331025e545800e80bf01f400781c900be041c08280ff1516025a02fc05f001e0724545814480bf003c0e4805f020e049c08280ff012f211c371405f801e0724001809b013e0254066805f0f4e148c29385570c82206447d84ad075228ac0af85dd055a5264583405f819a003c04a809f0136000c1e083c7025e157447d8159038a05ac1d08b171a45010ea4c84491801003e625807d001e010c0e480750172017c21f82f3012e000c06d88670c2208b4197803f024e1414015852f184a14ec2aa83bf0746424c0b583950a7a0d6c0a88747197a0fbc151828101de0b5c1268577053603642168c51055622b419f817085571e6419f940085374edc115829b033e321c222429b994a50048fb405f808608b41978097001e07240a3805f0aaa0a6a02fc003012e010c0e4800f00ea08b419780b9028e299c7f18117022a47241268577077e0e542b48c1b00be40d40248c190d52082c308894706f201d416b8b7d01b210845d7940317521264a0040d996a62f641e68be2808701f40078075012e003c0e481eb01b2155400b829b028e0334021429b94ce479a06cc097001e0efc2b485770392000c12a903505ea0c043088b2501b2049c06686e281b3451c06c42538226297a04bc07d012d0856166864722a907ae17d8254812f003c03a800f0392000c1e383c50082333c04b82ff05e60bec7e381eb024e0a8c080850512f2005c204838f00561b3c00083a3074a1c7c12a81f5047621cc6688899042a22442858d00842b067c39088ef1e6507d61148bd483d7003c1e38041078a07248e48147228e41bc08a8c1704aa16043bd80871221025e00783c7199e01041e281c903ea0bd4180824d1f8e005c06683f32392051c837811314ce025c29287a70636147c29185570eda251ca4c8c0303d61ec444841f5802e003c1e38ccf00820f140e48255019a10541f991c90eda20644ec856d0a0105ee98b945b0ab5058634494cd0c59043e3b986c303fd03a635e8b2481b34724a4c894701961ec41bc8706813b0b045614073a6361814542406988760aaa007c07d001d01266178abe801f127c0e480cd001e4794024843f121e04ec0438c3b043a01a41899439011e0a9a034c0490252003c8f280cd03920d8c21f821d26d6243c34280db0276124c15a83af075208746818151010e30ec8f2800300d20934039816920fe088420594730996287407440738c1e4a6c16682a7081613fc30d80d880d3476c12a949f02d23abc9bd4049893e0124007808703a2000c0398859008201a41268c27094630941e040698946003c04381d100e62164020804913da25b40e48145022a044ca1091e5019a027415782a50a7217dc13f9159001e000c26d896d010e30eca3680c90e9e) (q (ReplayFast.packedGroup 6 0xbdea43830a857f521c15f42cf83d2095215fc63f05f20b6418542659896070c282420b9896159202fc2bf00be0afc11d82f680bf312c33e829d0416142434f8c4b053a037c16082650a1215c402f42bf853a037c1608133057e0a74257836906050afe62582bf01360b3c87b8239048e178461242f798960a740e8825507320bdc1b3800f125e0ddc12c44af8c5e09942ef8610889f186c311853a8867312c0e188cc8033045c00c43f98c0652d21eac45b08ba14da1cdc46719d90b1662586df0dce1bbc19085088557448412a4047a242527c28640318b8244846384009801236d40188da9076a36c402382c484031014a3140478812142c6d94009855636cc1008cdf005e15dc6638db70a9600c46d485d907fe113c86482270502361c0238dad0b320e6c3f787f50fe63f6439a87fb0b661ab43588537118636bca7683f907aa0024219439b840215dc6638db7044e361c2ec854b216615fc1cd444f8aee08046638db70bb2152c3aa8725044e42cc2bf8706873736ac3de8d7a85570aac162cdb7006236a400782271b0e01048e942ab806210246d44201806236a410084091b6600c46d483b70a1636c2100cdb70e1e00c46d4803d001e474a018cdb70062337c1008055044e498c6c342019af636dc1008db500bb0ff402e42019af608046d58563009e0aac3cd8723073611b49718dad058a00c41dd8cde858b36c444b8daf087636dc11386a51b0d0aae01b90611b6d08066bd8db707fa08046da805d8bb20172100c0310766337a018c2ab1b6a0b1466b879d0e4a019466391f7050236dc1138d870062003c1008d7b046e037412c85d1095e144c356864d0c0e482429b42c59b6e089c6c382ab1b6a15241fb85af1b5a1ceca4f8a0f1af50aae6db82c505561c3a162c52f00ca01d2155c2c50a5e01940078db704b2097c11c823704760d9c1b48d7b107a0aac14086fc8557312c1bf801700ce0aac514844e8557312c2a98677220211bc61282aa858b14bc01880651b6e177c2f0807520c21e9439b82271b0e0b1438f452f80ca36dc39085df0bc214bc101883d1b3a1c3c162cc4b191a08dc00d81ef058914be1bf85e10bbe31ec6db91f70502089c6c3852f0d021cbc29b890528511cbe62589268e5b0e0c3c1452f98960a042f085df1b3a0304474828318c203742978d8d05920a22390cdb7006241841138d870f4a1cdc0078fdb0e3f233c6bd470f844e361a386c4610a6d1c1e6bd8dab0f7a361a35ecc4b0d791c0611f913c8bbb312c2ee42479896091c16244458532111237ec54b0e99196e30486350cb511ee23d921e8de708ac1128d8a8d071a0c9df46ed858217dc44387a925321b1436181ad10962232375c499281d1b9699a86da8dc7213c85c45818ece0de21b2c58106ca11942268f9a837306e491a46d188ae24d422a84631f4d11665d8845f08b23cfa35ec8dd20111aee06a80fa895b241c2568cf28d670e6c23692108d4b41fca4f948b128916362c6948b20fd1a160078fe485870b0c4b84683845633d2267c4cf113519fe04a817d023612b2137c52b04de07ca33cc0ad0d9919ce15e87a8888b00cc44a844523b118b60c1807d11f512fe00780a887eb003c7aa804107ea0fbc113822b23a639aa0d2c1a5097d0d4e37783528a87312c37142658d762452012c02504c913962d084e4887f312c21f44b9989612e226fc5432441007e00f862c899f137c26741fd833207f2177c00f05dd19b6625875880ef312c03b42c18dde0b0232fc059284d090e02c82428b8f171c4654659802e076c61587151441194601f80a30c8f060462586b2838307040078cb68c87068c4ac44af8a7e12ba320c553186909ce00b82728c77032440446398aae27a225fc197097d0d4e37983528c5b00445264627989631f2200c401132507f60d481fc8c1f154c40845f3a8fe238c1ec86450b1e03da2f7c53b07ba29222eec2cf043d174e8e482cc8b9f112c673459d841e0ccc85241938e02064a2c8c2271cc90e7e0af83d710460e7c39c4587885e13844ad458186ca32c2100c04b0a92080490a456d8e5a1f4a2b4c3b500e915962bc820b00e914f62e884848a73136412a45379bde08ac6dc45358ac230e2297c6750c4d0b460d482d112d5145e0c286ce86c70d5c5e390550dc20dc21abc25f04aa170c125427b894a4dfa120c11d087508c60e18517029106be1ba80bc818f0ce40638af48317070c00b818720de02140ac889e818f0cd41a08aee817b003c00b81c3094605240a5807b1062046405e86e520ea1a24a5e94eb01d2097c12c871b00921a2c23782310c7649042ab8264817b003c05e8677109a097a05ec4a3001e02f40c5814a817b02f42c585910386128ca759105018e003c00b84a31126070c03c807b16924a0c40d863904ca0962063c00f002e01ec03c8865038604ac8e881a6817b003c51e830118f2070c0d181af0946451c186800f002e01ec07494eb147a0bfc18080bd005606a41d9942f0cfa162c2c880c70482082c4358362817b02f412e40e98386128c1ab80e904f60524294c30109cf164c185427b81d2128c1ab801704f6052c1bb8357094609ec1ba814a84f7128c273812b1166003c00b827b22a1139e0748357094619dc0a5866f09ce164c94140e98386128c1ab80e920ea05248a885178296003c00b827b8072) (ReplayFast.packedGroup 6 0x11746ad42a799c233a42218ce682c30a9c02a8665220a42840b08eaf055e048438d84bc82c3072c1538665105a428429585730a3e44140b0823703ae067c0ea87b0854f015409c8137024a005c153839701061eda153c137024a015433c82a7042a07b2153c055007604e409b81cb002e0a9c11e8606854f00ec011810b026e19e475781cb290e0dac36f9155054e428233cc055007604940e585050921136600784d88ccb072c08b877c8c47150410384448ab7020c2a145198a320ab2280c017106e258a0dac54b112a1ac40da44c1802e25ca052c03f0149113635680ba889700bc9d9438da21213fa18cc44b089a14da09ac8650ab504a609481350a0a005c21f865100b2210a169c5010c510b3e2a6838c8597048c150c0872101039e150814b120a214407385670e2a19947578553002e01ec03c802b004b009412a40e790a2039a150c2a107a62a3c46c8ad112a10a862608851002e154c30d80e7230a0e942b382a121aa192c00b80750dce0ecc03c81312a0a1ffc5b094bf0631039e38a801710ba06b204dc29f0136039a13ec6f3044a1144741426d90922da210dc239043504562fb80510c4609b413e81592562070c08a818684db05748c480510c4614840e190f70fa2039a0d7c2c90ae607cc00e851880a317dc400871500a246040d791e3053e1f320d7c05110021c548c092b1214e17dc0e991850cf220240d7862b053e0b3c16940518bee074c40088370e2a06bc36181831fee326431581ad0f220b2c13682c90cfa14140608051007200aa3c8c18302fe13e438a8791018200e48e98cb8901306bc0e3871719320daa400c1af193231023fcc00f19751fd600b8836802b3f4400a921e861b08ec9a541af8ff2005c0d7818102fa545c3fa830d062f0c5c12a47f580ea19d43fa41af835e164c46447f98cee1fd646482f68fe3049c092812900e91f3608381c3230a429c47e8b1b215214143a68039108a0154169478ba3021e0a395c1ff0e5d0e5e0828432849309241cb46d1a20a28c231bc3b923e1115e2b881f288ab045c219435188aa115c36883771bb9044608883510fb61f5c3e5872b0f1618da3e4cc83291d150e09381330a851f1ea2c90088c8f019ca4c453b8aa611bc29d40a5814a049c099850480a7014c02886468f770b5c216905504a91ede03d8079108622aa3d9c5530cea1652317c36d0c5d1eb63a286288f5700245748cc488b3116400447a398ea0c2a26ac1bd09a9006e88c948e8023004400d8cca8f33070c007948f00f6199a197c119038610cc197903a80630ebc1da80310776030215dc2bb15ce003c26c82bb15ce29a417d81d515c51e462b885e48f0f2c8c93b8be28f0b070441441b98e1652040dc477b8172177c3a2c0b90a031c5439743658a020d949f585368b9f1d1429b85cf19d514061b28cb10a6e112c6e942518a0209423b9c1430ee61dec1db85018a0222da3bdc77302860edc128477382861dcc1fe87788ee70ff43b3c1f7040a392a3afd0090eb7020c04285ea8eb34614887841106aa0faa33fcc4b0cfd1bb662586ec8587312c16144ad989612b2316cc4b0c591d3e62588da8e9b312c62444db9896136a1b0cc4b06c11d2662588dc8e73312c447431998960c6224ecc4b0939039662580e4874b312c1d243cd98960f3225ecc4b09790c56625831481db312c07643f398960fca0b8cc4b02e1026e625809a80cf312c033417b989605ea39acc4b13cd023e625808e8e43312c588407d989601f2087cc4b021d1c7e625895c8e1f312c639470d98963222383cc4b13091bee62589528d4b312c506467d989623ea333cc4b11a5199662587ba83fb312c0fe4639989618e21cbcc4b072d190662586408ca7312c4ba462f98962aa2307cc4b0c1d0fae62583ea81c7312c071462198962fe22cfcc4b0b3d14b6625852c858f312c163461998962a0a16dcc4b05b5181e6258b488bd7312c46a45e5989625822cdcc4b0ccd15e662589708ae3312c37d4001989600022b2cc4b0bd5157662585e48ab7312c2cd4549989615e2297cc4b0ab91476625855a8a33312c28e4513989645fa286cc4b0a31141662585048917312c245446f989611ba284cc4b0fe10e2e625838a870f312c1c3437398960dca186cc4b06190a2662582888413312c10441ff989607fa06dcc4b01b506b662581ac834f312c0d344af847e5012213cc4b12910e660aa87cc86bf312c4af42b598960d7a138cb5b16e20c9c5c7426b8752102a036c00f010e0e64965806c83a3330426984e309d22f82036c06d07320744657808704e201b41cc81d12462087c5e681210aa6003c043908126c6003c92f82a504d607cc681828107de129c15a8407082a4d7215acd03056a47dc1158f0c856b47dc7b6427180da0e640e89231179a021c05082b504e20a920e8cc4b010e074431084270386320c07481070ca605245fa8220884f0afc0078087215a4204a3d86710cca312c21385a11685109e62586210c32021c0e8821f1076109c1524399801e021c314927327120afc5e680e9215a4d8c92f9081029619c40f980c12106097a036c00f015201b4314938901d22f32036c087001e02a40e181d1014e00e4036839901d219c433286210ca61e0a1ccc00f010e029c020807b13de0e642a98cae8733003c10e80c11a06269a1bbc4630e19))))) (q (q (q (ReplayFast.packedGroup 6 0x1226212800f13610b9e88d8003022a236201ec0950be2000c2b483c5075a005c343803d157a269c4d48307210e41b48b18ab7033606a405f871d0e2a12640a4884312c900f61d686870daa03dc9ac84430d0e00f41d680f7002e3bdc3f684af0bc61c742448a8905ce467c65346d592460eb462e468d98ba248a343c5690d0e0edc01e89208d0f128c3449107029519fe04393628ce31b9c39583d28883097c38b9185221e23f43c5824a86c3033c05440db813222ac0e1817d08820d82029c0390542014c06d466d8b1224b2330cc571ded191e48f8de11b8e117c7ba463f8bbe14ea2b2c7390ffd15062fa896e837318c407b8577037113763b287810ef9106e00789ba87d344f43df43df835a41d4307868687a318fc42f4393883624ca0c4c4a303110a763ca878d26490a6e2e185c1261d09ce33a948284871c144128e3e808b2a84a14804483d7005c67d906483cb0af41c94181801e096412a836920d901de0078077071e19b40f5407783d601dc7db948d04860a7401e87a707de07941d6800f01b653ec0918205044e14fc7348e6b0bb2103c14d40db802e42b4043817d03021244015890b0472036a121c29d007a1e9c1f7827303d607941d6800f1dae3c742a282050caa492c7db87ef1e4e1c8c7ec840f25c6480c7108e7311da2bf412142c59fb61cca14ec3b904e607aca46850b1e7509ce0f581e5075a0edc1dc803d04e61e9c1f78f351e6e14fc6148f171dee52347db82051e663c84406829ba1660f443f94273876e00f4007838f23a6075a0f5c1e5076e0ee416285571fee0ee41db83ad03ca0b140f5855705360a748878272853b00f41dc81e503d60edc162829d075a00242ab829b230a0f7c0c5864687bf155c14d8fd1002e1984152937f08761a741ef86d4858b0abc26e429d8aae22c414dccaf0c5107ae1dc83ad03ca00241db81eb007a1a242ab9075297a50f47db8411017a005c3238079292624a4a0e4273890e105a0f5c3b7077207948f9868883cb0794a43830b290e0ee463b41e580f207ac0f283b9007a04dc1568557053609cc23f84af0db60482139c2fb04aa04dc15685c30db647bc3129231117a5054139856504410a6e14d81e483d707941798281076e0ee401e8017053a0a7c0048079058a1eac0f58f291e6a3ce406b854123b20e4ca0341eb875a00f400781e505e601e41629505114607ac890863a83d707ac0f2439380f204f40f6823d0e9e149c26d42c5802e1f0407585650055079609b812b075a0edc1c985570d1a32640f286e514b107961c983ad0c52003c1dc81e5058a26ea1c9c079026e0eb41db800f077200f41c986ff0ce203dca0a8b3507d21ec433f46ffa932218408e86e583aa067a33fc1d70812474a1f4c18b08b20fa458987b1008e075a1f4c017293232d412088a503a10e4e372867f293226e44dd8381071e11641c9933507d119fe12087ab18ba10ba338c9b907020e3c7fb84588c9f521c9414647801e2654848842e89bb193c34484dc863f0f6418f446585321ac42328b268c83050c399462f8ce21b148f7460d80120a44749420b801e19b206ec87504060b5c42b860d042208dc276933701ba082c612460d840621d416b88570006084411b8c8d04aa415492f45fd931e271c4da93130c19149e03c807b02c90e861b4825e86db18a49898536858b44842164277801e0802094c86b0e0d03462b581cf0c821eb204ac0411fa20ed41d484bf0252003c0a18095095a03440d490a72222145c28f8521205e104c926827681a30344020800f23a612fc333819b038e0d5a13bc9a9099e3402068c00f025212fc0208fd123ce034428f865f04ee0604156882124a109de0d3836d02fa1d441564129897e01041db8fd126f2034625680950082479c2908527097e03441d085fd025204ec74e412982fa09dc09d82c50cfe04a441345fd961653ea1d0d0f705dd034604a91e70a4240bc25684bf11fa1bfc36790a70a4e148c1da804107520e84068818710ca018c06e85fc81a31b3c06891d30bfb2954a7d43a191fa429ca4c862f01a2474c491941522a20e8218cc3191f4211946eb45fb8502191c47444ad812a3fdc290902f00823f441da83a909f6079499a8411056b003c49140cd9ab2103c6aa4095801e025402080cd035212b2066c201012a3fe425f862d076a1bfc92b9415124502aea6b87ae812b02ac0af83b500820ea48f385230a4e025410080a710421cc489b8083282a313415a409582be03340688095056a31b455d85fa815701049d080a901564d4c66780cd01a2021449487310bfa0ad241ec2271d090a5e14a82970a6d20ee0628258903726044e4881a8f93003c3e448399b12089c6f347c9876a0ee400b855523ce1f240208fe526c6497c03a808305f60bcc9c283568f93041c3e448378c0a3e9a100c041040120b65ce914c903f04247f2873c903b14dc1ea86f0903726c44ef82df139915a61dc85688f6b36941158d9c8be30eb42f843d18b321ed43fd83d109a216ca29cc00f046e14e2408c49f11f120260e38b1a871b0e3428148018cc6167c29d47cd80ea0ed406047918d861b140d6477d82a6083c44145f1875201d22a4c0fd0a9112860e58301094217c233cd2d514e915ce0cb94088887328424d8495176909161228e151e010e5e6fc81fb1d310a9e153909b1a96) (ReplayFast.packedGroup 6 0x3eb400b881d1bc2108404881e51c9d049601d82d7001e14dc4c381251f66081435f87550e4a13941db83b11eea3e1c8fb84df0ba22c32092c079130e14dc1d983bb07723eb432380b31eea530c66186f1272607dc06984211f46393c30081ab211900ee0228131024a00ec00785050145023600b812b028604dc09e807900f63eb429b808d1eea191c40e8ba108421e6c39180911f660ecc7c38505112e00ac0758fa2812304dc0fd918f052a5392046cfad001e0eb41dc8f871f6614840fd808d0fde14f42bf408d8e463f34955901325c6225c8db840d08da3e547d1822d012202340d344e589ca1a2401045218a9634c228bca430d6a1bda289c67502421eca287c49f0875042e2f0867b218d037e06f8045021512760228b1a86e71c4c30f863c84f3218c345410d8a8a04320cdc0452345061e0e3815f008a061a099c4e92929040e31b89050b1e162400780170bbe17841b9866d158614b40d883870a021d3413c886b0cbe0a040998103021104ce27d83ef03360842093c00f0266049c3134135802e04d21e1c00f002e20c403c824d08650ba62c98582858301140c541a3812a0f02055c229015653ea0cdc26d0d0607e48fb417d8abe1584718410585e6003c0c584091ff247cc156922d1972334a009c013031600440e1825310fa005c11882af054a036c5d384fa8027062c00881c310fa003c75784f904aa097c3cc819b23a6170c38a812b23121c34152401180f6052c17d8969038651ec83791470026004443e800f008220bc0be801704aa097c1ab81052662085c33683c6820b08840829231055905f612a825f06ae170c17387150442127430c89ce82e312648c190cd0dd5004600b8010820f011400784410e2a2144a79918511fa0ba41ab41058e9a14c45e640ff8bee1d32022c7f1038603fc082817d034e1a3c28981070a8614cc083800f06d2070c0228301026e04ec07f8105002e068c347887f030a145c66c910f00021d1431c83c2808b14cc1b482f5060204dc09d810701fe04140e185210d1e068c2bc855b008a143c27882c102e101168ed81d704da084402281f9199901168ed821104da18a40fc80448a6703fc08282550d1e148608385428a27136412a43e387c613ea272d1a512963bda26ec3fd295512b62f581cb0a12490224ec7150e590e0e173800301520e0c922869f233a2a3c38a8017080e1b6c1c5830504aa085c3554489881212b2161c5c1098106be36f81ae84df0684161419b801e066a072c6dd01c9086e28f826e834b068c0d2408b8116086a225c037089511c62ef84e4848f068c123408f8346023a0ccc1a3033101f60d4807c803f007400f429b80060a6a0fec5f903f90e9600b85ee85c30ed4170439f86e625f21ccc4f5073d05ee0bd81a6868752144f5433f92fe1c32189c7670ef1066e0cd849c81cb1ba407243058aa60e9210ac1170429043e087919884df14ac5db42638e1e109a123c1970e69023e0cb808e8333065c390407d833201f2122c6951979090e122820f08ce0942107c7b5040a07dc6c140b7839e14ac05b81f2821b08148bb86be816f14c42fb8a46816318a41378624813b1d34156402180422abc2f8824300060c1455e402184c62b841078a1b09122b7400189b1069624f41278a6f0162008454f92f309ba1d0a010c1cb013a122456e80031362107c563824f0b820084a4f8fdd28b2068ca59402189122b741318ae1041e286c00189b1083e2b1c38e8423157a093c53785c106961c0c49e88a112f62b6c0aa8bbf235a00843a187cf016e4e54351851308e22b5a05bc5c120da19b43538a00813b122456e80031362107c56385c10e3a0dcc12788a128b2043405b8c27293e091c290836b20da2a3404e410d841e122456e800304c62b8450d89b1083e2b1c2e09459210205d41278a6f06961c0c49e927d15b605548d68021092604340a34243841e098c49e8ae11436090c3438ada84c717c400189b104c6000c4d886d50626093c537871520da17041078a1b114233ec2c781ad15e62b6c0f5859d153e2364338861b074a14cc1ec8a8d03610c4e1078a1b155e09541cc913115b5083e450820f06262b7400189b10846107c55e8ac722c6170419f8ae109f21c5436d8255230233ec1c3858f0c910cfe1898add000626c42118abd041e0cfc5574313841e0c4a182c4231361083e007830515ba083c82a433f959e13843668342841f000c4d8820f04c7108c55e420f84c6083c12a82d7155e000c4d88acf067e067ca1986d5883e2b1a19fd2d5083e132c2668ac7225a2b6a131c20f04aa170c5578a9f064e2b3c1a18ae10e2a0cfc2668adb10f62204169913e841f083c127800313620bec17a8acf110a2b6c26686d4841f093c38e82fb05ea2a7c0658a9304c60cb4537820f000626c420f8ac70b8248142ae8e528dab093c19f8ae1037e2b3c45082fb05ea032c9898885068e2b6c3488b31033e107c36a433f8e2a13e48c0833f155e093c8328a9b29f50d0e56784e106851b562f98ac68d9b0cfc1a08ae0867f0d0c38a88a119f61b3427c833f14350d0e1a190b48c930124334864908290d0e00189b1083e2b1c45085f3033d090e0aa8711000626c40df8343048642d45cb845f159d1a1e00189b10d0e2b841a190b5083e2b1c2e083d708220e740cf468789e61a748ce45f195ba)) (q (ReplayFast.packedGroup 6 0x1ae00784bc80171c6c13c40058e82001401a923d001611740358ea104563afa035c06b0e8200142338035247a002c21080f308a208bc3ae80ef011a0eec1bf93f11272050c1cb83cf195a380a046c3bb01a602342fa921f087a01f423e80c91d8632b40a18802819312cc25a813f028617ac12482d10a3e18ba046c3bb1d6a32b40a18e9480d71d040028467006a48f4005842101e6034c228845d045e1d7439b806b011a3ac468d80c90216432475a410b839e0f342a986750ad6174475b906107fa1e7c08585df0c7e1fec16385970899032668d88cf1bf9023639b875d006a1d0491e822f000a117422880f301a6002c233842100d617d490f843d293612cc046847d0192047416e41d3802e19b2064c741000a00d407980d308ce48f400584210eba117439b822f08a201ac2fa949b087a12cc046847b243e11f4064837f0781032619d8272811b347449c90c9040607e475e8ef71bfe154c2b58677206a18ac10e8a4880d73aec68f8eb30bea487c21e847d2192233c7618e0104e6154c33a90c70d3a1962005c0350e8203cc069800508a208bc3ae80ef001601ac06481d3054e0cac33981fd127217dc90f843d08fa1a7404684bb067719d42a98659218d0cae2fb8273065612ec49c432b853e48e2153c1d300d6002c3a0822f0eba0a9c2a98d0112710a9e3a0800b019203bc3ae8005045e114403581d306b6143c0fec37f1aba11cc101893883a7032428780c900d6002c2fb80350e8203cc069800508a21d7407781fd0f524d9413f82a71272074c36f86e70cd60cac42b821d04fb08ac13e432b8dde0f34139824f07050a9e1bf82a71a0624e20fec37f03fa0a9c16ecb1712710a9e1e6855306b603020fec5f705920af40e9c93903a634b4656811d1abd074e86482031dde04761e682730d860e1a064c06b001600d43a080f301a60014228845d0eba03bc1bf80c9054e24e410181f91dee19cc71b40c980d6002c01a874101e6034c002822f0eba1174064893900ea0a7c37c88910aa61bb2064cd651272080c0fc8ef71c7a023614f86f880d7002c01a874101e6034c002845d045e1d74077806b011a0324799822b1f4903260e9803901920154015808703ad0326067921f0bee24e406483b3023a2ce414f87c1166a121c15081fd0cf9032606787ed0d7a314c25e408d8a1e01ae3a0800508a211743ae80ef00d602341dd81431de232b47cf408d86fe1b02035c22b1e5208ac1dd81431d9e32b4796400b8e82001423380ef06fe002c046806b045642e2035c50f05b9002e3ae8741000a0b7401a80f300161144233822f0e6e03bc1bf8939065601ac6b182031de501ae2338939006a03bc1bf860108764dfc03e847d067624fc69a84b327ce43240358f0101920e1c12c82370b223c0a19dc9390aa232b41e782031aea35c468384b3096a0e1c6bb82271a2e24047ed432b8a1e0a3c59082bd210a08dc41e8fa285bb0dfc077846708ba191c1158f3885ab033c150422f88c60012106c00f07661a320abc405082104ce022880880530114856402786162b340148ad9099a003c4d781bf290e0084405849b0fb6203c0138adf2a423abc16b82f51502196c5484027959a009c50c802915b2133400789af037e521c010880b0fb2201416a86ad0d221814a1f887910de1f9419a841f15022a7456282fb0a0e105426c4029801e009c50c815f033613d44d34027959a003c4d781b7004e2b5419d8021092e083454e84e310161f6481f8157026600a4540420d86760084566820d15021824078802715aa125c00789af036e05b416a84e310164b9c0b887db155a0b743e18a9108d60cac214842b045e2b62106c02715aa2b3400789af02da1fe456f909f15b213ac10694888677009c56a8acd092a521c8758aac845f05a435484c522b2083628183d7298d00a656f8eaf1eb62ab2013c00f135e06dc56684e3004e2b7c0148a810a7a083401082d51016182497387db155a203c38b81cb06560dac54882d72451083629e80291502128456684e3155a0cec85a4029804e2b7c56680290936008417f83728053009c56f8eaf155a43ac566402786922a0429e85c50fc21e5c01382d705f60d345564027801e26bc1a4853d036e17143ec903f02662a745408acd26122a440138429091a008493a92c303960dac36f9070804f4c2454885c50fae1f3c3b287db0f862b34271800f135e06dc9ca8ad902d200a40e594870a12008493e80af0a6e181431a820d04721b64234846b105229b4013803509ba08ba014cacd09c600a4556453d959a0464007849b0a790d2608c800f069214f6010906717890d2656680f10692138c00789af036e202c3ec903f02f114de057927d041a08e41198a6c817b011405e4533956a0bac5d7452d95820bac5e144fb93f2277417589aa89cb054ca6e4343a4b60d0c27d43cd8aa6010c1e6851289bf1974866880a897b1d24840446d808a523a206c04511c90afe00782258c76228a10ac49b092a29720f2cbcd03ad01a690f80688263128c03a807b0262164c251864f00e904c62518075057e30cc03c8125002e52f439e80230f6e4202092d1050979024610a91cc811b04947818143026e3eb404883b91eea023440e8e4f11a21082048c1251e0601e40488f75011a393c9318e91044a01da048cfb3024a3c0c09b85370286) (q (ReplayFast.packedGroup 6 0x180c2bb80e102b6277c0a984231705054e00085770c06154c02182d70cee07f4151861b002e19b42c482f30512192c070815b14822d8c0a98b950382077426584f323e62e6c34b8a350329056e00780010aee180c2a982d70cee07f4151861b002e19b42c482f30512192c070863103ba132c0ad84fd0be61e1445341958012065437a8f36832b089c4e2415b802e13cc0ad88ea81c30a2431881dd001e005c07084f302b606540e081b882b70f8454640e18c62132c007801709fa17cc07081bd0372442c3ca902b21da1e343888bcf2296107c5278b6f02b6111c99241b987461dbc91a40e1a5aa086c0dc899701c2263210dc32913f227544ff8009224a111c14e41fd8cee162400b91a7023907d633b810e83d714c41ec8a8c821f154c0909231023a165205fc6f30011022e31a86331695010e00780430cea154c1da810f23de022c20584f909e6042421e408b876a02fc00780170cea154c08791ef075e021c2fa85a7215e19b42b3808a821f0ebc1da80bf0086043c1e6840b008f011c478410f8b12005c08785310239043e2c483b5017e0eec0078017008619d42a9866d0fea42bc205810f0c4a0a2427c821d215a07ac3e640bf875e003c02186750aa607d41e687b30a26159c2058089017d07d600b86750b12177c2f0811d0df6077433a85df0bc21bec02180170b12047434d84070b5107b62968b8683d705047ef8810817f005c045885d070d022e9998c2504b2097c890835507d9010e1d78017017e022c0f581ed0a0613f436186c5096210641c5853b089e170402141ed817e07b433a92310242005c08e83cc83db0ebc05f808b22420954a8b8001079907ae1d7808b224251da045c0bf03d60f3405f85530cea0d0c00780a90d861b141c580170cea05fc1738115030a177c08e87450b520a94045852e83d712fc82480bf079a162400b867509ee07aa05fc0bf0a26162405f80170cea07aa05fc0bf002e21748ce40bf801e02fc00783af04ba448449140bf8e2e005c1d787b31246086c05f875883d748c408e41dda30a0a220e7cd33045634920dbc51906050276178809c81eb03d45c9800f10d1063608c906681eb003c4fb84230192063452b80f509f207b207ac18d14ae073c59181b7001e27dc217948717c6108c06481bf17ca03d427a8bdd0d221e1c1a38b3109322f64203947e839f011400789f70846073c06440f597ca06dc0c68a57008a003c4fb948717c6108c064880916e60cd407a8b23039f0bec0e740f597ca1a4c00789f7037e49dc07a8b3116a6124c33241b7831a295c00789f70846032426581ed17ca13445ee815f82be066a0c6c18d09d2134c5f281eb17b906360db948717c607f40c641b786960d140fa8be4831b003c4fb92f316e6108c064842f036e2ca45df818d02a22f7435481dd07ae2f6426486330dd6126487141fda07e1f643a187cf001e27dc0db8423085e0324a438be3281e1bac2498bd9073a46440ee947f085230545ee41f59d5e2c8a0eec00f03b907b600b81c3008a10b4050819b0ff205644328b1b16e62c8c19688fd001e097c22095170e2e08fc0f38c610bf619cc2d58b5283d7003c4fb84230192003c0f583d7085d07ae27992650d3a003c4fb841f17822bb4581854111010776576842e839f003c04c80a1002e320c3098079086620ec21741a3808a42620c7c32500ed049e022812682cb0594190418188de48ea0a3c6ad06d904762f0863e8217068c1e240c981922dfc007810b049e2fa2085c0c916fe072c216871d00020daa064c0c9001e14cc1ae83930216051c96a410b801e0e4c08580c9175e27940de8533246a1e4c3e5835d0a161ae444d81c302be0954a199121018a2ea41ca91c5034d042e007835d04be042c5a280c9175e003c4f281bd0a6648d43c9880f07260d7408e8147888604d6a198254823b17043a5818e821703245d7800f13ca06f429992350f26203c3858425175a042c24f8ba9072618cc2e082e10db5042e00783930e2a2ebc4f281bd246a1e4c40789432816110c5d492d51496132c3018cfb0d8d03261ae800f0192040e00783928193205c12f40ab808a25a2049c41504a9023611e87d108ad018e61d85e28003093c38e82fb05ea0c04007808d000202a4410922d008a25a40f6809300c6177c39788410ca602cca4c8afb1612108c4de4063801e0c040468001015201144b4824f05ea20840f680930e3a072c0ce83c7025e1a9403181eb0155024e04a91e90082474c0fa40638a3a06c42ee4001811a093c38e82fb05ea0c040e582d7001e0004093925f00c60674a0a85e305b616fc9b1876d025e1412031c00f24be07b408485770bbe1cbc42089052932032c0498063076a0eac20481572392194c1b28b1280c7003c08488412932032c00b80630be6194c3d8828f057628945938b1f15d622bc36986af03b9018e007925f19b2174c131810a800301140468969049e1c7417d82f50602072c16b800f002e320c28280a1028e000403185e3076a0b4c8428103120a52640658093019213d4203870729ea042e1478b128193011400b819b11fa05644c540638bbe17044b383c1026a122447e806280031c741d7819d0bc630842de800102fe057ca6c826a811b093c0078017026e04ac03c807b028601ac21982650f32062c015824d080e0a6c0c083b30821) (ReplayFast.packedGroup 6 0x3cec043837f08c60e143cd8fcd0122102c83f80e70f52070c08440e7a36e3c6c158827503c2015c0258d42812348b48da93651a860ac4582408d8ae2498a02dc85727b23d041f2803d846e07bc0b5402b85423b5400982c51171008e00b80391fca0592009c729007a00ac1f78013076e0922009c01300f2005c03d8865007a070c02284870fa2318409140138006005c03d804500b61c5400984870f6e008c0438362802700f401580450026124c1db83bb25662a943b984cb11d219e202dc03d00560fbc02d83b70776308a02dc03d0056005c3db80e7077231d201ec0b9002600f40ae808d0122415402d40918386011408b83cb104e1f4436f8a3d0bc5023601e81c302ba004c048824f00b607a40464091812247348a282c904aa50540d6403d8386004c001803d03fa02448a191450a56083418a41fd807a01540098017049e016c03d81fc807b1eec0e180450026093c02d8117104e052436f83bb227d00ae009802b007a02e4394805a8173128c3fb403d80f601e4022801708aa28f4a0a80f7035a209c11e8254805700f4001801700f201ec05c802b0f6e3bdc3fb802305860892015c079002e01ec432804500260eec2f5808300560a6c36d92b311d201e400b807b10ca17ac1dd808300560a6c2f1871d04aa124c022816d04c900f601e80450f6a000c00b80391042029c043808310ca17ac77b89db08ba0322109cb8f083e27820eecb1d083e271a05cc49f01710146001805117d902e6022807903b9004e174822f20aa0a040b68003002e011403c807b10ca097c13483ef01ee0954413801306ae3194243849304aa000c132881b083e084c05c82e305d62d02009c07b00f2219411c85eb0025099677b87b5076e17ac11c826513b509a603d80030386004c096866684cb316400287a5295d097e1dd80128493000c07391b480270114009422f802e015482a8255047a08bc096807b086508be00b805520aa0c5c009421d86d20bec17a8840843700e4043801704721d3c470817f232d00c60188074842b005c494913724bd08364f9906c8413011421f41fd847a11520fcc025120907d62c984a883e309bc13481a6835b045c000824f0e3a37640d6416f8d2605ba0f6c0c518ca06643e841dd890e0cba0dccac1083e26aa0d7c0170bfe0afa0adc60d051a0a543da414d860231da094c14d02b651a409441a58a9e14820cad02520dd04a61ba812882b71b840a68129001e0c0460f414d8a5204a62b484a3297a51a417b40e58dc60022030c5e1070e163c094404f819a013c6c283bf02b6081c0ca837906a201842ba904b1f8e23dc646865f034a0e1c62380e505e628a40c1814c834b06bc2ba865f03e2018447b837906a206b407283670615056e0dc8d5119c2117c6a640cd809e050c1bc8d85095e015447b80cd0aea197c0ad81af034a1d3a0d7c00f0741056e2ba865f08fe015447b84af06f2311c3a781a50e2a061451440cd809e050c066815a832b2fc41ea8f72823b0de414082410239033600780cd07aa0ecc721856b228a234423f81af023a0652066caf711a204741d98af7019a06be1a880550ad623dc8829145091e16042f0871e819b003c0668d7d0ad6451423f8195a24226ea066ce2f1ed601542b588f7220a11fc24782f90f61013e02780cd03da050c0fc8d4f03f208ac69b40cd809e076c0d7404f87aa07ec0fc81db032a077401b837703f2076c06681ed02861a041478611009d03362ef85e1019a07b6323822b1451033601b837703f2076c0a1828f0916013e1d780cd08ce33bc6758ce307fa41842b1804f11ae1e6c20787230d663392066c0371aaa35dc6b88563009e0ff483088d70f36033439186b2832b076c0ca41dd97e2050c1cd8c9283730f5459f41af848619841dd87b8832b1ed423382430cc24f9c1dd8d34830b1bdc0ae80c680a7033c029416b810e30fc12a816b06d206b2031c71d00c5056e0a183bc82a720ac3c9880f061104963ad9080823b33541ea88148203061415240e781120fc2068c041014d02e65a682df171902b627d841f03d9009601280e10ad1009601280b901a23abc3bd40258172009400780e1008604740928101015a039c12f40ad802e186c07080430aa615ac86380ad0c2a08dc03a8a4900f21592092c0b90ef6047605c80d0821f350470e86fd1e79034600b810e81730384021858b0b2619bc331800f04b204c411d83de804b005c07080430aa6052c03c83b9004a162c2c9866f0cc602f410680b9024a1c0421a880104121f8c20540b9808603840a580250b2608342c5807b076601e4243800f002e27c40e581490c0e044c65980b908e204c421640b98c1e0dc2012c04301c2052c03d8079001e005c2a9810f01a2047405c85e10bbe162423782d31d5e00943db8fe48173003c00b810f197602e208ec0e10086052c03c80d1001e005c08784870aa6047499980b9049616c208ec0e10086052c03c80d1002e043c24385df05a6092c757825481a3005c08780e10aa615ac86393850e020344646811d27fe0a240d782a481c319dc070800f0c22294c8cc4107842a22b2070c0e1002e07d2070c1fd05e60a8c00080170086214c07081c30da2095408384f9060a00443cc85c7106103860fe801710a600041c186770b1207f430d82f3001e005c33682890c960a8c00082d70aa6)))) (q (q (ReplayFast.packedGroup 6 0x392197c2390cf90cb62fc838686573f1c085432981521fe218fc71f0bc905161428d8e801f003c0a24017802e227a073c00f01cd034600780d08047003c01141dd801e0772109c00f0425018600b8060842b003c10a41b9801e06e218bc017181907ae00b81ea815b003c056400b802e002a18ac00f195504c6007813081b7005c06d4309802e0c7a182c00f0cfd0bbe00785fc85d7005c29342e9801e207a165c00f0595029600780a485cf005c2a442e3801e3362170c01711c10456007811485bf003c8a542dd802e1eda169c01708650b4600b835e8033005c00c42cf802e184a164c00f26c50b1e00b8398858b005c19842bb801e1212126c00f04990ade0078cda854f003c4d042a3801e2942150c00f16250a7600b8c628537003c5134293801e2272145c01719450a2600789b88507003c551427b801e322a13cc0170c890426007810884eb003c3134273802e320a137c00f104109ae00b835884d3003c4a04071802e01c2133c00f13510996007925e84bf003c453425d801e256a12dc00f181109660078c068493003c4ca422f801e10ba112c00f134d087e00b88ba8437005c303420d801e0e02100c017104507f600b892a83e3005c49841ef801e2f120f4c00f11e50786007890883bf003c48641d9802e201a0dac017103106b600b886a82cf005c0b34199802e21920c1c00f245903f600b80fc8237005c08d417f802e20c2053c00f014d028e00780a282f7003c4de416b801e26d20a9c00f138d049600789b6823f003c4df40f9801e269206ec00f13a5035e00789d481ab003c4eb40c9801e26ca05dc00f13f5024600789d080ff003c451407d801e270a031c00f1335017e007899080bb003c4ce4059801e280a01bc00f133100ce00789c08053000c1038006801b2f342d0878280072fec0018577005234dc01b8d4507fa00cc69280e11a8e00346a08461059e1ac43d082270ffa343445f8d1900be002414c85470a2a146c2f385e90802176c2ea850b0fd5003600180291a6e35141fe80331a4a03846a38551006e0dbc02e84071a762e8c043805902a61f5467b879b0f4a3f643a0875d024e002414c889500c6346407c800d01ae513c13d8d3c80c71da406a828b0bda077c133405d800600a469b8d4507fa00cc69280e11a8e032402cc45b08ce024469f40338006047c06e8029131234da014c003008235145d18087004a351c3e4800f23a6102406c8d41081a119400440038422017401980f700c6000c0038d450bb2151402091d3187e19fc054820100520fbc204946902da34ec0048d410b3201649ec823702d501660da8d470aae47bc69e872705020a1c3a98d188067018c0018007042201746a285d90082021c8e9867f040200a40a983ef081234ec00488fd27b233dc6a08599006606d403f8d4700b22f3429886210a6a0a048c3405980b2161a031c0071a8a176442b8027042201746928d4500ea021c24480631a820c8c17781248007000c0038d450bb202ec0a9807c8177000c42b802680bb351469b80370422001c2ec805d07fa418467b87a50f3a1e7c11b875d0e4a1fec613859701761ab40a988571a4a31bc9d887710c9a0a049048d4682cb0a1c0044153807a2e8a0a2c23703de0974178836706d2168c2b781f0824b0024148803301ba4ec43aa8725056e34dc00390b31a720ea42858d3e823f00946a340a983f202a2073c1b92296229c26a8be68153047c00180e7002e33ec054840924be1c54836913f0db60b6c66c85bf007224242568c74823f039c27c811f0d7a004a08fc11f00021c5412a81f9227d047e07384f92a2e01d412a80950b86030411e867d294a1b6a073d10f01ce1b3a08bc0010605039e01286da81a31c2c0a9882b0f26203c8c189cb083e2d2a067c1170026068a04dc835081501f69ec802680b701148544059a2360454367405383a213fc680405189020e9a017c0cf024900ae007899e800f3d04003802f007201dc787800f07fa0f948e98fe500a60024073802b1e861144231845d1e5a3cec79a85f509ea060c0bf862d00fa4dfc11c817a800f014401780771e1e154400784bd0d7a0c2c7a08259007605b41f781c707ca001c11c800901ce050c7a18f350136117435d8ea480a300bc01c8077001e3d041f2808723a63f94031801304360952017cf4100b24f64028802f001e09641008bfc80b300bc0078fdb07c900be7a0802f00a33c3c1fe805b00b100be7a080d11a8600bc0038051046e1bf470f40d187ca3d02028c00f028a19fa017cf410a9617446a1802f001e047c02d83e50cfe001c61f808704020764a3480d11e4a1d5c20485990ff63cec2d986b1071e01447a1411f84020fd2073c00901ce3fec3d2875d0a9a00d414c805b03b1039e0048ffb0f4a1d04233800f1e820a641f294650541016602c91f6812312e4004405987ca001e0438281012200fc0938ed505060a4c7528f4309220664003811f120242b4328811521ee01641e8920881230a040048bab05220a640cc8ed51e8617dc04891bd120102461488ed505323d0c0ea8281012243dc31091a6812330fc043809b06ce0244276821f04b6166c36d92088123026c0938009010e152c11682371c3e02448f981831e1e042484083fd26ca4a646a1856d01cd024604d80871e760ffc0488f0f26c6155c08a92908123) (ReplayFast.packedGroup 6 0x7a4089841f093e022c64082a3061e084a03fc061282a007c0268001015209cc085802900e709c420f81de80c3505400f804d007a0bcc17f800105ae02a401081b900e609cc00880ab0c06126c085882d00c2034407c4073803e06e4026803d05e60bfc00082d70152129c03980210206126c85a4073809a000405488ee807b02c4026803d003e0004067830305625054097813b00fe02a42e8810b018e00240018007005215140d98021054e323c039410b8a2215f201ec04d000202a437b80a9009a0004067830305625054058813b00fe17440048003000e15140d98029004200f4039ce2300e6111201ec021027600f439f831d29320562067c4a3016301fc93480b08183102428140b1809a000408c84bf01020134000811920de01fc0549415078e0e3c0208fb71fee1a1426381d106420c940048003000e3cfc22c86228103049c026407f815218a40a6804d91120134067804d00ea01140e181a3080609cc04a80c11f8e0fcc085404d809a0994182926301810136091826500ea10fc05485d1009a1c7412783e901820c140b885690752340c2538839010205f4086404d80ea10fc026801f018201d403f8025055e261c0b982a680ff01fc1e0404d84aa170c0848265097e01d421f80a900820c1413b817105d20b0c1da9415042a0ea41c7849f03a202b405884390b9e069441c804d0251020e04180a282e70b940924171881212fa094cf81044e39ea075c59b241101fe24f90f280af5264140807f048203ac02b8b0e80ff52640948ff100fd04a64748281202e2fbc03fc29700fe0bdc0b8807f8f56218403f863b084a007c07a408f816a126c47a401580aa023c2ab8573075a06ac00a84370ec204a405841718b2649a2092c125083e109457c801f160105be2da823482d32e9496a817282a303f499a816902a20bda0b4d48701fa240c34d8699058a0c2a0a8c2e70db503f6a4380fd0e2605440ff87a282a3185c30e87f505ed03f617b80fd2829053e3848170828301ec1e1411d8c824f62083c33702dd036e05080da820b011411840a5808a0292066c0010e5102de38b9032811f148c05b404d809a43e2041c045059d004602280830022070c0da801b078e021c0824083861602a402282ad0a1e0c2c00f82ff05e6006c16b8083019a040c590821309c21224047410380422a1c07c934d15610336066810309260b5c96a408f808a0ab4a79808f29f5040e0418045055a143c185801f05fe006c16b81c309960c6424e85cf040e00844168060819b124c16b92d5099620cc1494083808a0ab4185801f003650540dc82ff05be097c2878261025e0bcc00d82d70386095404181db1f8e08dc11e83c122a2038c33e852f04ee1a84a7d8151052606f491a87930f1e1ddc3c0939d16aa2cec1a091ba81074f641148341064e0c8c2be8b7480c31b5c564401b861617842ef858f0b120114030896900360bcc27380e1055a18640e98ac3036214040838183008e451a030c01b05e60384022816d028601e403d812b07720b4c185801f0106093411c80b30502321434187dd017d006e07080450036050c1d983b90616007c030813503aa06e2030c2d7023a0334153401b838601144b4830b0b12163c2ef85e104aa006c03084270e0e194c24586e704720e940c1401b808a139c00d830b0206007c1da849301c20b5c22484cb008e099c0ea8ab308460ada081c01f008e040a09ac2a1003e083208cc0450035044e0e481d6821f09cc33e410783860114179870d055902f613584fe817302e405e40e787624482018c0c70011007e0738031003e046424f813522520c1c0008a3c806317040fc86da803f039c40b85c1003e044c01880f7282a0674083814b0fbe421ca3794790752030439d8cbf03860e340a5840303e6455419085170a1e001c00484c503a23b4c79e8f0d1e5621b429f845107ce0df2083c031033a044c083812f04aa19a4062852f02820a041798fc7009215f40b4838d03a23404477810e8283041c018819d04aa03142978669028250542e085e30226039c40b92b3060606140a787bd057a0c7400380032932032c103815994e62a1453d817714e9053e0f6841c820f00c408980e7078e451c13b946e8063041c08980e7102e00c416b800101c205648a3908728de0eac0598175071a0fec1a8814f05520f5c08481d108723d946ee8f9703aa4e4a0acc113006200041d782aa8227062c03d85c1003e00040ac812b033d041e2e0801f020e01ec0bf84c10226062c000819b033f0cf4169419b8b820564083418b8b82004c0ac417f820e17043e341078926039c8a3946f04ee205c24980e7228e51bc1e4814b00020b5c2e083c701c2067c02787e702ea041c47a84bf16be05fc5df9153226905fe5eb8bde82eb006c2368011031605fc1ed83e282b3516485d40e7808a05d2023c5df0bc2010c482849f025e05041048001076a0ebc2c7858902861a0416b85770926011c0d683870c6205642988ef507ba4bb418483a52912132c19180e71486098c07241598b1e074c0f886190605011e2ef85e1120a0004383832f081614140ac81d1008e53ea0acc40b0336028447e82e102b206643218255008e182c0f381b6865f02cc2ef85e1120a0fbc2c7858909fe05b40508255065e255c10880bf0d0619f43e9868f0f4a034c002837b0672)) (q (ReplayFast.packedGroup 6 0x3ca904049822a446a007c69f20ca006c38b86c9004a003c8f9826500d6105416d40338fb61f2c8ab83950826104405786e90221007e009801b018200cc03981bf0126448420a9433003e0e5403894870196044c04d804d0106548408682d705ea134c0a783f90091026e03981bf08ea10ac07a4099a90e004a049d131020500d601a81ce806710940bd8093019600cc0a881528067026401980930196040c06083d70136419c0d4912a8137040c04c803301820f5c04d948902d5026e04c80330206030489884e10326032204cc0930196129426b80c1031a047c24a909f021a02e407482d706020be40b44093884a040c326817b0936026c01984cd01460dfc1c7809302a61a449898099023e18cc21582b308d21adc3e285d91026195a04cc0c102060e740f5827926b1024e3268093018205ec08687e90fae1f3c05083c901f9024e06081030132020c04940a3884a028c05b80c30106054a061c0c3014610940bd864d008a051a061c0b7014610940bd809b00661334081864d080e020c31481530b5a246a05bc0fd0181028e212817b013600cc266849b01f2030408687e903761f6c3eb87cb0eca1f3c05083c9082a03242dc947f023e18cc21588c508ee0e540c8841102de2e6411940a182aa1334060907b0956047c214839d2a09026e212817b09360304081864d07ae026c20584f509e60bbca3f94888137030408183d70186172424d864d06fe0e441c78167058e08041458761021a132c21481530fd24c4c3ed87c308d1026698884f9038a1a640419187081501be0f1804b00dd025605f868308c653ea01ac0170072048c04382dd0d09005e04a8039025a1d7c1f78143076e0eec04c825127e204e410794af0f4a1d0401a83b10036448400984a3027e141405880170146090c069816d2a2e18a414080f28133006c11e805500f604b42f582d303c1025605580e70035020e0098717016e020c0e283d301120faa041c013016e071c0079065221e020c13b80a1008a026c51d829c810702dc38b822280530ea41db8029002654840414029802602541da838f075202641db8369015600a417d8095081203041a380d101b2443c0c04099880a10240ab8cb32242104c37082c904aa23f40938bc6810704a41da8095016210240418099024212ec05540838082020a094d1210035049617d8012824302f427780d081fb105400d400f880e1b140079033097d003e19480fd234e40ba000c001001d03d600080f4804f000401340978002025a08dc0010629046600082ba822f00043f24113800211e2086c0010535042e0008b6c8207000414440f980020a0a07bc00104f503760008bea81a3000412e40cf8002096a066c00104b1031e00082b48183000420d40bd8002092205ac0010c2102c6000822e815b000411240ab800207ba054c001184902760008b8a811f0004941408b80020372040c001146501f60008b7880ef00045bb4073800201f2031c00100c501c60008b2a80b3000402c406180022cf2026c001166d011e0008a6280630004530402f80022d9a011c00116f5007e0008b2e80370004216401380020c2a008d4b50e2e0bd42ae4001802200e4054801f00021c640fa85930bc603dc2df85bd00f2062416c82e303b21d242dd874f027a04ac169801705d6058c0388747031e4dea000c0cd0022006c0008013003e00e40128685004623a41578125054e0b9409140238076004200dc0110002004c0178001003603340088079002602a4a0a802306c242ec521808900ee102a00dc01100760044000801300721a14066801f0152030416581d70d0602fc22e80ac800300c4140801b282a00443a4801f007202a403c8001026e050c095804702da0b040a0810b05a608f4191900907de10249f8807300123c2c026845d0d0501360dc87dd1c89011e0358010806302a431480110e9242ec00d8011028604dc0008057003e0a9c03c80390e92045c08d94150152050408582d30062031c11e8007280e2fcc9fc401b80221d24000801b2175007630c809c80230184008804d0116011c055808b0022023c2c4858f003e02a41df808120de451c00e87750162102c18b808918d24a6c3b540b1880e02f200ec08f0156004400f80a9016213fc25980b5059a0074196908c816b02ac0548011011e02c427f84b3016a0efa058c08b011e0efc05580110b12163c00f840b0112087c05880b589060e1a058c265059902ae026801b0021022e026808b0021023e008804d003612fc008804d0f92006c66783b5008216242c780a90812023c0e881fd032a0802047c409009a004407083b50b261f241d581171672007c054808f026a032c0ee87b1106d023e02680110b261f2400d83b503820eac08b8b39003e15dc16b80a9011e095c1348b470c76182426f408f8812013400883b50b261f241d581171672007c15f8f328117006c25f407f863e092a030c001009900f61fa820703f633f41fb8cf88023022c03f804d00c200f417982ff000202a404780ab0162496c281852f002204844b58b148163022c030804d007a0bcc1958d008157132c35c815f099d023e0268061007a000405483c7011e0b0425f408fa3e60044060408b803e0184133407f80c200a400f826680c30184014807f00c2013401e82f305fe000416b80a90382007c47a808f016a) (q (ReplayFast.packedGroup 6 0x2d45924017824a002a00ac01b0012004c000807506ce0da417d82f5073e172c2e6812712ed00360028009162d002e00e8009801a005c00480130d7a01ac16084f90b7500260068137002e002c00f82972932539402b80090cca006c14c8227004639d2006c00b003e019401a803b051a0052005c03b024a003400583ad0231002e00b8065006a0094006802b00f601e4047801b090e15cc14081cb1d5e1424129821b022e002c010802d231e01a4360402d9ed219547b8402b811e003400d801700f6072c12982450155002e09894cb0432002a012c00d07660462011c239048e1d3a007c00f0011006600c8295186100660a28008801f0a1c6fd400d801a019401a800780260bec003400d8026005c16b80190416003c33281830019006600d803905ae005c06d86850046005c0b08313044e0062011c2d7004a00f4038401d800201d200cc789040a07dc6fa4011876a0eac2aa80130036521c89080a9035e003c0f2400d80e2506402440018026003c000849f000a005c2518eaf003e00440128019003604ec17a822d23c60d4c5d5800d0f220c3411480bf04da0844016806e801b0004757801f0022009400c813b05ea478c5d584a3093e0d4c00d822d0e2e001400b90650d32461c225800d045209b403782108023000400c8eaf0022007a00cd5210001004699a813b00225262000c49f0002005c24984a301ba007400c804701ea00ac0114019802e127c251801d01ba124c00c842501aa02ec015c33309c900660008018803b0004249801d0056033c21284e100be017401b834f0d260cd430286330bad00ae2d6834b037610940e682b90122181406b401d81ea138400e85c50fb220140158059020e022a015c5c50fb240fc0dd834b08462efc0bc92ef021600bc03e80ef00ee0f5c365803300c10076040803100c61a4c19a887880330134015400783aa007a000c001008a007c00d800f007a071c01f8043000e08e411d8087044217ec2d280ea800f0004021801f002e003c01e8005000e060c00c8229004a521c05a85b68033007c01f8117154248e4a7240078036005c108800504da00a43418001003e00f4225800f003208b401f83ef003a4fc4114838915421e6c89c8006803b007c00b8005004a521c08d80ab01a20d1c3694001802e003c01e802902da0a0417e801d004a02a405a82ad00e202cc5e682f10d0602fc13f91eb01a6060c07d83ef000100761408029002e001400e82290d0601441f791f6803b0bf400d800f007a00fc11c823b010e0884918801c80a3006c00b800f003200141148266808b0da4021403f8036020c20a80c7010613e4014840a80330014a12401585220022002c005003608f4022801306ce0da411f846f003203b400a802511ce001417a801280330a7c04f40058026003c2188045002600f402485f7007e009400a93f1001e0d743418123017e00641f782110fa61e943bf8051050200140b6810904fe0ac410182ec80a3003c94c91e302123e646224049854a056c00f403f8026003c01e804500aa521c00d95210396005c11e81490cca136ca5182a5140900660098045007e12fc137804900361d7c00c8aff018d012625f81c7007a003c3ef805b0d96010c07f8100802b004c024803d005201148f9803f029654842b98539002a0b0426181d129f50126022855700260da400d823f08de521c9f440458026006c01e800f047e08f400ec07106d20d9c00e403f807e02240228055217600e400d81c304e6066411e81a6803b17ec00e801e808b006c01f84070026101401e873b012a02c43658abe807f1cec009801b047e08f401f8369011212fc13788f700fe01241f5403f803608f4009803f28ce12fc01e800f0086071c152876301fd00fe04484bf04de09dc04c80450ab200fc009836911ee006c2cf83eb047e0b44024c4b7030d00fe04480a7007e01c2022c26f097e519c2b587010152004c32f90371f82071c20b81a7075e493403a4043aa2e00f44268072807b049c022843f007601d2007c03d0412014c028804302ba00f400b800f005214bc2dd8049003610ec11e80c501620a3c0554053893e00f2028c04302ba003c0388bc70dba01b4190400181ca08ac14b8453003e47dc147800104f9010e00d84bf007a010c93e948b2262085c2878584808700f4014801700860f0400d800f097e099402880c52866105420381cb0d9614347e38abf00a6033422485bb00d9014602880bd01a202ac1a5811d13c641c487940438036003c01e8043075e448405e80d106960024033801f01e202c2033c2fb00e1013e17d801e807b00f40ae8197034209d404290bb20dd00f601e804f178e1b740828320809f00f403a82d503963fbc190404989e208e418d403d807a01ac08482fb03960bd4093801f009252642928c3f0439012617d8093009100f6049800f038e04cc022804f05f6007c17a8369011a30fc03385fb067e043c284874f01c2477c52c858d175602b49fb8097007a15ec04e40678472006a027c2fb22a21b7400d86e9126e011409981c705ae019c062809b004a02ac0638409009e02c204dc09322a21b740e386e9126e019c007801b018a08f400f8629015603dc068834727f1024e180871b178e01d416a8131003501ce314807191d20abc00f404d884a011a024c629001f1a7c38b86c90092) (ReplayFast.packedGroup 3 0x5800700060294000800d004e004c002801d0b5e005a000c00d001200048378003002a004c1b3949923be12fa006c125003d000e005801300360fbc01e800d000a013c00a9499000603841038baa800b005417d801f0032000c2a89215000a012c007400d8022101420a800d015500761428164802f005475382951b31003e00a800f052a0c42007c015001d000e00a800900060a541428cdc802b0054004802900ea0054020801701be004c1b38009002a00a4020801705ea41bc8a381b501c6021c29240158012005400b8001002601d4a4381cb05ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33314 : (runProg 6 (evenMask 217) (s33314,get4 s33314 0) p33314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z4897,Z980,Z980⟩,⟨Z1941,Z5996,Z1941,Z1941⟩,⟨(R u113 Z2958 113),Z7328,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4186,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,(R Z5232 u84 84),Z1288,Z1288⟩,⟨Z2223,Z6480,Z2223,Z2223⟩,⟨Z3117,Z7475,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z488 76),Z4466,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1439 76),Z5539,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2398 u112 112),Z6775,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3266 63),Z7686,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u70 Z708 70),Z4704,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1729,Z5722,Z1729,Z1729⟩,⟨(R Z2671 u36 36),Z7063,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3589,(R Z7792 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1074 u86 86),Z5104,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6148,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3006,(R (R Z7351 u94 94) u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u70 Z291 70),(R Z4246 u84 84),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1324,(R Z5257 u84 84),Z1324,Z1324⟩,⟨(R u76 Z2278 76),Z6540,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3162 127),(R Z7583 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4510,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1497 u94 94),(R Z5567 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2526 113),(R Z6816 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7707 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R Z4770 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),(R Z5789 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),Z7112,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,Z7841,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4020,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u88 Z1165 88),Z5146,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2137,Z6280,Z2137,Z2137⟩,⟨(R u127 Z3056 127),(R Z7390 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4360,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R (R Z5285 u84 84) u106 106),Z1371,Z1371⟩,⟨Z2342,(R Z6624 u118 118),Z2342,Z2342⟩,⟨Z3203,Z7626,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z610 76),Z4592,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u22 Z1515 22),Z5600,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2543 49),(R Z6835 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R (R Z7730 u94 94) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4821,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5820 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2840 127),Z7132,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,Z5190,Z1235,Z1235⟩,⟨Z2153,(R Z6408 u94 94),Z2153,Z2153⟩,⟨Z3097,Z7431,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z441 65),Z4410,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R Z5312 u84 84),Z1401,Z1401⟩,⟨(R u48 Z2360 48),Z6738,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3250 127),Z7649,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4640,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,Z5660,Z1629,Z1629⟩,⟨(R u49 Z2598 49),(R Z6872 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R Z7757 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R Z938 u17 17),Z4858,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1911,(R Z5846 u106 106),Z1911,Z1911⟩,⟨(R u88 Z2903 88),(R Z7165 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3849,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R Z5060 u84 84),Z990,Z990⟩,⟨(R u70 Z1968 70),Z6016,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2981,Z7333,Z2981,Z2981⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4200 u84 84),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u18 Z1297 18),(R Z5238 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2236,(R Z6496 u94 94),Z2236,Z2236⟩,⟨Z3121,Z7483,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z499 76),Z4478,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1454,(R Z5552 u106 106),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6780,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7691 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4728,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1735 u36 36),Z5727,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2679 100),Z7078,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3595,Z7804,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1085 22),Z5113,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨(R Z3014 u106 106),Z7357,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4316,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨(R Z1337 u94 94),(R Z5262 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2316 u47 47),(R Z6564 u118 118),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3166 127),(R Z7587 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4522,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1503,Z5572,Z1503,Z1503⟩,⟨(R u113 Z2530 113),Z6820,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z7718 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),(R Z4776 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1846 100),(R Z5796 u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2750 u118 118),(R Z7118 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3644,(R Z7846 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1174,Z5164,Z1174,Z1174⟩,⟨Z2141,Z6300,Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z7394,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,Z4370,Z353,Z353⟩,⟨Z1382,(R Z5291 u84 84),Z1382,Z1382⟩,⟨Z2347,(R Z6668 u118 118),Z2347,Z2347⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7630 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u76 Z614 76),Z4604,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1519,(R Z5625 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2547 49),Z6840,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z7736,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4827,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1871,Z5825,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z7136,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3718⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4148,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1261 u17 17),(R (R Z5215 u84 84) u106 106),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2157,Z6428,Z2157,Z2157⟩,⟨Z3105,(R Z7435 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z450 65),Z4420,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1409,Z5510,Z1409,Z1409⟩,⟨(R u48 Z2364 48),Z6743,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3254 127),Z7664,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4648,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1650 88),Z5679,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2623 113),(R Z6876 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,(R Z7761 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z961,Z4874,Z961,Z961⟩,⟨Z1920,Z5854,Z1920,Z1920⟩,⟨(R u49 Z2917 49),Z7169,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1026 22),(R Z5065 u84 84),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2024 u104 104),Z6108,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2989,Z7340,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z238 65),(R Z4218 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1302 18),(R Z5244 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2241,(R Z6516 u94 94),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z7488 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4486 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5558,Z1471,Z1471⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6787,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7695 u94 94) u118 118),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4756,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1751 100),(R Z5733 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2687 100),Z7098,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3615,Z7814,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3982 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1151 u24 24),Z5133,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2095,Z6246,Z2095,Z2095⟩,⟨Z3018,Z7366,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4326,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z5267 u84 84),Z1341,Z1341⟩,⟨Z2326,Z6584,Z2326,Z2326⟩,⟨Z3194,Z7618,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z602 76),Z4534,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1507,Z5579,Z1507,Z1507⟩,⟨(R u113 Z2534 113),Z6826,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z7722 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),(R Z4782 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1853 100),(R Z5801 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u22 Z2773 22),(R Z7123 u94 94),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3661,(R Z7851 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1218 88),Z5171,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2145,Z6312,Z2145,Z2145⟩,⟨Z3086,Z7411,Z3086,Z3086⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4380,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1390,(R (R Z5297 u84 84) u106 106),Z1390,Z1390⟩,⟨(R u48 Z2351 48),(R Z6684 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7638 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5632 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6847,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3463,Z7742,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4842 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,Z5831,Z1892,Z1892⟩,⟨Z2859,Z7151,Z2859,Z2859⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4162 u106 106),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1267,(R Z5222 u84 84),Z1267,Z1267⟩,⟨Z2193,Z6448,Z2193,Z2193⟩,⟨Z3109,(R Z7441 u94 94),Z3109,Z3109⟩⟩,⟨⟨Z478,Z4436,Z478,Z478⟩,⟨Z1421,Z5529,Z1421,Z1421⟩,⟨Z2368,Z6747,Z2368,Z2368⟩,⟨(R u127 Z3258 127),(R Z7676 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4664 u106 106),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5686,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6880,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3563,(R Z7766 u118 118),Z3563,Z3563⟩⟩,⟨⟨(R Z966 u84 84),Z4882,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1925 40),Z5960,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2940 113),Z7295,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1065,(R Z5070 u84 84),Z1065,Z1065⟩,⟨Z2029,(R Z6128 u94 94),Z2029,Z2029⟩,⟨Z2995,(R Z7344 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u70 Z282 70),(R Z4230 u84 84),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u18 Z1308 18),(R (R Z5251 u84 84) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u48 Z2248 48),(R (R Z6526 u94 94) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3151 127),Z7575,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4496,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1493,Z5563,Z1493,Z1493⟩,⟨(R u49 Z2515 49),(R Z6807 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R Z7701 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4762,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),Z5744,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),(R Z7105 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R Z7835 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4008,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 Z1158 88),Z5140,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z6260,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),(R Z7386 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4344 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,(R Z5280 u84 84),Z1364,Z1364⟩,⟨Z2330,Z6608,Z2330,Z2330⟩,⟨Z3199,Z7622,Z3199,Z3199⟩⟩,⟨⟨(R u76 Z606 76),Z4548,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u22 Z1511 22),Z5586,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2538 113),(R Z6830 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R Z7726 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),Z4817,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1860 100),Z5814,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2815 63),(R Z7127 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5176 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2149,Z6332,Z2149,Z2149⟩,⟨Z3093,Z7422,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),Z4392,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,(R Z5304 u84 84),Z1395,Z1395⟩,⟨Z2355,(R Z6704 u118 118),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R Z7642 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4628,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5654,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6862,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3493,Z7747,Z3493,Z3493⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4850,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1900,(R Z5840 u106 106),Z1900,Z1900⟩,⟨(R u40 Z2871 40),(R Z7161 u118 118),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3759⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4172,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1283,(R Z5227 u84 84),Z1283,Z1283⟩,⟨(R Z2214 u47 47),Z6464,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3113,(R Z7451 u118 118),Z3113,Z3113⟩⟩,⟨⟨(R Z483 u12 12),Z4448,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1430 76),Z5534,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2394,Z6769,Z2394,Z2394⟩,⟨(R u127 Z3262 127),Z7682,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4684,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5699,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2656,Z7055,Z2656,Z2656⟩,⟨Z3578,Z7782,Z3578,Z3578⟩⟩,⟨⟨(R u18 Z973 18),(R Z4887 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1932,Z5984,Z1932,Z1932⟩,⟨(R u113 Z2952 113),Z7320,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z984 18),Z4901,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1955,Z6000,Z1955,Z1955⟩,⟨Z2965,Z7329,Z2965,Z2965⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4188,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u18 Z1290 18),(R Z5233 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2229,(R Z6486 u118 118),Z2229,Z2229⟩,⟨Z3118,(R Z7477 u118 118),Z3118,Z3118⟩⟩,⟨⟨Z491,Z4468,Z491,Z491⟩,⟨(R Z1442 u84 84),Z5540,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6776,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7687 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u70 Z712 70),Z4708,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1730,Z5723,Z1730,Z1730⟩,⟨(R Z2672 u36 36),Z7065,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3591,Z7793,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,Z5106,Z1075,Z1075⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6152,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z3009,(R Z7352 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4250 u84 84),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1330,(R Z5259 u84 84),Z1330,Z1330⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6548,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3163 127),(R Z7584 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R Z5569 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z6817,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R Z7708 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),(R Z4771 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),Z5790,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2743 113),Z7114,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R Z7842 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4022 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z5147,Z1167,Z1167⟩,⟨Z2138,(R Z6286 u118 118),Z2138,Z2138⟩,⟨(R u127 Z3057 127),Z7391,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4362,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R Z5286 u84 84),Z1375,Z1375⟩,⟨Z2343,Z6628,Z2343,Z2343⟩,⟨Z3209,Z7627,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z611 76),(R Z4594 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1516,Z5606,Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R Z6836 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z7731 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4823,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1868 100),(R Z5821 u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z2841 127),Z7133,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3710⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,⟨Z1236,Z5191,Z1236,Z1236⟩,⟨Z2154,Z6412,Z2154,Z2154⟩,⟨Z3099,(R Z7432 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z446 65),Z4414,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5424 u106 106),Z1403,Z1403⟩,⟨(R u48 Z2361 48),Z6739,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3251 127),(R Z7650 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4642,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),Z5661,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2610 49),Z6873,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3515,Z7758,Z3515,Z3515⟩⟩,⟨⟨(R Z940 u17 17),Z4868,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1912,(R Z5850 u106 106),Z1912,Z1912⟩,⟨(R (R Z2906 u104 104) u118 118),Z7166,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z995 u24 24),(R Z5061 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6022 u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2984,Z7334,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z232 65),(R Z4202 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,(R Z5239 u84 84),Z1298,Z1298⟩,⟨Z2237,(R Z6500 u94 94),Z2237,Z2237⟩,⟨Z3122,(R Z7484 u118 118),Z3122,Z3122⟩⟩,⟨⟨(R Z510 u106 106),Z4480,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1456,Z5554,Z1456,Z1456⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6781,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 Z3271 63),(R Z7692 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1736 u36 36),Z5729,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2681 100),(R Z7080 u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3596,Z7807,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z5114,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2084,Z6234,Z2084,Z2084⟩,⟨(R Z3015 u106 106),Z7359,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z4318,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R Z1338 u82 82),(R Z5263 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2317 u47 47),Z6568,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3175,(R Z7595 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z599 76),Z4524,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1504,Z5574,Z1504,Z1504⟩,⟨(R u113 Z2531 113),Z6821,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z7719 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4777 u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1847 100),(R Z5797 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2767,(R Z7119 u94 94),Z2767,Z2767⟩,⟨Z3645,Z7847,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4038,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,Z5167,Z1181,Z1181⟩,⟨Z2142,(R Z6306 u94 94),Z2142,Z2142⟩,⟨Z3068,(R Z7395 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4372,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1383,(R (R Z5292 u84 84) u106 106),Z1383,Z1383⟩,⟨Z2348,Z6670,Z2348,Z2348⟩,⟨(R Z3226 u94 94),(R Z7632 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u76 Z615 76),Z4610,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u22 Z1520 22),Z5626,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6842,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3458,Z7737,Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4832,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1873,Z5826,Z1873,Z1873⟩,⟨(R u127 Z2850 127),Z7139,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4156,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1262,(R Z5216 u84 84),Z1262,Z1262⟩,⟨Z2159,Z6432,Z2159,Z2159⟩,⟨Z3106,(R Z7436 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),Z4422,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R Z5514 u106 106),Z1412,Z1412⟩,⟨Z2365,Z6744,Z2365,Z2365⟩,⟨(R u127 Z3255 127),(R Z7665 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,(R Z4652 u106 106),Z669,Z669⟩,⟨(R Z1655 u94 94),(R Z5680 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2624 113),Z6877,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3559,Z7762,Z3559,Z3559⟩⟩,⟨⟨Z962,(R Z4876 u106 106),Z962,Z962⟩,⟨Z1922,Z5872,Z1922,Z1922⟩,⟨(R u49 Z2920 49),(R Z7170 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1027 22),(R (R Z5066 u84 84) u106 106),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2025 u104 104),Z6112,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2990,(R Z7341 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z239 65),(R Z4222 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1303 18),(R Z5245 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2242,(R Z6518 u94 94),Z2242,Z2242⟩,⟨(R u63 Z3128 63),(R Z7567 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4488 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1490,(R Z5559 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z6790,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),(R Z7696 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4757,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1763 u106 106),(R Z5735 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u100 Z2690 100),Z7101,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3616,(R Z7815 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3994,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1153 u24 24),Z5135,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,Z6248,Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R Z7368 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4328,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R Z5277 u84 84),Z1343,Z1343⟩,⟨Z2327,Z6588,Z2327,Z2327⟩,⟨Z3195,Z7619,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z603 76),Z4536,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u22 Z1508 22),Z5580,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2535 113),(R Z6827 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3353,(R Z7723 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z757 79),Z4799,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1854 100),Z5804,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2774,(R Z7124 u94 94),Z2774,Z2774⟩,⟨Z3663,(R Z7852 u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1228 88),(R Z5172 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2146,Z6316,Z2146,Z2146⟩,⟨Z3087,(R Z7412 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z406,Z4386,Z406,Z406⟩,⟨Z1392,(R Z5298 u84 84),Z1392,Z1392⟩,⟨(R u48 Z2352 48),Z6688,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3232 63),(R Z7639 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4622 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5635 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6854 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,Z7744,Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4846,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,Z5835,Z1894,Z1894⟩,⟨Z2860,Z7158,Z2860,Z2860⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4164 u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1268,(R Z5223 u84 84),Z1268,Z1268⟩,⟨(R Z2210 u47 47),(R Z6452 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3110,(R (R Z7442 u94 94) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z480 u12 12),Z4438,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1423 76),Z5530,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2382,Z6764,Z2382,Z2382⟩,⟨(R u127 Z3259 127),Z7677,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4668 u106 106),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5690 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6881 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3566,Z7767,Z3566,Z3566⟩⟩,⟨⟨(R Z967 u84 84),(R Z4883 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1926 40),Z5968,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2943 113),(R Z7296 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),(R Z5071 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6132,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2998,(R Z7348 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u70 Z284 70),(R Z4234 u84 84),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1311,(R Z5252 u84 84),Z1311,Z1311⟩,⟨(R u48 Z2254 48),(R (R Z6528 u94 94) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3152 127),(R Z7576 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4502,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1494 u94 94),Z5564,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2518 49),Z6812,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),(R Z7702 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4765,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),Z5745,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),Z7106,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,Z7836,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4014,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1159 88),(R Z5141 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),Z6264,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),Z7387,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4348,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,(R Z5282 u84 84),Z1366,Z1366⟩,⟨Z2338,Z6612,Z2338,Z2338⟩,⟨Z3200,Z7623,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z607 76),Z4550,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1512,(R Z5591 u106 106),Z1512,Z1512⟩,⟨(R u113 Z2540 113),(R Z6831 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R Z7727 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4818,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1864 100),Z5816,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2826 63),Z7128,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5177 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2150,(R Z6342 u118 118),Z2150,Z2150⟩,⟨Z3094,(R Z7423 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z434 65),(R Z4396 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R Z5305 u84 84),Z1396,Z1396⟩,⟨Z2357,(R Z6712 u118 118),Z2357,Z2357⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7644,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4630,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5655,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z6869,Z2594,Z2594⟩,⟨Z3495,Z7754,Z3495,Z3495⟩⟩,⟨⟨Z917,Z4851,Z917,Z917⟩,⟨Z1901,(R Z5842 u106 106),Z1901,Z1901⟩,⟨(R u40 Z2873 40),Z7162,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3760⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4178,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1285,(R (R Z5228 u84 84) u106 106),Z1285,Z1285⟩,⟨Z2217,Z6472,Z2217,Z2217⟩,⟨Z3114,Z7457,Z3114,Z3114⟩⟩,⟨⟨Z484,Z4450,Z484,Z484⟩,⟨(R u76 Z1432 76),(R Z5535 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6770,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R Z7683 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4692,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5706,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,(R Z7057 u94 94),Z2665,Z2665⟩,⟨Z3579,Z7783,Z3579,Z3579⟩⟩,⟨⟨(R u18 Z974 18),(R Z4888 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u40 Z1935 40),(R Z5985 u94 94),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2953 113),(R Z7321 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z985 18),Z4902,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u70 Z1957 70),Z6008,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2977,(R Z7330 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4194 u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u18 Z1293 18),(R Z5234 u84 84),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2231,(R Z6488 u118 118),Z2231,Z2231⟩,⟨Z3119,Z7478,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z496 76),Z4470,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1447,Z5541,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6777 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7688 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u70 Z715 70),Z4724,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1733 u36 36),Z5724,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2673 u36 36),Z7067,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3593,(R Z7794 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5108 u106 106),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6156,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z3012 u106 106),Z7354,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4252 u84 84),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5260 u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2295,Z6552,Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z7585 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4518,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1501,(R Z5570 u106 106),Z1501,Z1501⟩,⟨(R u113 Z2528 113),(R Z6818 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7709 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R Z4773 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1801 100),Z5793,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2744 113),(R Z7116 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R Z7844 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,(R Z4024 u106 106),Z88,Z88⟩,⟨Z1168,(R Z5158 u106 106),Z1168,Z1168⟩,⟨Z2139,(R Z6288 u118 118),Z2139,Z2139⟩,⟨(R u127 Z3061 127),Z7392,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4366,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R Z5289 u84 84),Z1376,Z1376⟩,⟨Z2344,Z6656,Z2344,Z2344⟩,⟨Z3215,(R Z7628 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z612 76),(R Z4596 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u22 Z1517 22),(R Z5618 u106 106),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6837 u94 94) u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3452,(R (R Z7732 u94 94) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z786 79),Z4824,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5822 u106 106),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u127 Z2846 127),Z7134,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3713⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,⟨(R Z1259 u17 17),Z5192,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2155,Z6416,Z2155,Z2155⟩,⟨Z3100,Z7433,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z447 65),Z4416,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,Z5429,Z1405,Z1405⟩,⟨(R u48 Z2362 48),Z6740,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3252 127),Z7651,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4644,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),Z5662,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z6874,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,Z7759,Z3536,Z3536⟩⟩,⟨⟨(R Z941 u17 17),(R Z4869 u106 106),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1918,(R Z5851 u106 106),Z1918,Z1918⟩,⟨Z2912,Z7167,Z2912,Z2912⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5062 u84 84),Z1023,Z1023⟩,⟨Z1977,(R Z6024 u118 118),Z1977,Z1977⟩,⟨Z2987,Z7338,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z233 65),(R Z4206 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1299 18),(R (R Z5240 u84 84) u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2238,(R Z6504 u94 94),Z2238,Z2238⟩,⟨Z3123,Z7485,Z3123,Z3123⟩⟩,⟨⟨Z512,Z4482,Z512,Z512⟩,⟨Z1469,Z5556,Z1469,Z1469⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6782 u94 94),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7693 u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4751 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1737,Z5730,Z1737,Z1737⟩,⟨Z2684,(R Z7096 u94 94),Z2684,Z2684⟩,⟨Z3613,(R Z7810 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z5120 u106 106),Z1129,Z1129⟩,⟨Z2086,Z6236,Z2086,Z2086⟩,⟨(R Z3016 u106 106),(R Z7360 u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4320,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5265 u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2318 u47 47),Z6572,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3177,Z7596,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z600 76),(R Z4528 u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u22 Z1505 22),Z5575,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2532 113),Z6823,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R Z7720 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),(R Z4778 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),(R Z5799 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u22 Z2768 22),(R Z7120 u94 94),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3649,(R Z7848 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),Z5169,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2143,(R Z6308 u94 94),Z2143,Z2143⟩,⟨Z3071,Z7396,Z3071,Z3071⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4374,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1388,(R (R Z5295 u84 84) u106 106),Z1388,Z1388⟩,⟨(R u48 Z2349 48),Z6672,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7633 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u76 Z616 76),Z4612,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5630,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6843,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7739 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z792 79),Z4836,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1887,Z5829,Z1887,Z1887⟩,⟨(R u127 Z2852 127),Z7144,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3722⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4158,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1264,(R Z5219 u84 84),Z1264,Z1264⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,⟨Z3107,(R Z7439 u94 94),Z3107,Z3107⟩⟩,⟨⟨Z455,Z4426,Z455,Z455⟩,⟨(R Z1415 u12 12),Z5519,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2366,Z6745,Z2366,Z2366⟩,⟨(R u127 Z3256 127),Z7674,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R Z4654 u106 106),Z671,Z671⟩,⟨Z1659,Z5684,Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6878,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R Z7764 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R Z964 u84 84),Z4880,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5890,Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z7171,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,(R Z5067 u84 84),Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z6120,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2991,Z7342,Z2991,Z2991⟩⟩,⟨⟨(R u70 Z275 70),(R Z4224 u84 84),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u18 Z1305 18),(R Z5247 u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u48 Z2243 48),(R Z6520 u94 94),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3136 63),Z7572,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4492,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1491,Z5560,Z1491,Z1491⟩,⟨(R u49 Z2511 49),(R Z6791 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z7699 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4760,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1765,(R Z5736 u106 106),Z1765,Z1765⟩,⟨(R Z2695 u84 84),Z7102,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3618,(R Z7817 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),Z5136,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R Z6252 u94 94),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z7375 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4340,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R (R Z5278 u84 84) u106 106),Z1356,Z1356⟩,⟨Z2328,(R Z6596 u118 118),Z2328,Z2328⟩,⟨Z3197,Z7620,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z604 76),Z4542,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u22 Z1509 22),Z5584,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2536 113),Z6828,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z7724 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z758,Z4814,Z758,Z758⟩,⟨(R u100 Z1858 100),Z5805,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2806,(R Z7125 u94 94),Z2806,Z2806⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5173 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2147,Z6320,Z2147,Z2147⟩,⟨Z3091,Z7413,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z414 1),Z4388,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R Z5300 u84 84),Z1393,Z1393⟩,⟨Z2353,(R Z6696 u118 118),Z2353,Z2353⟩,⟨(R u63 Z3233 63),(R Z7640 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4624 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z6855,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,Z7745,Z3489,Z3489⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z4847,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1896,Z5836,Z1896,Z1896⟩,⟨(R u40 Z2862 40),Z7159,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4168,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1273,(R Z5224 u84 84),Z1273,Z1273⟩,⟨(R Z2211 u47 47),Z6456,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3111,(R Z7443 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R Z481 u12 12),Z4440,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1426 76),Z5531,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2383,Z6767,Z2383,Z2383⟩,⟨(R u127 Z3260 127),Z7679,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,(R Z4672 u106 106),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6882,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,(R Z7768 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z969,(R Z4884 u106 106),Z969,Z969⟩,⟨(R u40 Z1927 40),Z5972,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2946 113),Z7304,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),(R Z5072 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6136,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3002,(R Z7349 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u70 Z286 70),(R Z4236 u84 84),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1317,(R Z5255 u84 84),Z1317,Z1317⟩,⟨(R u100 Z2276 100),(R Z6532 u94 94),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3153 127),Z7577,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4504,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1495 u94 94),Z5565,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6813,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3299 127),(R (R Z7703 u94 94) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4766,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),Z5746,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),(R Z7107 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,Z7839,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1161 88),Z5143,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),Z6272,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),Z7388,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4352,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,(R Z5283 u84 84),Z1369,Z1369⟩,⟨Z2339,Z6616,Z2339,Z2339⟩,⟨Z3201,Z7624,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z608 76),Z4552,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1513,Z5595,Z1513,Z1513⟩,⟨Z2541,(R Z6833 u94 94),Z2541,Z2541⟩,⟨Z3417,(R (R Z7728 u94 94) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R Z4819 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5817 u106 106),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u127 Z2834 127),Z7129,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5181,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2151,(R Z6344 u118 118),Z2151,Z2151⟩,⟨Z3095,Z7424,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z437 65),Z4400,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,(R Z5310 u84 84),Z1398,Z1398⟩,⟨Z2358,Z6735,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z7646,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4632,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,(R Z5656 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2596 49),Z6870,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,Z7755,Z3496,Z3496⟩⟩,⟨⟨Z922,(R Z4852 u106 106),Z922,Z922⟩,⟨Z1905,(R Z5844 u106 106),Z1905,Z1905⟩,⟨(R Z2881 u24 24),Z7163,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3762⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4180,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1286,(R Z5229 u84 84),Z1286,Z1286⟩,⟨Z2218,Z6474,Z2218,Z2218⟩,⟨Z3115,(R Z7459 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z485 u12 12),Z4458,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1433,Z5536,Z1433,Z1433⟩,⟨(R (R Z2396 u106 106) u112 112),Z6771,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3264,Z7684,Z3264,Z3264⟩⟩,⟨⟨(R u70 Z702 70),Z4698,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5717,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),Z7058,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3585,Z7786,Z3585,Z3585⟩⟩,⟨⟨Z978,Z4892,Z978,Z978⟩,⟨(R u40 Z1936 40),(R Z5988 u94 94),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2955 113),Z7326,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3848,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z986 18),(R Z5059 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u70 Z1959 70),Z6012,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2978,(R Z7332 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4198 u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u18 Z1296 18),(R Z5236 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2235,Z6492,Z2235,Z2235⟩,⟨Z3120,(R Z7481 u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z497 76),Z4472,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1452,Z5551,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6778,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7689 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4726,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5725 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2678,(R Z7071 u94 94),Z2678,Z2678⟩,⟨Z3594,(R Z7796 u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z5112,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z6164 u118 118),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3013,Z7356,Z3013,Z3013⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4314,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5261 u84 84) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2300,(R Z6562 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R (R Z7586 u94 94) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4520,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u22 Z1502 22),(R Z5571 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2529 113),Z6819,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z7710 u94 94) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),(R Z4775 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z5794,Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z7117,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,Z7845,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4028,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1171,Z5160,Z1171,Z1171⟩,⟨Z2140,Z6292,Z2140,Z2140⟩,⟨(R u127 Z3062 127),(R Z7393 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,Z4368,Z349,Z349⟩,⟨Z1381,(R Z5290 u84 84),Z1381,Z1381⟩,⟨Z2345,Z6660,Z2345,Z2345⟩,⟨(R Z3224 u118 118),Z7629,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z613 76),Z4600,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u22 Z1518 22),Z5623,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2546 49),(R Z6838 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,Z7735,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z787 79),Z4825,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5823,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u127 Z2847 127),(R Z7135 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3716⟩⟩,⟨⟨⟨Z147,Z4146,Z147,Z147⟩,⟨(R Z1260 u17 17),(R Z5213 u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2156,Z6420,Z2156,Z2156⟩,⟨Z3101,(R Z7434 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z449 65),Z4418,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R Z5457 u106 106),Z1407,Z1407⟩,⟨(R u48 Z2363 48),Z6742,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3253 127),Z7657,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4646,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1649 88),Z5677,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2622 113),Z6875,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3540,Z7760,Z3540,Z3540⟩⟩,⟨⟨Z960,Z4873,Z960,Z960⟩,⟨Z1919,(R Z5852 u106 106),Z1919,Z1919⟩,⟨(R u49 Z2914 49),(R Z7168 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3860,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u22 Z1025 22),(R Z5064 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u40 Z1978 40),Z6028,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2988,Z7339,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z237 65),(R Z4210 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1300,(R Z5241 u84 84),Z1300,Z1300⟩,⟨Z2240,(R Z6512 u94 94),Z2240,Z2240⟩,⟨Z3124,(R Z7486 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),Z4484,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,Z5557,Z1470,Z1470⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6783,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u63 Z3273 63),(R Z7694 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4754,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1750 100),Z5731,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2685 100),Z7097,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3614,Z7811,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3886,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1150 u24 24),Z5127,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2089,Z6244,Z2089,Z2089⟩,⟨(R Z3017 u106 106),Z7361,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5266 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2319 u47 47),Z6580,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3188,Z7604,Z3188,Z3188⟩⟩,⟨⟨(R u76 Z601 76),Z4532,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1506,Z5578,Z1506,Z1506⟩,⟨(R u113 Z2533 113),Z6825,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R (R Z7721 u94 94) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),(R Z4781 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1852 100),(R Z5800 u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u22 Z2769 22),(R Z7122 u94 94),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3651,(R Z7849 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1217 88),Z5170,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2144,Z6310,Z2144,Z2144⟩,⟨Z3085,(R Z7397 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4376,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1389,(R (R Z5296 u84 84) u106 106),Z1389,Z1389⟩,⟨(R u48 Z2350 48),Z6676,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7637 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u76 Z617 76),Z4616,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5631,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6846 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3462,Z7740,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4838,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1891,Z5830,Z1891,Z1891⟩,⟨Z2855,Z7146,Z2855,Z2855⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4160,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1265,(R Z5220 u84 84),Z1265,Z1265⟩,⟨Z2191,(R Z6444 u118 118),Z2191,Z2191⟩,⟨Z3108,(R Z7440 u94 94),Z3108,Z3108⟩⟩,⟨⟨Z459,Z4428,Z459,Z459⟩,⟨(R Z1418 u12 12),Z5521,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2367,(R Z6746 u118 118),Z2367,Z2367⟩,⟨(R u127 Z3257 127),Z7675,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R Z4656 u106 106),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5685,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6879 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,Z7765,Z3561,Z3561⟩⟩,⟨⟨(R Z965 u84 84),Z4881,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1924,Z5918,Z1924,Z1924⟩,⟨(R u49 Z2932 49),(R Z7172 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z5068 u84 84),Z1064,Z1064⟩,⟨(R Z2028 u104 104),Z6124,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2992,(R Z7343 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4228 u84 84) u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u18 Z1306 18),(R Z5250 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2245,(R Z6524 u94 94),Z2245,Z2245⟩,⟨(R u63 Z3140 63),Z7574,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4494,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1492,Z5561,Z1492,Z1492⟩,⟨(R u49 Z2514 49),Z6792,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R Z7700 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4761 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R Z5737 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,Z7104,Z2700,Z2700⟩,⟨Z3619,Z7833,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4006,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1156 88),Z5137,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),Z6256,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),Z7383,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4342 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1363,(R Z5279 u84 84),Z1363,Z1363⟩,⟨Z2329,Z6600,Z2329,Z2329⟩,⟨Z3198,(R Z7621 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z605 76),Z4544,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1510,Z5585,Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z6829 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R (R Z7725 u94 94) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),Z4815,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1859 100),Z5810,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2814 63),(R (R Z7126 u94 94) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4122 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5175 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2148,Z6328,Z2148,Z2148⟩,⟨Z3092,Z7417,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z415 1),Z4390,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z5301 u84 84),Z1394,Z1394⟩,⟨Z2354,Z6700,Z2354,Z2354⟩,⟨(R u63 Z3237 63),(R (R Z7641 u94 94) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4626,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5651,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6861 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7746 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z4848,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1899,(R Z5838 u106 106),Z1899,Z1899⟩,⟨(R u40 Z2865 40),Z7160,(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3758⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4170,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1282,(R Z5226 u84 84),Z1282,Z1282⟩,⟨(R Z2212 u47 47),Z6460,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3112,Z7450,Z3112,Z3112⟩⟩,⟨⟨(R Z482 u12 12),(R Z4444 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1427,Z5533,Z1427,Z1427⟩,⟨Z2384,(R Z6768 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3261 127),(R Z7680 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4676,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5695,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z6883 u118 118),Z2647,Z2647⟩,⟨Z3575,(R Z7774 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u18 Z972 18),(R Z4886 u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1930,Z5980,Z1930,Z1930⟩,⟨(R u113 Z2947 113),(R Z7305 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),Z5103,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6140,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3004,(R Z7350 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u70 Z288 70),(R Z4242 u84 84),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1318,(R Z5256 u84 84),Z1318,Z1318⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6536,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u127 Z3154 127),(R Z7578 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4508,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1496 u94 94),(R Z5566 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2525 113),Z6814,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u112 112),(R Z7704 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z746 79),Z4767,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),Z5752,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),Z7108,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7840 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4018,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1162 88),Z5145,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z6276,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z7389,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4358,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,(R Z5284 u84 84),Z1370,Z1370⟩,⟨Z2340,(R Z6622 u118 118),Z2340,Z2340⟩,⟨Z3202,(R Z7625 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u76 Z609 76),Z4590,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u22 Z1514 22),Z5599,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2542 49),(R Z6834 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R Z7729 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4820,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5818 u106 106),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 Z2837 127),Z7131,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5186,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2152,Z6404,Z2152,Z2152⟩,⟨Z3096,Z7428,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z440 65),Z4404,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,(R Z5311 u84 84),Z1399,Z1399⟩,⟨(R u48 Z2359 48),(R Z6737 u94 94),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3249 127),Z7648,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4638,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),Z5658,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2597 49),Z6871,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7756,Z3498,Z3498⟩⟩,⟨⟨Z926,Z4857,Z926,Z926⟩,⟨Z1906,(R Z5845 u106 106),Z1906,Z1906⟩,⟨(R u88 Z2892 88),Z7164,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3763⟩⟩,⟨⟨⟨Z194,Z4184,Z194,Z194⟩,⟨Z1287,(R Z5230 u84 84),Z1287,Z1287⟩,⟨Z2219,Z6476,Z2219,Z2219⟩,⟨Z3116,(R Z7466 u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z486 76),Z4460,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1436 76),Z5537,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6774,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7685 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u70 Z706 70),Z4700,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1712,(R Z5718 u106 106),Z1712,Z1712⟩,⟨(R Z2670 u36 36),Z7062,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3587,Z7790,Z3587,Z3587⟩⟩,⟨⟨Z979,Z4896,Z979,Z979⟩,⟨(R u40 Z1938 40),Z5992,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2956 113),Z7327,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33314 ok33314)
