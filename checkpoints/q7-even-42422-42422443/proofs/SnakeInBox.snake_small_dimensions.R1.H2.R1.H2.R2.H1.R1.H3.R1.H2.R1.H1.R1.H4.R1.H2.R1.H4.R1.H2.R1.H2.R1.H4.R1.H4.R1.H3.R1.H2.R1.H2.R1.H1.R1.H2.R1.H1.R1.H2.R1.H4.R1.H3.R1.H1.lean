import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s35423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 990910675210174484) (lf 90117)) (node (lf 6510092321) (lf 8043735258429244735504) (lf 129756868542572) (lf 6510092321)) (node (lf 15772278987) (lf 1135023662652194900) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 945870277333106768) (lf 16980517101) (lf 16980517101))) (node (node (lf 756683911430455428) (lf 1135014318145765392) (lf 111058459639844) (lf 756683911430455428)) (node (lf 91277957943850287122169870) (lf 1135023662652096536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020455122562727954) (lf 14496292876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 74774575611912) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 107214061436974) (lf 118760543928368) (lf 10134659219)) (node (lf 65424633258023) (lf 783718700582027304) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033349713947) (lf 114355585286180) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067521) (lf 118757188075532) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 119859854442586) (lf 114356994572344) (lf 14698373275)) (node (lf 1135012671898730652) (lf 1080959575597514798) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 122608834625592) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 81371645378580) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3482023) (lf 97859890708516) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 954848888546885656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611397) (lf 122604673400840) (lf 15906611397) (lf 15906611397)) (node (lf 16175194287) (lf 115456506323026) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559947) (lf 131952334995480) (lf 118758396264486) (lf 15944059559947)) (node (lf 62125695688721) (lf 756690505747988508) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045651) (lf 105013293023252) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846119099) (lf 118756382998536) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677893637) (lf 1135014320695902262) (lf 882803388063350834) (lf 1677893637)) (node (lf 35737953558553) (lf 7600923341861002149928) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 860285396503117862) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 93462246801420) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186389) (lf 981863889643962384) (lf 8117459208518689669180) (lf 103914386186389)) (node (lf 96718788228421268288176160) (lf 1080963973644025910) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986798631) (lf 14966227000) (lf 7986798631) (lf 7986798631)) (node (lf 3473729) (lf 118757188304916) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 945853783786012708) (lf 4630814725)) (node (lf 31338833174565) (lf 837765192095219736) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 1004417075240370184) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132188794928) (lf 129757338304620) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 13892722831) (lf 1080953531236483100) (lf 882798990016839722) (lf 13892722831)) (node (lf 837769598262853778) (lf 7084387479601361141788) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510599237829) (lf 118757188689940) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153060609606910172) (lf 74774575775752) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838921751) (lf 963877535526600768) (lf 972891880667349042) (lf 5838921751)) (node (lf 103916399648939) (lf 981877084186689576) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353237) (lf 1004423674591936554) (lf 16980353237) (lf 16980353237)) (node (lf 3375385) (lf 129749620293644) (lf 3375385) (lf 3375385))) (node (node (lf 221207) (lf 7600815242275805528080) (lf 990910678431400004) (lf 221207)) (node (lf 6778691653) (lf 8043735284817523802176) (lf 6778691653) (lf 6778691653)) (node (lf 1876137) (lf 1004418178778546244) (lf 1876137) (lf 1876137)) (node (lf 3162443) (lf 936830091722686484) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 878304191582781456) (lf 990895278289027108) (lf 11208417415)) (node (lf 12550791339) (lf 102261024309272) (lf 12550791339) (lf 12550791339)) (node (lf 6510223377) (lf 14965571596) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 7674512142180183867400) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907356971112272592904) (lf 1135014319756378152) (lf 114354578456624) (lf 82209907356971112272592904)) (node (lf 4094107669) (lf 954848889352650780) (lf 4094107669) (lf 4094107669)) (node (lf 119311441748167) (lf 122607492284452) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105583) (lf 7748569334452799012872) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345582600) (lf 1080977171206242382) (lf 945863679390810168) (lf 10330428900450345582600)) (node (lf 8389107771) (lf 7896071250339426730030) (lf 8389107771) (lf 8389107771)) (node (lf 106390194929471084095471648) (lf 7785406512) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178789) (lf 129756868476940) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 819734303461523472) (lf 936859780952752202) (lf 1826971)) (node (lf 8486466157489704943750) (lf 8855392031758801862734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 108864469893190) (lf 16846250187) (lf 16846250187)) (node (lf 3424597) (lf 8117450179329202356244) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3260771) (lf 1062930883705405460) (lf 155659)) (node (lf 105563922071696) (lf 963849491537641488) (lf 105563922071696) (lf 105563922071696)) (node (lf 129207314800843) (lf 1080981565830070358) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484325) (lf 990906273606893648) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 107214061027352) (lf 114356994572324) (lf 1138699)) (node (lf 131403384971407) (lf 119853210615832) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 12818743308) (lf 133605361361107) (lf 133605361361107)) (node (lf 2056315) (lf 7305658325498614562824) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 1135014320159031342) (lf 111058459639856) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7084369471799921393704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 14497079332) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 3758391308) (lf 2105597) (lf 2105597))) (node (node (lf 51129237069837) (lf 131954482479200) (lf 115456506216504) (lf 51129237069837)) (node (lf 516143) (lf 7822257256844736544822) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 114355585286200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 747678909788897300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3309941) (lf 108856349163556) (lf 1597587)) (node (lf 127005338443943) (lf 1134992876326060056) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137731786) (lf 122604673597448) (lf 129757137731786) (lf 129757137731786)) (node (lf 16040911023) (lf 129756868477023) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206980094371930122) (lf 783715955829489692) (lf 891803990382542886) (lf 1206980094371930122)) (node (lf 62126769446929) (lf 6862972507520915324956) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135158293) (lf 1004410478975811604) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366109) (lf 7674647250169005228040) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525670547) (lf 927848738104918074) (lf 990889780730855474) (lf 117108525670547)) (node (lf 3825541145) (lf 864783493874843688) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 1004423674323501094) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293449) (lf 120952453464076) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 6198808649475800924176) (lf 936852084371357756) (lf 121506840682645)) (node (lf 1153027620231151776) (lf 864793389479493690) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892551) (lf 936853738470637628) (lf 1892551) (lf 1892551)) (node (lf 3178821) (lf 801722101290909716) (lf 3178821) (lf 3178821)))) (node (node (node (lf 107762072748165) (lf 107214597963811) (lf 103358120001572) (lf 107762072748165)) (node (lf 31338833174537) (lf 963865983540641816) (lf 31338833174537) (lf 31338833174537)) (node (lf 8191291231262545068174) (lf 990896930509520904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177937) (lf 118756382703624) (lf 16175177937) (lf 16175177937))) (node (node (lf 13892706439) (lf 878301994170105896) (lf 93466273447978) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 7822284264148849655836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990910679573217476) (lf 1062954525352886292) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153060608667254972) (lf 972880882732335112) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14429642887) (lf 981891934036115520) (lf 990889782341763122) (lf 14429642887)) (node (lf 102816351084699) (lf 9298239969427482083368) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 12818251824) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490073) (lf 936856480001851404) (lf 3490073) (lf 3490073))) (node (node (lf 188431) (lf 9297915697060171284496) (lf 1062957271984472132) (lf 188431)) (node (lf 1026937276495052932) (lf 8043744292016778559552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 1062957277017636932) (lf 7449976939) (lf 7449976939)) (node (lf 3293515) (lf 1062930883168108564) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13745036271623) (lf 878307490117713936) (lf 936856480001851428) (lf 13745036271623)) (node (lf 15772115115) (lf 963875879145439256) (lf 15772115115) (lf 15772115115)) (node (lf 16174948559) (lf 12818251788) (lf 16174948559) (lf 16174948559)) (node (lf 13724936101522781798484) (lf 666607519426314248) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 82209907429036952849055752) (lf 864786790262095907) (lf 129749620293680) (lf 82209907429036952849055752)) (node (lf 7852204053) (lf 9298122869240100470812) (lf 7852204053) (lf 7852204053)) (node (lf 119311441649815) (lf 105015977410596) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056431) (lf 8117513223126915891208) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 963886881576763476) (lf 107759924707384) (lf 6107144219)) (node (lf 68723839311901) (lf 9298023799943902789678) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 882810542271004722) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 81367081975828) (lf 3162407) (lf 3162407))) (node (node (lf 1826959) (lf 837748701971038224) (lf 118760812740682) (lf 1826959)) (node (lf 5436383241) (lf 981897974907617358) (lf 5436383241) (lf 5436383241)) (node (lf 1941613) (lf 1004417079669555274) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 891794097865015316) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 945847186716147748) (lf 1138821)) (node (lf 352291) (lf 9298140877041540218896) (lf 352291) (lf 352291)) (node (lf 14832771275) (lf 9298239996915272777818) (lf 14832771275) (lf 14832771275)) (node (lf 7584211051) (lf 114356994695248) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033271307) (lf 105564055535640) (lf 120960775323684) (lf 5033271307)) (node (lf 1071961176664260750) (lf 6420223628153316507676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361344659) (lf 122605478903828) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599027) (lf 8707610875103090622472) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 927841589735833654) (lf 990907372917112880) (lf 14161436819)) (node (lf 1107989974220161190) (lf 819747497601056808) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8191345281055680184474) (lf 120952655151140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105537) (lf 114354578292748) (lf 2105537) (lf 2105537))) (node (node (lf 51131384569877) (lf 1135039060579942512) (lf 120954064437304) (lf 51131384569877)) (node (lf 1564847) (lf 8855301946572114755638) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 122609640030264) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 801722100888240148) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 120952453464100) (lf 1409359877)) (node (lf 127005875364007) (lf 864783491727163416) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 122604673761288) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186161) (lf 14967046260) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1140973579) (lf 878307490923020316) (lf 1062940778772758566) (lf 1140973579)) (node (lf 3959873587) (lf 7895990175650529263644) (lf 3959873587) (lf 3959873587)) (node (lf 64327135043605) (lf 909808494965243924) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419804) (lf 882780298319167496) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 116558702747794) (lf 107214866743354) (lf 7674728338052042227762) (lf 116558702747794)) (node (lf 33539064487979) (lf 8855364989270316662824) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839366271999406669852) (lf 105014769352746) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3293453) (lf 97864319909900) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 8043483056850111528976) (lf 891820486144081988) (lf 990879889489084564)) (node (lf 581699) (lf 8855392020763685584954) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 122608163913788) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 7674647256766074994708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 734172510832263184) (lf 114354578456612) (lf 2617434119)) (node (lf 31339370061833) (lf 1135002771930857496) (lf 31339370061833) (lf 31339370061833)) (node (lf 1712209) (lf 1062972116733624328) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 6272559592575707807752) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175854093) (lf 878307491728326696) (lf 118758665257002) (lf 26939175854093)) (node (lf 7852204083) (lf 8855301932278463594524) (lf 7852204083) (lf 7852204083)) (node (lf 990909030104334484) (lf 105013293514772) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056863) (lf 7748515291257270468616) (lf 1056863) (lf 1056863))) (node (node (lf 31337759301641) (lf 1080971125838446656) (lf 936852081955274808) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 8855256906177794457646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 107764957872176) (lf 778327) (lf 778327)) (node (lf 3473693) (lf 936857579513495564) (lf 3473693) (lf 3473693))) (node (node (lf 1319067) (lf 7600842263873569800208) (lf 972891882009526342) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 981890278326222912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266859) (lf 122608700784708) (lf 8255266859) (lf 8255266859)) (node (lf 3440975) (lf 7453331363877431509012) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1677860873) (lf 963877532305375248) (lf 1062957271447273508) (lf 1677860873)) (node (lf 1540266) (lf 1135012667535654936) (lf 1540266) (lf 1540266)) (node (lf 131955422773392) (lf 107764957872140) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023667) (lf 74770549080072) (lf 2023667) (lf 2023667))) (node (node (lf 936836693155233928) (lf 927837191689322542) (lf 103361878130736) (lf 936836693155233928)) (node (lf 7852040213) (lf 1080949679992864796) (lf 7852040213) (lf 7852040213)) (node (lf 8191327264458147414166) (lf 122608700391460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023647) (lf 118756383555592) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 116554675683395) (lf 990900775847247928) (lf 10537361555)) (node (lf 139101174472891) (lf 954858784957300782) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925349) (lf 990889780932476978) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 882786895388770324) (lf 3457321) (lf 3457321))) (node (node (lf 2214830097) (lf 7896071233846752313360) (lf 990910679236706384) (lf 2214830097)) (node (lf 180325276221448) (lf 8043744303011894837332) (lf 180325276221448) (lf 180325276221448)) (node (lf 1639378441600868458) (lf 990902981514461258) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277149) (lf 7748569341049868779540) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 93462246801444) (lf 1138823)) (node (lf 1466531) (lf 756690501989793816) (lf 1466531) (lf 1466531)) (node (lf 15906611403) (lf 14497079391) (lf 15906611403) (lf 15906611403)) (node (lf 7449731119) (lf 990907373118521426) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 117658683621400) (lf 129750157590564) (lf 11476885643)) (node (lf 26941189333009) (lf 7600815248872875294748) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206032956583854226) (lf 1004396185324437524) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315739) (lf 74770549178376) (lf 16846315739) (lf 16846315739))) (node (node (lf 46730922074131) (lf 100066497658934) (lf 14496464944) (lf 46730922074131)) (node (lf 4362543159) (lf 7822257249148155150376) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 129757338239012) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 129749620129804) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 819734300642705424) (lf 972885284268572732) (lf 85837127663781805736280084)) (node (lf 70922862534705) (lf 954863183003811894) (lf 70922862534705) (lf 70922862534705)) (node (lf 1941733) (lf 129755190755384) (lf 1941733) (lf 1941733)) (node (lf 3350935) (lf 891794094777827348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 846774590507466788) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 92365419511832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 1004411577682149384) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242032) (lf 120954064461916) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 118758396821542) (lf 5301985295)) (node (lf 102816619585683) (lf 9297942725255005323292) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311307530389) (lf 1004417076045676564) (lf 119311307530389) (lf 119311307530389)) (node (lf 114852675792886373586534460) (lf 945830694041878536) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 927847087293972544) (lf 972886383109128242) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 954855486422417448) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733455517) (lf 882798991828877354) (lf 121510733455517) (lf 121510733455517)) (node (lf 3440913) (lf 114354578456588) (lf 3440913) (lf 3440913))) (node (node (lf 270363) (lf 6420223621556246741008) (lf 936856482417868868) (lf 270363)) (node (lf 1630403) (lf 927847082797678656) (lf 1630403) (lf 1630403)) (node (lf 16175128745) (lf 909834883244310596) (lf 16175128745) (lf 16175128745)) (node (lf 3342663) (lf 846758097833099284) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 878297594512916496) (lf 129749620293668) (lf 11208302727)) (node (lf 1400875) (lf 1080963973643681816) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 81370235961356) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 6936642379230459625480) (lf 16577880275) (lf 16577880275))) (node (node (lf 26940249612301) (lf 981891932425502760) (lf 103358120001584) (lf 26940249612301)) (node (lf 3422855189) (lf 8855364982673246896156) (lf 3422855189) (lf 3422855189)) (node (lf 65426781003799) (lf 122606955348004) (lf 65426781003799) (lf 65426781003799)) (node (lf 909407) (lf 7748524298456525225992) (lf 909407) (lf 909407))) (node (node (lf 10330320810210796666888) (lf 981897979403911246) (lf 103361878130744) (lf 10330320810210796666888)) (node (lf 1548349) (lf 8855274920576303972398) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 120952655151152) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 114356994572300) (lf 3408159) (lf 3408159))) (node (node (lf 1826977) (lf 783705506442493968) (lf 990910678565617734) (lf 1826977)) (node (lf 1035945575865442498) (lf 1135012667535917120) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726091) (lf 118760544133190) (lf 15906726091) (lf 15906726091)) (node (lf 3293521) (lf 846758101591228436) (lf 3293521) (lf 3293521)))) (node (node (node (lf 92918464454791) (lf 107212048171024) (lf 990900775847247908) (lf 92918464454791)) (node (lf 15839232170) (lf 1135020364117164056) (lf 15839232170) (lf 15839232170)) (node (lf 63228026200147) (lf 114355585286156) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880279) (lf 936823494652755976) (lf 16577880279) (lf 16577880279))) (node (node (lf 114359947894920) (lf 981880387217866798) (lf 118760409694256) (lf 114359947894920)) (node (lf 1499191) (lf 6862972514117985091624) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 111063492804644) (lf 14564384981) (lf 14564384981)) (node (lf 9445859000902036996286) (lf 81367618715660) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 117658683703382) (lf 118760812396600) (lf 12550627475)) (node (lf 12953559197) (lf 9298122879135705120814) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 122608163455032) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 945837291111481364) (lf 3326251) (lf 3326251))) (node (node (lf 4362346521) (lf 9298023783451228373008) (lf 990910679370924114) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 981901273442500692) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 1062972121162809418) (lf 16175177963) (lf 16175177963)) (node (lf 3408225) (lf 936830094138802196) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 1062968269248233492) (lf 155653)) (node (lf 10805813393) (lf 954842292282884112) (lf 10805813393) (lf 10805813393)) (node (lf 13893197963) (lf 9298239993616737894484) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 1004418179583852624) (lf 16980517101) (lf 16980517101))) (node (node (lf 92368171745412) (lf 107212852920344) (lf 118761215098916) (lf 92368171745412)) (node (lf 91277957943850287122137102) (lf 117654187327512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 120952655151116) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023641) (lf 747672308155727880) (lf 2023641) (lf 2023641))) (node (node (lf 10403094675) (lf 1080959579020197934) (lf 990900775847247920) (lf 10403094675)) (node (lf 65424633258007) (lf 8855220874082240544808) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961290) (lf 122609505796132) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8657969249) (lf 81371645247500) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 1080983768276009050) (lf 118761349333048) (lf 8043618171440365453450)) (node (lf 532543) (lf 1135002771931267118) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 111063492804664) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 747678905225494548) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335435) (lf 3506545) (lf 3758489636) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 981870486713761816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472298791108) (lf 666607518017028104) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040943823) (lf 122609640308818) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559941) (lf 131954482479128) (lf 801731996895559718) (lf 15944059559941)) (node (lf 35737416572945) (lf 8855193845887406506012) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995624981) (lf 122605479067668) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298289549712696230074) (lf 990866690986606600) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46730922074117) (lf 864793393975787578) (lf 891810587452309554) (lf 46730922074117)) (node (lf 31339772715033) (lf 7822284270745919422504) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 122606687027238) (lf 51133398294557) (lf 51133398294557)) (node (lf 3318163) (lf 118758664650764) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 79171279847440) (lf 891816088097570876) (lf 121506572230805)) (node (lf 96718788228421268019740704) (lf 1135007169977778230) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6912794663) (lf 882810542942093372) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 990873288056373268) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 118759201587236) (lf 10000343173)) (node (lf 22542605918217) (lf 864786790262095896) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 945830694914506760) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 666607512983797768) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222795) (lf 1080971123422527516) (lf 909820588183715882) (lf 11745222795)) (node (lf 1089973376620322978) (lf 8855274910680699322396) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510599237781) (lf 122610043224084) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153060609606910140) (lf 7231970428395444469768) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12282159251) (lf 981890277923356707) (lf 936846586813218866) (lf 12282159251)) (node (lf 138001394393267) (lf 8855419032465845207080) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832803997) (lf 105014769909802) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 7785086988) (lf 3408153) (lf 3408153))) (node (node (lf 221199) (lf 7822176171160722800656) (lf 1062968272469459012) (lf 221199)) (node (lf 11953940565910645915652) (lf 954868680561950784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974441) (lf 118760409915460) (lf 1974441) (lf 1974441)) (node (lf 3195211) (lf 945837291111645204) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 864770297587589136) (lf 103361878130724) (lf 13355901063)) (node (lf 11745452171) (lf 1135009369000722456) (lf 11745452171) (lf 11745452171)) (node (lf 7583965201) (lf 12818186252) (lf 7583965201) (lf 7583965201)) (node (lf 1126035163082014898) (lf 7748299118475156291592) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 82209907429028706310520840) (lf 819750800632234030) (lf 115454224302128) (lf 82209907429028706310520840)) (node (lf 7852236857) (lf 8855392004271011168284) (lf 7852236857) (lf 7852236857)) (node (lf 135804250415315) (lf 4228317220) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105567) (lf 972891877848776712) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 1080977173353726030) (lf 118760409694264) (lf 1269787)) (node (lf 68723570860061) (lf 8043645202929371578414) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 105015306289202) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227941) (lf 14496464908) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 8855256889685120040976) (lf 972892981789605962) (lf 1237135)) (node (lf 5436399685) (lf 9298113889528636407886) (lf 5436399685) (lf 5436399685)) (node (lf 16846250155) (lf 108859436556358) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 882786898610257940) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3309923) (lf 91262686642212) (lf 286739)) (node (lf 1335331) (lf 8855401004873196158992) (lf 1335331) (lf 1335331)) (node (lf 129206509461643) (lf 1135024762163822678) (lf 129206509461643) (lf 129206509461643)) (node (lf 1941733) (lf 1004423677142073424) (lf 1941733) (lf 1941733))) (node (node (lf 1006739467) (lf 100066497314840) (lf 118761349333028) (lf 1006739467)) (node (lf 131403384938639) (lf 1135026961187029016) (lf 131403384938639) (lf 131403384938639)) (node (lf 133604958691475) (lf 7785406476) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389615707) (lf 7674593206973476683784) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 878304194132918326) (lf 118761215098928) (lf 14161207443)) (node (lf 100617327796375) (lf 7600878305864728363048) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 14496292900) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050865) (lf 107756703219724) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129505521677) (lf 138549404860512) (lf 120960775323704) (lf 51129505521677)) (node (lf 1581247) (lf 7822284278442500816950) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 122609505796152) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 765693304271880212) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 111055640854564) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 783718697226534936) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137682628) (lf 1004396184519131144) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040714415) (lf 129757339123820) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206980094170578948) (lf 878297595318222876) (lf 936839987327336486) (lf 1206980094170578948)) (node (lf 11216124826914795094032) (lf 7084333436405832597532) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327672045637) (lf 891794096455729172) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329366077) (lf 8117369107938839773192) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108525670533) (lf 954870335869190202) (lf 1062947375842525234) (lf 117108525670533)) (node (lf 35737953443865) (lf 8855301938875533361192) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 105014501474342) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 7785021452) (lf 3178765) (lf 3178765))) (node (node (lf 121508719763613) (lf 6420169578360718196752) (lf 118759873216572) (lf 121508719763613)) (node (lf 140750441922720) (lf 8855301948771138011194) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892519) (lf 936852082962071612) (lf 1892519) (lf 1892519)) (node (lf 3227973) (lf 6936777493816350752788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 105564055560256) (lf 107756703383588) (lf 1105927)) (node (lf 31339370061861) (lf 981880382318559256) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297806) (lf 990866691188293640) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248952529) (lf 990866690986311688) (lf 17248952529) (lf 17248952529))) (node (node (lf 13892968591) (lf 878304193193394216) (lf 7674728333653995716650) (lf 13892968591)) (node (lf 4094107699) (lf 7896071240443822080028) (lf 4094107699) (lf 4094107699)) (node (lf 8117540287063797563540) (lf 1062930883168428052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1056891) (lf 8117414143935113560072) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 105564055797824) (lf 1062947376379822130) (lf 14429905047)) (node (lf 138001260109995) (lf 7084369475098456277038) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 6375800880) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 945863679390810124) (lf 3375389) (lf 3375389))) (node (node (lf 778263) (lf 6715398548333900709904) (lf 7674755370644922777670) (lf 778263)) (node (lf 1630279) (lf 963875879816708160) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 1062957271447494724) (lf 8255283307) (lf 8255283307)) (node (lf 3342667) (lf 81371645542420) (lf 3342667) (lf 3342667)))) (node (node (node (lf 22541129293831) (lf 927831143100301328) (lf 945863679390810148) (lf 22541129293831)) (node (lf 15771984011) (lf 981890277923356696) (lf 15771984011) (lf 15771984011)) (node (lf 14027448465) (lf 14965735436) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 747672307484622856) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059465) (lf 864786796906020910) (lf 7785087024) (lf 114908697059465)) (node (lf 4093943829) (lf 981870487116922908) (lf 4093943829) (lf 4093943829)) (node (lf 135804116164807) (lf 122608163455012) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056415) (lf 945830696323792904) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 981901280086278228) (lf 909835981346619448) (lf 3959644179)) (node (lf 8389107741) (lf 927837187193028654) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 882803389875388466) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 801722100888141844) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627507527822) (lf 8855274904083629555728) (lf 972892982192259152) (lf 8191210140627507527822)) (node (lf 180325276237892) (lf 9298140911126400680014) (lf 180325276237892) (lf 180325276237892)) (node (lf 68727060930667) (lf 945866978798223434) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490139) (lf 7674755343157132083220) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 118758396182564) (lf 1204357)) (node (lf 417827) (lf 1080943082923098128) (lf 417827) (lf 417827)) (node (lf 15906513099) (lf 1135039055815114848) (lf 15906513099) (lf 15906513099)) (node (lf 7584211047) (lf 122609506091088) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 107215269134360) (lf 129756868476964) (lf 5033517067)) (node (lf 1071961176664227982) (lf 6715371533333206204444) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056162730178) (lf 860278798225293332) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599019) (lf 765686707202113544) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 927848737836482614) (lf 115456506216496) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 8855256902879259574312) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 122610311200804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248952513) (lf 115454224138252) (lf 17248952513) (lf 17248952513))) (node (node (lf 51131384569869) (lf 702640708586242064) (lf 129750157590584) (lf 51131384569869)) (node (lf 1581121) (lf 9298023804341949300790) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 14497079352) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 81367618945044) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 129749620228132) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 927833887449874456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 882810539452432392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 1062970465587028060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1140973575) (lf 927831143905607708) (lf 91267250192422) (lf 1140973575)) (node (lf 3959840787) (lf 8043564128240474112028) (lf 3959840787) (lf 3959840787)) (node (lf 12544308438262509879316) (lf 1004413777510744084) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792889672658419772) (lf 891787497708126216) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 116558232961156) (lf 1080966176089964602) (lf 972885283597484082) (lf 116558232961156)) (node (lf 32439015923739) (lf 9298086847040151207976) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839492374438441861148) (lf 105014769418282) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3326221) (lf 103358120001548) (lf 3326221) (lf 3326221))) (node (node (lf 990895282853224602) (lf 702640713149677584) (lf 972888583340376132) (lf 990895282853224602)) (node (lf 614467) (lf 9298113878533520130106) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 891820491177246788) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 7748434233061047418900) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 878287698908119056) (lf 115454224302116) (lf 4765048839)) (node (lf 10920724719606218145800) (lf 864791188308672536) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6510223439) (lf 105012488208392) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 666607514862911496) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854089) (lf 927848736896958504) (lf 97860293378096) (lf 26939175854089)) (node (lf 4094058533) (lf 9298023790048298139676) (lf 4094058533) (lf 4094058533)) (node (lf 990910679573102740) (lf 81371645861908) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007727) (lf 972885280778911752) (lf 1007727) (lf 1007727))) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 118759872757816) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 7084387489496965791790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 107758515421232) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 118760543928332) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 7822203192758487072784) (lf 8117504250012521594950) (lf 1319063)) (node (lf 127008023109831) (lf 8855419045659984740416) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 909835982755938374) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 7674692292762348781588) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2751602697) (lf 981874338628845584) (lf 107759924707364) (lf 2751602697)) (node (lf 15839232170) (lf 954876376337989656) (lf 15839232170) (lf 15839232170)) (node (lf 1728595) (lf 107758515421196) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 846751500763168776) (lf 2023655) (lf 2023655))) (node (node (lf 114358941237384) (lf 927848737299611694) (lf 891820483057057840) (lf 114358941237384)) (node (lf 11363464596172407341076) (lf 1134992876326617116) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 9076798002144061571222) (lf 108864469516324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023615) (lf 990866692597579784) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 116561319559252) (lf 1062958370958917688) (lf 10537361547)) (node (lf 12685107357) (lf 8855392014166615818286) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 1004423675128807474) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 891794094777729044) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 8043645186436697161744) (lf 118761215393872) (lf 4362346525)) (node (lf 1663051) (lf 963886874932985940) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 990902975072010314) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342685) (lf 972891878654083092) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 882798990016725028) (lf 1204359)) (node (lf 10773348921001831055364) (lf 783712100156669976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832771269) (lf 120959097626716) (lf 14832771269) (lf 14832771269)) (node (lf 16175194347) (lf 1004423677276291154) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 117660831105048) (lf 91263223595046) (lf 13624369291)) (node (lf 62125695688745) (lf 7822176177757792567324) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206034056095482002) (lf 105013292957716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 882780298319101960) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946329107) (lf 107214598307894) (lf 120954064437296) (lf 1946329107)) (node (lf 3825655849) (lf 837761896110571560) (lf 3825655849) (lf 3825655849)) (node (lf 53332555817045) (lf 12818743332) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227907) (lf 7784923148) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 837748699420622864) (lf 882808888842813500) (lf 85837127663781805736280076)) (node (lf 70922862534689) (lf 9298113876334496874550) (lf 70922862534689) (lf 70922862534689)) (node (lf 1876165) (lf 129757338239032) (lf 1876165) (lf 1876165)) (node (lf 3375425) (lf 909808493555744788) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 882803388063301668) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1080956277062172696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967755) (lf 909801897895477256) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488510795824) (lf 122610311397468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956875) (lf 981891931620196380) (lf 936842186350526506) (lf 9731956875)) (node (lf 133603213631667) (lf 7084369465202851627036) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785989) (lf 945860935041040404) (lf 121510330785989) (lf 121510330785989)) (node (lf 139105067049149) (lf 118756383064072) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3691192343) (lf 927848738507571264) (lf 8117459203021131530290) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 8855392010868080934952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 936842187357421610) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 115454224302092) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 6715371526736136437776) (lf 972892981386952772) (lf 270359)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 1892521) (lf 936856487451033668) (lf 1892521) (lf 1892521)) (node (lf 3375433) (lf 882786895388934164) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355786375) (lf 819744752043212816) (lf 7785087012) (lf 13355786375)) (node (lf 32438747488267) (lf 1135007169977434136) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750412305) (lf 122605478772748) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 7231790284410349322248) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 107213658783784) (lf 107756703383600) (lf 44533509398541)) (node (lf 7852154917) (lf 9298086840443081441308) (lf 7852154917) (lf 7852154917)) (node (lf 65426780905495) (lf 12818186276) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138689183988937637950) (lf 972886380290555912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345598996) (lf 981897981551394894) (lf 891820483057057848) (lf 10330428900450345598996)) (node (lf 4362575931) (lf 9297996778346138517550) (lf 4362575931) (lf 4362575931)) (node (lf 12987084341976450695248) (lf 122610311200816) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440927) (lf 118761349333004) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 8855220860888101011472) (lf 118760544305222) (lf 1269911)) (node (lf 963883583311200390) (lf 9298239982621621616704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726059) (lf 990900776048754758) (lf 15906726059) (lf 15906726059)) (node (lf 3162451) (lf 7674728321559367811092) (lf 3162451) (lf 3162451)))) (node (node (node (lf 92918464454789) (lf 1080953530431176720) (lf 108859436351524) (lf 92918464454789)) (node (lf 1933500) (lf 981901273039798296) (lf 1933500) (lf 1933500)) (node (lf 63228026216531) (lf 122609505796108) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 118756382900232) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 95663954444323) (lf 990899676335603760) (lf 3422724115)) (node (lf 31339772796967) (lf 7084333443002902364200) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564376788) (lf 111057050353700) (lf 14564376788) (lf 14564376788)) (node (lf 2105473) (lf 846758097832804364) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 117660831187030) (lf 1062960569982206008) (lf 14698111123)) (node (lf 16980123837) (lf 981880382721572910) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 107764957872184) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 118757188206612) (lf 3359023) (lf 3359023))) (node (node (lf 6509830169) (lf 8043708236831480463376) (lf 118761349611602) (lf 6509830169)) (node (lf 12175328513094792527882) (lf 8855419056655101018196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484331) (lf 111063493148746) (lf 16980484331) (lf 16980484331)) (node (lf 3440993) (lf 972892978165727252) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 118757188861972) (lf 286725)) (node (lf 12953329821) (lf 8855391997673941401616) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 981902372954128470) (lf 15772377291) (lf 15772377291)) (node (lf 1974509) (lf 118761215221840) (lf 1974509) (lf 1974509))) (node (node (lf 92368641532038) (lf 107213658325016) (lf 990906273405468708) (lf 92368641532038)) (node (lf 96218744414351) (lf 1080981565829988376) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 122610311200780) (lf 133605092925651) (lf 133605092925651)) (node (lf 2105561) (lf 747672308692598792) (lf 2105561) (lf 2105561))) (node (node (lf 12013707411) (lf 1080971124630487086) (lf 108859436351536) (lf 12013707411)) (node (lf 65424633159703) (lf 9297942731852075089960) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 115455096930340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 3221520396) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 1135026965952036954) (lf 990907372917112888) (lf 1286173)) (node (lf 516155) (lf 9298239972726016966702) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 111057050353720) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 747678905762365460) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3539313) (lf 103358119936036) (lf 1597579)) (node (lf 100617059377319) (lf 85768349646872) (lf 100617059377319) (lf 100617059377319)) (node (lf 120960239354052) (lf 105012487553032) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943791) (lf 120960775348316) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 138551552344088) (lf 801732000922091558) (lf 9887580933094851559428)) (node (lf 62126769446953) (lf 9297915703657241051164) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135158341) (lf 882810540257738772) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 74774575710216) (lf 2072701) (lf 2072701))) (node (node (lf 5704458261) (lf 878307492936286266) (lf 936846584397103154) (lf 5704458261)) (node (lf 4362543145) (lf 7896071247040891846696) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605853) (lf 936839988334166054) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211529) (lf 3758489612) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730843) (lf 1080943082922508304) (lf 972888582803505212) (lf 121508719730843)) (node (lf 106115624304800) (lf 7822284280641524072506) (lf 106115624304800) (lf 106115624304800)) (node (lf 1958119) (lf 882808887433527356) (lf 1958119) (lf 1958119)) (node (lf 3522881) (lf 1062930883168043028) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 990889780730806308) (lf 13221568645)) (node (lf 31339370061863) (lf 927837185984806936) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532684431) (lf 1004418174752014344) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194321) (lf 74769206706184) (lf 16175194321) (lf 16175194321))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 118758664765482) (lf 13892706443)) (node (lf 1089971177395601554) (lf 9297996768450533867548) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311307415701) (lf 990873288258060308) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445872513899808129212) (lf 7305757404690416893960) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 981890282822516800) (lf 945853786067976242) (lf 14429642899)) (node (lf 103916399583387) (lf 1080956277062631464) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053717661) (lf 122606955954218) (lf 139103053717661) (lf 139103053717661)) (node (lf 3424537) (lf 118759872757772) (lf 3424537) (lf 3424537))) (node (node (lf 516123) (lf 756683908678221840) (lf 118760410087492) (lf 516123)) (node (lf 15369674949) (lf 8855392024062220468288) (lf 15369674949) (lf 15369674949)) (node (lf 131956832239784) (lf 990899676537126980) (lf 131956832239784) (lf 131956832239784)) (node (lf 3244363) (lf 118757188370452) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 891820483057057828) (lf 13356032135)) (node (lf 15772016811) (lf 927847081589604376) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 105015306240012) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329415253) (lf 972858892499451912) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 82209907429036952849072140) (lf 878301994572759086) (lf 14495973424) (lf 82209907429036952849072140)) (node (lf 3825508373) (lf 9298113862040845713436) (lf 3825508373) (lf 3825508373)) (node (lf 119311441748119) (lf 12818251812) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105535) (lf 8117504215927661133832) (lf 2105535) (lf 2105535))) (node (node (lf 1946378259) (lf 1135020366734786638) (lf 990899676335603768) (lf 1946378259)) (node (lf 4362575901) (lf 864786792409727022) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 122607492333618) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 120954064437260) (lf 3309861) (lf 3309861))) (node (node (lf 1826967) (lf 7084387473004291375120) (lf 990910678834053194) (lf 1826967)) (node (lf 4765294601) (lf 963883576398102606) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 122608835002438) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 972886381095862292) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 91263223513124) (lf 77978150488493595035746308)) (node (lf 303139) (lf 981863890047156240) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 1080983764853325914) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2072813) (lf 1062963868517261392) (lf 2072813) (lf 2072813))) (node (node (lf 1812045835) (lf 107214597963800) (lf 1062964968028782628) (lf 1812045835)) (node (lf 855780147877691534) (lf 131948912312344) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 14966226956) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 7748380183268449107976) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 864791194952532022) (lf 990906273405468720) (lf 12013756563)) (node (lf 135801968418983) (lf 7822239234749645635624) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 14967046180) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050817) (lf 108856349065228) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 138551552344160) (lf 129756868476984) (lf 33537050976269)) (node (lf 1564859) (lf 8043645207327418089526) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 115461539381304) (lf 7852630117) (lf 7852630117)) (node (lf 3277113) (lf 6936741465019331723284) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3309943) (lf 114354578391076) (lf 1089541)) (node (lf 127005875314855) (lf 819747494782369816) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137731780) (lf 105012487651336) (lf 129757137731780) (lf 129757137731780)) (node (lf 8855513644349823500462) (lf 14497079412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206980094371930116) (lf 878301993364799516) (lf 118758396330022) (lf 1206980094371930116)) (node (lf 11216124835161333628944) (lf 7600842270470639566876) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 51132995510293) (lf 1004411578487455764) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329235005) (lf 801715508247674888) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85771907383428) (lf 981891933633462330) (lf 97864319959090) (lf 85771907383428)) (node (lf 11511056563710617518104) (lf 9298023796645367906344) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725718556701) (lf 91267250511910) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195149) (lf 97860293378060) (lf 3195149) (lf 3195149))) (node (node (lf 121508719730837) (lf 7084252365015470014480) (lf 990895279899902012) (lf 121508719730837)) (node (lf 1597507) (lf 9298023806540972556346) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 990896933999181884) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 7231925398996240449556) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 113260637044803) (lf 108856349229092) (lf 2617319431)) (node (lf 26940786647049) (lf 95663954444312) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125265038) (lf 1004423672310235144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837136) (lf 666607514057605128) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1187857) (lf 864783491727163427) (lf 7674737340853250474026) (lf 1187857)) (node (lf 3825623077) (lf 8043645193033766928412) (lf 3825623077) (lf 3825623077)) (node (lf 990910679573217428) (lf 1062972117538930708) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1056887) (lf 846751504521461768) (lf 1056887) (lf 1056887))) (node (node (lf 963870385950048390) (lf 107215269396544) (lf 882808885621522488) (lf 963870385950048390)) (node (lf 138001260109979) (lf 7600878309163263246382) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 14965735472) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 118760409694220) (lf 3391773) (lf 3391773))) (node (node (lf 778255) (lf 6862972500923845558288) (lf 972888583474593862) (lf 778255)) (node (lf 5839118407) (lf 8855401031261475225664) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 107764958265412) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 7231970434992514236436) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2751537157) (lf 927848735286345744) (lf 118760409694244) (lf 2751537157)) (node (lf 8633913991695749628042) (lf 105559559241752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178595473) (lf 105015977410572) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986667575) (lf 74770012209160) (lf 7986667575) (lf 7986667575))) (node (node (lf 114909770817673) (lf 864786790463569966) (lf 118759872757808) (lf 114909770817673)) (node (lf 7852236837) (lf 8855419025868775440412) (lf 7852236837) (lf 7852236837)) (node (lf 118211661586583) (lf 107764957872164) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056383) (lf 990910674404868104) (lf 2056383) (lf 2056383))) (node (node (lf 3959644171) (lf 116554675683363) (lf 936857579513495608) (lf 3959644171)) (node (lf 12953559227) (lf 8855364992568851546158) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 936846585403932722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 81367618846740) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 7600923328666862616592) (lf 8117513262709334491216) (lf 1318945)) (node (lf 180324605132808) (lf 1080977167783559246) (lf 180324605132808) (lf 180324605132808)) (node (lf 68727060930661) (lf 118760812568650) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178845) (lf 972888580119150612) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1062940778772611108) (lf 1335429)) (node (lf 1368227) (lf 1134986279256850448) (lf 1368227) (lf 1368227)) (node (lf 14832722117) (lf 107764958093380) (lf 14832722117) (lf 14832722117)) (node (lf 7584211023) (lf 118761349439570) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 113262784528408) (lf 14496464932) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 6862945485923151052828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8043744303020015894674) (lf 1004393986301149204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599003) (lf 7674611221371986198536) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 954870335600754742) (lf 120960775323696) (lf 1220629)) (node (lf 1107989974220062870) (lf 9297978760649094119464) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029609626) (lf 129755190755364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 14495809548) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 756683904919994384) (lf 7305793462074738245692) (lf 85835946946058649289785356)) (node (lf 35738222010417) (lf 8855364996966898057270) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564517) (lf 14496292920) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 846758097833033748) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 7785021476) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 954855485616750616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 882780300131205128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926083956785) (lf 1062972122370768988) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 972886382303821862) (lf 3154255887)) (node (lf 7718002739) (lf 783712103512260636) (lf 7718002739) (lf 7718002739)) (node (lf 121510599237843) (lf 936853735786283028) (lf 121510599237843) (lf 121510599237843)) (node (lf 114852675792889672658288700) (lf 909801896486043656) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 954848892909928580) (lf 1080971125435793466) (lf 8117450195821876772914) (lf 954848892909928580)) (node (lf 67623924949035) (lf 7896161319033439420456) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853205) (lf 122606955462698) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 107756703383564) (lf 3375377) (lf 3375377))) (node (node (lf 990895282651873428) (lf 8855139796094808195088) (lf 972891881875308612) (lf 990895282651873428)) (node (lf 680003) (lf 7822347334334842257472) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 891820484734795844) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 972875385979420692) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 878294295977984016) (lf 14495973412) (lf 9597689991)) (node (lf 11342766217) (lf 954863182198259736) (lf 11342766217) (lf 11342766217)) (node (lf 7583965263) (lf 74774576095240) (lf 7583965263) (lf 7583965263)) (node (lf 7986896979) (lf 6567707497755597504520) (lf 7986896979) (lf 7986896979))) (node (node (lf 26939175837705) (lf 954870334661230632) (lf 936846584397054000) (lf 26939175837705)) (node (lf 4094058517) (lf 8043708243428550230044) (lf 4094058517) (lf 4094058517)) (node (lf 1761367) (lf 122605479559188) (lf 1761367) (lf 1761367)) (node (lf 1007711) (lf 8117450172732132589576) (lf 1007711) (lf 1007711))) (node (node (lf 31338296188937) (lf 1135014321366990912) (lf 990895278289027128) (lf 31338296188937)) (node (lf 9224227824150619963546) (lf 7822257252446690033710) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 111063492804656) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 118761215098892) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 7895990169053459496976) (lf 936857581929496646) (lf 1319055)) (node (lf 118211393151111) (lf 9298140903429819285568) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 945864779774967878) (lf 16040960235) (lf 16040960235)) (node (lf 3490127) (lf 7748479269057321205780) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2751668233) (lf 981891930814890000) (lf 936857579513495588) (lf 2751668233)) (node (lf 1933482) (lf 113256140750872) (lf 1933482) (lf 1933482)) (node (lf 50033618231379) (lf 108858027065356) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023639) (lf 882780298319003656) (lf 2023639) (lf 2023639))) (node (node (lf 114359947894926) (lf 963865988708352046) (lf 936856480001851440) (lf 114359947894926)) (node (lf 11363716799950966112292) (lf 9298239962830412316700) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 9076798002144061472918) (lf 108858027065380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1958111) (lf 81366276538380) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 1080980469741125716) (lf 108859436351544) (lf 12550643867)) (node (lf 16980091067) (lf 9298113871936450363438) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 105015306780722) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 909808493555646484) (lf 3195179) (lf 3195179))) (node (node (lf 6509830173) (lf 864770299735310352) (lf 990906275016179792) (lf 6509830173)) (node (lf 50033081278475) (lf 8855401042256591503444) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441600868452) (lf 1004423676739420234) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3318163) (lf 8117504222524730900500) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 909820588183601188) (lf 1335431)) (node (lf 1368103) (lf 819740897712504856) (lf 1368103) (lf 1368103)) (node (lf 15906513093) (lf 105012487356424) (lf 15906513093) (lf 15906513093)) (node (lf 16175194343) (lf 1062964968028889170) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 10939531288) (lf 882796790993518630) (lf 13624500363)) (node (lf 35737416622097) (lf 7895963154052764991516) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 860285395295158292) (lf 1744981) (lf 1744981)) (node (lf 16846250203) (lf 891787497708060680) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946361877) (lf 1080963977066709046) (lf 129750157590576) (lf 1946361877)) (node (lf 3825655833) (lf 8855274917277769089064) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057755) (lf 7785406500) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260675) (lf 91263223513100) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663780156267462668) (lf 864770297587499024) (lf 7674737350748855124028) (lf 85837127663780156267462668)) (node (lf 96716463925156082222497824) (lf 8855401025763917086774) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676933) (lf 12818743352) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 936830091722620948) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 891810587452260388) (lf 2483200005)) (node (lf 1384489) (lf 1134999473395925016) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 1004413776705437704) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991998988336) (lf 129755190820972) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 9731956871) (lf 89620667432988) (lf 801734195918815274) (lf 9731956871)) (node (lf 133602945163411) (lf 7822239228152575868956) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785941) (lf 945837291984273428) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304224522429) (lf 990866690986672136) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838675991) (lf 954870336271843392) (lf 891810590539431986) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 9298113868637915480104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 122610043404330) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 14495973388) (lf 3490065) (lf 3490065))) (node (node (lf 270351) (lf 6862945479326081286160) (lf 8117513256112264724548) (lf 270351)) (node (lf 1728707) (lf 9298086860234290741312) (lf 1728707) (lf 1728707)) (node (lf 1974501) (lf 936856481008582724) (lf 1974501) (lf 1974501)) (node (lf 3424585) (lf 891794094777892884) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208351879) (lf 878301992559493136) (lf 936852081955274788) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 864793387331960856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434513) (lf 12818087948) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 7305577260705321746440) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398537) (lf 1080956280485314600) (lf 108856349229104) (lf 44533509398537)) (node (lf 7852154901) (lf 7896161312436369653788) (lf 7852154901) (lf 7852154901)) (node (lf 12618104422856248672278) (lf 6375735332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105595) (lf 891787500795248648) (lf 2105595) (lf 2105595))) (node (node (lf 10330428896601853558792) (lf 113260637192270) (lf 909834881834975288) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 7600923345159537033262) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600452128) (lf 129755190755376) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490079) (lf 115456506216460) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 9297942718657935556624) (lf 990900777458040902) (lf 1269903)) (node (lf 1035941177349128326) (lf 8043735292514105196622) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 1004423676470984774) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 7748515297854340235284) (lf 3227987) (lf 3227987)))) (node (node (node (lf 756683911430455428) (lf 1080971122617221136) (lf 936859778536783908) (lf 756683911430455428)) (node (lf 1433647) (lf 116554675683352) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 115455096930316) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 990866690986508296) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 95668451147822) (lf 107759924707376) (lf 5570207763)) (node (lf 65424767508519) (lf 7600842277067709333544) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 122609103093796) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 882786895388639244) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 1080981571400237142) (lf 111058459639864) (lf 12550627467)) (node (lf 139101174472861) (lf 8855419035764380090414) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892547) (lf 107758515421240) (lf 1892547) (lf 1892547)) (node (lf 3440943) (lf 990873288056274964) (lf 3440943) (lf 3440943))) (node (node (lf 4362346513) (lf 927820694518611984) (lf 990907374527807570) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 9298140914424935563348) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941739) (lf 111058459811914) (lf 1941739) (lf 1941739)) (node (lf 3473761) (lf 8117513229723985657876) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3228003) (lf 990873289667346452) (lf 90119)) (node (lf 12953329809) (lf 9298113855443775946768) (lf 12953329809) (lf 12953329809)) (node (lf 14698504331) (lf 9298140915524447191126) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 122610043715664) (lf 16980484325) (lf 16980484325))) (node (node (lf 92368641532036) (lf 95668450738200) (lf 1062963868517138468) (lf 92368641532036)) (node (lf 131403384971431) (lf 1135024762163740696) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 129749620613132) (lf 118211795902611) (lf 118211795902611)) (node (lf 17181884632) (lf 7231871349203642138632) (lf 17181884632) (lf 17181884632))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 118760812396592) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 6863008542915004121128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 122609640030244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657838145) (lf 97859890610188) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944730714125) (lf 131952334995552) (lf 1062964968028782648) (lf 15944730714125)) (node (lf 516151) (lf 7084387493895012302902) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 122609103093816) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 8117315071340380995604) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3277173) (lf 107756703318052) (lf 1335443)) (node (lf 96218610196615) (lf 1080949679992307736) (lf 96218610196615) (lf 96218610196615)) (node (lf 129756332376260) (lf 74773166325768) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040911055) (lf 122610312216668) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206973497100812292) (lf 878294296783290396) (lf 882796790993584166) (lf 1206973497100812292)) (node (lf 62125695639569) (lf 6715398554930970476572) (lf 62125695639569) (lf 62125695639569)) (node (lf 46734814781461) (lf 882786897200971796) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926889558109) (lf 801715504221143048) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5704491029) (lf 927843788759089210) (lf 118759201636402) (lf 5704491029)) (node (lf 4362543129) (lf 8043645199630836695080) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 122610043371558) (lf 68725987057749) (lf 68725987057749)) (node (lf 3260681) (lf 14495907852) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638229) (lf 1134986279256260624) (lf 8117477222917199183932) (lf 103914654638229)) (node (lf 140750441922748) (lf 8043645209526441345082) (lf 140750441922748) (lf 140750441922748)) (node (lf 2023655) (lf 909832140706365500) (lf 2023655) (lf 2023655)) (node (lf 3547567) (lf 81371645476884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 97864319909924) (lf 13221666949)) (node (lf 26940786663433) (lf 954858784151683096) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 118756383383560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248952557) (lf 74770548883464) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 878297596123529256) (lf 1062942977796014122) (lf 11745222791)) (node (lf 1089973376418857106) (lf 7600923335263932383260) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330671253) (lf 1004423673115541524) (lf 121510330671253) (lf 121510330671253)) (node (lf 1139548160517701820) (lf 7674692286165279014920) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12282159239) (lf 981890277923381312) (lf 118759202127922) (lf 12282159239)) (node (lf 138001394393259) (lf 1134999473396383784) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 105015306240048) (lf 16980353181) (lf 16980353181)) (node (lf 3473689) (lf 990895278289027084) (lf 3473689) (lf 3473689))) (node (node (lf 778267) (lf 8855193839290336739344) (lf 990899677946413124) (lf 778267)) (node (lf 14295801989) (lf 9298113881832055013440) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 1004423676336767044) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 990873288056438804) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 864770297789153296) (lf 909834881834975268) (lf 1122313)) (node (lf 12550758539) (lf 954868679756480536) (lf 12550758539) (lf 12550758539)) (node (lf 12396716473473078771728) (lf 97862910623756) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389566549) (lf 8117233999950018412552) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907429036952849072136) (lf 837765199141748782) (lf 120952453529648) (lf 82209907429036952849072136)) (node (lf 7852204069) (lf 963856088607408156) (lf 7852204069) (lf 7852204069)) (node (lf 135804250415303) (lf 14965735460) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 936823497069035528) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 1135020368882270286) (lf 1062957271447273528) (lf 3959660571)) (node (lf 8389140541) (lf 8855301942174068244526) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 1004406082942500914) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 747678904554389524) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 7822257235954015617040) (lf 1062968272872112202) (lf 1564815)) (node (lf 5436399625) (lf 9298122896727891165262) (lf 5436399625) (lf 5436399625)) (node (lf 9224444023324234301610) (lf 936859779543466058) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 8117459186528457113620) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 936839987327189028) (lf 1106053)) (node (lf 319523) (lf 8855419019271705673744) (lf 319523) (lf 319523)) (node (lf 14027415749) (lf 1135026961187078234) (lf 14027415749) (lf 14027415749)) (node (lf 1957999) (lf 114362028032080) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 107214866432024) (lf 115456506216484) (lf 2885787659)) (node (lf 1071961176664260774) (lf 138546787385368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 105013292859412) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 972868788104249352) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 878307492667850806) (lf 114356994572336) (lf 14161240211)) (node (lf 855784546461073558) (lf 7896026211044618059816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675210) (lf 120959097602084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 111055640756236) (lf 2105585) (lf 2105585))) (node (node (lf 51129237020685) (lf 1135039058432458864) (lf 14496464952) (lf 51129237020685)) (node (lf 1564855) (lf 864791190456238134) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 115455096930360) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 765693308298412052) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3449251) (lf 14495907876) (lf 872488965)) (node (lf 100617059360903) (lf 837761893560287256) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 105012487716872) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 14496464991) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 878304192388087836) (lf 990883183661088806) (lf 1171471)) (node (lf 1466419) (lf 7822203199355556839452) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 909832138022010900) (lf 64327672045589) (lf 64327672045589)) (node (lf 68726792364093) (lf 846751500763332616) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 954848892909928580) (lf 102265520914490) (lf 846774594265645106) (lf 954848892909928580)) (node (lf 1531963) (lf 927833888658145320) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 122606687518758) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3244301) (lf 118759201587212) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413228692) (lf 7822122127965194256400) (lf 972886384317087812) (lf 846764701413228692)) (node (lf 565315) (lf 954865382027067450) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 990895278490615868) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 7305712375291212873748) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 107212047581200) (lf 111055640920100) (lf 4764803079)) (node (lf 31338833158153) (lf 1080959575597105176) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 1062924286098661384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 6124985639985762959368) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 864783491928686632) (lf 909820591002435626) (lf 9346855575561)) (node (lf 3825623061) (lf 864776896805077020) (lf 3825623061) (lf 3825623061)) (node (lf 972894631594852500) (lf 81371645599764) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1056879) (lf 7674728314962298044424) (lf 1056879) (lf 1056879))) (node (node (lf 31337759301653) (lf 1080969474624847936) (lf 891816085010481208) (lf 31337759301653)) (node (lf 7010609527555859234970) (lf 819750796135940142) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 105015977410608) (lf 778331) (lf 778331)) (node (lf 3440925) (lf 107759924707340) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614215221262) (lf 7084333429808762830864) (lf 7748569368537659473990) (lf 86441664369572614215221262)) (node (lf 6912860231) (lf 9298122889031309770816) (lf 6912860231) (lf 6912860231)) (node (lf 7315742763) (lf 107759924928580) (lf 7315742763) (lf 7315742763)) (node (lf 3408207) (lf 7305757411287486660628) (lf 3408207) (lf 3408207)))) (node (node (node (lf 22541666230281) (lf 954870333050617872) (lf 990899676335603748) (lf 22541666230281)) (node (lf 15906349227) (lf 1080969471201902616) (lf 15906349227) (lf 15906349227)) (node (lf 16174948497) (lf 103360468844556) (lf 16174948497) (lf 16174948497)) (node (lf 13798700558169410289718) (lf 801715503818375176) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 87970662170760) (lf 878307492130979886) (lf 990895278289027120) (lf 87970662170760)) (node (lf 7852236821) (lf 9298140883638609985564) (lf 7852236821) (lf 7852236821)) (node (lf 9076798002144061571270) (lf 107758515421220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023663) (lf 1062968268442927112) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 116559172075604) (lf 118760543928376) (lf 6107389979)) (node (lf 106115557187741) (lf 9298086850338686091310) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 990896933328093234) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 846758097832935444) (lf 3424553) (lf 3424553))) (node (node (lf 2214830105) (lf 7822284257551779889168) (lf 945870278742392912) (lf 2214830105)) (node (lf 180325276237832) (lf 1135020364117311566) (lf 180325276237832) (lf 180325276237832)) (node (lf 1639371844329750628) (lf 122610043666506) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244381) (lf 909808496374530068) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 91267250044964) (lf 1597573)) (node (lf 1400995) (lf 9298239956233342550032) (lf 1400995) (lf 1400995)) (node (lf 15906463941) (lf 115461539487826) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 122610043732050) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 116561319460888) (lf 120954064437284) (lf 13624270987)) (node (lf 35737416622121) (lf 7084306414808068325404) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929188018558074372242) (lf 860280997248581652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980598971) (lf 801715503818473480) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677893651) (lf 963877534855512118) (lf 129756868476976) (lf 1677893651)) (node (lf 9076653868811560468630) (lf 7084387486198430908456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 129749620613156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 120952453365772) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 783705503086870544) (lf 7674728343549600366652) (lf 85837127537679366701088780)) (node (lf 35737953509409) (lf 7896161326730020814902) (lf 35737953509409) (lf 35737953509409)) (node (lf 6778560549) (lf 120952655151160) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 882786895388868628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 97860293378084) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 963862685005709336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644899552838074382) (lf 891787499385962504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577380161132323242064) (lf 120959097798748) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301739535) (lf 954870333855924252) (lf 972891879862042662) (lf 5301739535)) (node (lf 92487031319406406267060242) (lf 8855220867485170778140) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311307530437) (lf 936830092729516052) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672121417788) (lf 936823494652919816) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 116558702747780) (lf 1135014320964337722) (lf 882803391284674610) (lf 116558702747780)) (node (lf 94902964506261946789871642) (lf 8043735271623384268840) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766869) (lf 882810541734133802) (lf 139103053766869) (lf 139103053766869)) (node (lf 3408145) (lf 108856349229068) (lf 3408145) (lf 3408145))) (node (node (lf 990895282853224596) (lf 9297861653864642740240) (lf 8117504248913009967172) (lf 990895282853224596)) (node (lf 1614019) (lf 8043708263219759530048) (lf 1614019) (lf 1614019)) (node (lf 1974503) (lf 909834889686761540) (lf 1974503) (lf 1974503)) (node (lf 3293511) (lf 801722105317441556) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 120952453529636) (lf 10134560903)) (node (lf 11342758024) (lf 100062001020952) (lf 11342758024) (lf 11342758024)) (node (lf 5436465169) (lf 122604674252808) (lf 5436465169) (lf 5436465169)) (node (lf 7718199347) (lf 666607515399782408) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 963877533915988008) (lf 97864319909936) (lf 44531361882121)) (node (lf 7852236851) (lf 927827291588378652) (lf 7852236851) (lf 7852236851)) (node (lf 65426781003847) (lf 105014500835364) (lf 65426781003847) (lf 65426781003847)) (node (lf 974959) (lf 882780301540491272) (lf 974959) (lf 974959))) (node (node (lf 84626873552489231146975240) (lf 963883583041880142) (lf 1062952873400696888) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 837765194645454894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 14496292912) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 990906273405468684) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 8043564121643404345360) (lf 945864781184254022) (lf 1564833)) (node (lf 127007486173319) (lf 1080969471202164800) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846266603) (lf 1004418178912763974) (lf 16846266603) (lf 16846266603)) (node (lf 3539279) (lf 8117414150532183326740) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79790579942186610048679940) (lf 89619862126608) (lf 118760543928356) (lf 79790579942186610048679940)) (node (lf 15839232170) (lf 1080977167783411736) (lf 15839232170) (lf 15839232170)) (node (lf 47834460741651) (lf 111057050353676) (lf 47834460741651) (lf 47834460741651)) (node (lf 2023607) (lf 891787497707962376) (lf 2023607) (lf 2023607))) (node (node (lf 936836693155233928) (lf 963877534318641198) (lf 945863679390810160) (lf 936836693155233928)) (node (lf 11363716799950966112276) (lf 6715398561528040243240) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798001593970114710) (lf 122608834625572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958079) (lf 81367081844748) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 1135023667417153620) (lf 945866977925742648) (lf 14698127515)) (node (lf 139100906021021) (lf 8855401021365870575662) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 122607492825138) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 936830091722522644) (lf 3309867) (lf 3309867))) (node (node (lf 2214797329) (lf 8855301925681393827856) (lf 1062963869054238800) (lf 2214797329)) (node (lf 12175328519692063694914) (lf 9298122900026426048596) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177963) (lf 1062960569982378058) (lf 16175177963) (lf 16175177963)) (node (lf 3375457) (lf 8707800032884510294036) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 118758664650788) (lf 1597575)) (node (lf 30239724216359) (lf 864776894657298456) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611409) (lf 74773166129160) (lf 15906611409) (lf 15906611409)) (node (lf 16175194319) (lf 1062972121699680338) (lf 16175194319) (lf 16175194319))) (node (node (lf 909820593553129611) (lf 13087014936) (lf 936839987327270950) (lf 909820593553129611)) (node (lf 62126769446959) (lf 8043537106642709839900) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995625029) (lf 1004400583371014164) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250171) (lf 936823494652854280) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190542357) (lf 1080971125167358006) (lf 846774590507515954) (lf 46731190542357)) (node (lf 35737953558569) (lf 9297996775047603634216) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 14966226980) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 118758396182540) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 954842291477086224) (lf 972886383780216892) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 981884780768084022) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798663) (lf 7785406520) (lf 7986798663) (lf 7986798663)) (node (lf 3440961) (lf 945837291111579668) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 936846584397053988) (lf 4630683653)) (node (lf 26940786663461) (lf 819750793317302296) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967695) (lf 936823495659749384) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323012656) (lf 129750157590623) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11745239183) (lf 107212853477404) (lf 801734199945347114) (lf 11745239183)) (node (lf 133603213598867) (lf 819740900531290140) (lf 133603213598867) (lf 133603213598867)) (node (lf 117112149942421) (lf 1004418175557320724) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127525053) (lf 1062924286098341896) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5838659603) (lf 963875884313002048) (lf 909824989048946738) (lf 5838659603)) (node (lf 94905178124557991190806554) (lf 963862685677174824) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053766813) (lf 990885382885965866) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522833) (lf 120952453529612) (lf 3522833) (lf 3522833))) (node (node (lf 778273) (lf 7084306408210998558736) (lf 945863681672626244) (lf 778273)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 16175112361) (lf 945863680263340100) (lf 16175112361) (lf 16175112361)) (node (lf 3457353) (lf 909808493555810324) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 118759872757796) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 954865381221548056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7584096337) (lf 6375637004) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 7453151213295266594824) (lf 16846315699) (lf 16846315699))) (node (node (lf 82208726765350394861289480) (lf 1080971124227833896) (lf 111055640920112) (lf 82208726765350394861289480)) (node (lf 4094107685) (lf 8043735265026314502172) (lf 4094107685) (lf 4094107685)) (node (lf 12618104422856248573974) (lf 105015306240036) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105591) (lf 972888579313844232) (lf 2105591) (lf 2105591))) (node (node (lf 10330428900450345598984) (lf 113262784675918) (lf 936856480001851448) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 7822284274044454305838) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695200) (lf 12818743344) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522847) (lf 120960775323660) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 7084369458605781860368) (lf 972891882277961802) (lf 1564827)) (node (lf 1035945575395639430) (lf 954876377143345230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1062958370959122502) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 972885281584218132) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79174032212100) (lf 1134996725959720976) (lf 118760812396580) (lf 79174032212100)) (node (lf 26941189349415) (lf 1080980466318344216) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438002440724053245970) (lf 122609640030220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1062924286098178056) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570453523) (lf 95663954616366) (lf 936857579513495600) (lf 5570453523)) (node (lf 30239992635415) (lf 7822203205952626606120) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 114362027737124) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067553) (lf 945837291111350284) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 119857706958938) (lf 118761215098936) (lf 14698111115)) (node (lf 16980091037) (lf 9298140893534214635566) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 122608700391480) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 1062930883167944724) (lf 3522863) (lf 3522863))) (node (node (lf 6509830161) (lf 8855364976076177129488) (lf 120960775520348) (lf 6509830161)) (node (lf 14698537163) (lf 1080980466318442580) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 122609103437898) (lf 16175177957) (lf 16175177957)) (node (lf 3490145) (lf 945837293393559572) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p35423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111a226c55908990c461c78310862b0e3c18a4317871e0c5a249c3bd09250d5e1c6835686a30e341a8434f871a0d3a11cc215047108d610a82348477085411d42c184320b02162c2190589126e1de849a892b0ef424a4233842a08ca1efc3b907bd13de2ab84f689eb155c27a44f38aae13ca187c38f061d0c4e1c783128593086416442c384320b0a163c219058d09b610b826c87c30ee41f043dd87720f721ecc3b907b10f6e1dc83da89330ef424c44ef8aae13ba278c55709e10e9e1c583a6874b0e2c1d252218c3e488228bc5550a2d144e2aa85128a23155428845158aaa145298ac3b926294bbe1de92eea56b081495a52558aae495293ec21924f949961c79264a643010c97a812ca63f056c98ec7fb0e8b20bc3a2531ba09612c482d4291846608e42d78290a633041c09a47598eb2073a3b7c82f0edd1e264178788a62f05d40d7531580ca16d41f040c3818e030c01553138afa007c11b53118a9a1c1c2af530fa61e12a42528fdea61f3fec25891ba892f0ef424b530d872202fc09b530b82ce06628dec4a923794c260fa9307900606643aac7a70ea94c160b7868f08ea1412981c69706a1158e2a68562879301141e4461d8c3a186c2c453018a9a07d4294855ea3fb401c8e384a723f94bfe36f86e70d81125e3308496a5fb43f47d384a72225125e0888496a5f70eec2f2858886a70e341a947798f321de297cc10709314bde00b801f00f94bd600d807ca5e7422c24f906ca5e3016411c52ef8aaa155c24952ed8b6616bc37c52eb877a041c24b52e98d2e0d4a940c70b25014b9e1de84968e531fd439452e58086020a971c315028e020a970c3b90b520f7296fd105221210c4887523b842a16ac11a477ba4761dea96ec0b505050d561c68354a5b70e3434b8354a5b305d40d952d7840603d2149c39105254b561c58205074918a614786258c5218942c452d38422023c12f52d1881a10ec21652cfa46e1caa966d2cd1d32035c79252cd81b6037472352cb8dfa1ad2964c03b25894b1e108809304bd4b162c783c28ee7163c2e783af0422023c01d825f0ee60f0a3d7c7f50f5d4b0e2bc857b0d454b062b885730d45488e2da9222a57f049c0cc52bd88ca1c0c30b92bb8ffa4ae6410881f0c7d4ade30b8389054202d414052b586fa4ace38683a8a5631c041cf52af8a9a1c0c2328560a55b081c1d452ab811e49ca3dac58d0f694aa694d87090df11e0e049825c81f320c43c140f381f2075407952a785360a944e751c9818203c2838d0710b2a16448e45071a0e2163483952a58222126a183c387060d4a1e1c19286857b00ac91482bd06254a8e2ab922b005605c40f552a190821dea0cbc54d0ac2065c94fc7f9253b20e43a6529b8d261a442c452998bba18b211bc215046d488e10a922287570e2c38883aaa52f0e2c1d5529582d2141a949c617053618fa225c5590196112a948c6990912144a947c0bf01e54a362a68201250e1584945c7a30fff20043ff528986f61b0a943c20107454a16347816f06754a0e1c6869f2503186c37c527f8aaa0e3435086f8a4fb198408882c4a4e302fc0dbc20701dd06d60da81d1036d20ce2b692710be51c964198724a4f7188432647178b36458c2cc918d0e2e3cf293cc8110ec549de0c2812ca4eb1aa42f95273805e035c0535271901e20c4402526f8b9a17ba936c5cf0bdd49ae3d5881190562042931d0c504fe43923b9d2630ee51c5e82a8039231e08342c585770ae60ebc93482f1224e3f141768105058e454c1978341218a023c2e7825f0ee61c5c3d4880f0786199c2f95269a0aa499e16d918ea4cb1a040a583128f831f04931c8310f51498675d80d521c9497e00c801100fd49763e088310ec1496e2c9803f09620f0a92cc6470c861be292bc65f0d420b1a92ac681029613ca929c1f5039e157c3ab88410fed4946055924f8f8220c4395524d831e02b2925c4692493187c326524783aa074c14986ef062904de310829282631a542894087826e004c0984085810e003c04245f58d061a1437c45f18bea159c2f85245a48204b2921c5cd0be54906081810103d5112e315844aa47f0e4414846c98ab218ac22746c78d8e1b74364523d8ab2112a3dbc7f50f6d1dd63ba8772a477210440d523990621f023d9c7170f6548de41887728fbf001400085cf04b91ed635585f28e3f1c7c3ef47198e321ed291ac5f30f931f043bac831101d0a361c8828c8e471c8c3e4476b8ed620cc3ba5233898a48c23b4c8310ed148c61db83c8a45f041c25c8134a45b1ff439dc8210e7548ae0a28149005548a60a3814300550ea61c583a8a44f02d414e80e6a44b1664326522380ca08e2910c55508d20ffc225521f8f1e210441a43a187060e8290ec1050589486e03c807b005548660e981db0365485e0ea81dd036548568c882ed20ad484e255849f2311086e106821aa23f08542bd82bb047540e6907911f2072418c166912ea41f483c17182cb05be411a905d20b05c60b7c81a503985a20b9c81c5211a412254443482a111dd48269048905053a21f288fd11f241f483c16b82ed206d483e82d82d32259483614f82a91399482e81182ed21d5447e824911f05b64562904c29f05522162903c05d00c207aa721d2051c8600bc0198ef49c87481472680391c8548160188037007a3912901c201073d) (ReplayFast.packedGroup 6 0x50660f18314a82f16d403283dea77f0db49df541584c24cde0659336a82708741295411814e059639987b08237046c0b2540f863a4eaaa06c7c50e35502e1f4914ca8131a7c1348354a7b30e349ec540780864b440155405a64e157aa01c7450f3e0e8a9b7c69526dd4d4e1009352a803041409953ff8fd21fe29fec06f01cd4fee3a987a2a78b1c2c301927aa77f4f1413083a903a207549df53f98fc61fdc2b153f78e264ab29fac17102e6486a9dec16727794fce0b8817300554ef61b193bca7e304ec0af52b3840e4aca9f7c6d709bd4fb61f783cb089d4fae10e8314a7d31fa43e753e7903618f29f2c07326614f8e39c80e6a7c3158c98e8160a7bf17cc9eec733102d4f6e33c86f8a7b31a6c1a993d78cb61be29eac71307510a0630c8280a7a7183413d53c182ea4f029e8c03b01554f3e02d807ea79b178c13653cb8ff64f263de83eea78f14ac37f83faa78b098436e86e106aa077441e53c38ffa207c94952bd85424af29e0c261277f20f43748354a77b1a3419e53bb87421adc9dcc8270f394ede3df87fca76b089418a81e3026d4ece3f284dea76301c407353af82ee4dba9a2d3450c794eb641d87ff0ab54eae0ff80712753158c98e815ea74f04ac0d853a58e064ca495753a387e610ca39cc7450e714dee038937b01d11cd69508734a7434e6c9ac539f873e1d240af539da4520c529cdc7a30ffe158a9ccc0b908694e5e2328562a72b1a8428b416582ca06622ffc5ff0b114e4e1e6866d0282137a9c8c46505524d4a9a7c615269d4e3e1d0935d01c94e3605f883d84c248fa3acd29d0eb11d563aa883ca71705bc347833ca71305bc283538784da09d29c2c25904e94e0e05f92d6a703016411b537f87fe14429bec0e726f71cec3fe8562a6f34ca41fd53778b5608da9bac5a9088d4d1e9a38158a6e71854219537182d214943458506a6df0ffc28a536da4f217ca9abd35708654dae201809ea6d30ffc2255367904618fa9b2c3ff0d9f060435085148c83047c0cc463b8c821b3c31d536383ea0fea9b0c1f326bf1c141d0535d8e7a1e8a9adc0bf247d4d6638383a0a6af0fcc21546078c0e1b029aac60124954d4e38383a126a34a2c1fd534f816e10ca9a6c60d08594d2e30a83cd08694d263d28824a68f4a743a15345a67a158a3a4c7490f454d0e1e683eea68305a434584750a094cfe1fd933d8ffe208a99dc7cd0e694ce6310923ea66f18ac91f53358c320a0a999c5ab25e14cc6073873f0c7d4cbe38f87aca65b1a2c282532b8abe4ca635b9327904e1fe2992d2af0ef348b4073475f8ef21d7a982c4c3010d4b8e39087f6a5bb081494b52d180aa015c0f552c5801a1d72958c1cf10151cfe39f8824a54f187c226407d803201f294ac0b701cd4a36813859320694a0637f852b0abd49d62528f96a4a7181493d524d8c420a3a3cbc7971005491e12c833ca44f044433082c6a407003c00d8134908f1ad42c686b6908b0eec96842bd871e0af2421c54d24a50a4610a829090830e3c9714629872218a20cbc1f5032d20fe01b924c9073163493a483787064a32418c54f260920be3499280905b0e2496e482b854e4a9a410c383256120061d792c48f07174c3c147f58a9e4a523f5c1d7248d0e8e1c183a285030e24140425f8422097a12ec21104b915860fe922687f715342b04309870e0c22111c20f04450886107822085070e24141433987660fea15bc3850671084e10982b68f4f0e0c901439f87060e7a1cec38307390f0e1d783c288ff0ed423f43d187620f4223ec3b508f9141e2a785068867154c21945038a9e140a3adc7a70eb51e963d387a48f2f1e9c3cb478b8f4e1e2a3bfc7a70efd1cfe3d3873e839f20040e7475390021d4a3eac8010fa91e6640087ea8e7b200439e474990021d223b3c7990ecd1cce3cc8732801b1fd400647d98fea1f62398c7f50e61207e410881e8fa720843e947bf90421efa3b8c8210ee11f8641787e08f0b20bc3c247e5905e1f923dec82f0f79209e41c88368fd320e43f4479190721e42404c84110111c8642087208fcf21043f347e390821f8a3e6c8410f991e3e420878e8f0f21043c348199032209a3f8c8190fe11e3640c878c8fdf20ac3f747c590561f123c0c82b0f011cbe415872e900b20c4402471590621c523edc8310fb51b6e42186da901b211c36d480b908a1b6a404c83f0db519be416866e8adb20242b64807900e15b2402c8050ad91d7e406856c8ebb202c2b641cf8eba073a3adc75f039d1d5e3ad81ce8e431d5c0e7400d8e42003238ec71d00191c6e38d800c8e2b1c54006474d83ea15342b087f910721d340b38199106e1a3435a87f710821e3c16e833a867f0e1419f4337870a0cda19dc38506750cf61c2833c8a0b153c28244dd8aa2137226fc55109bd10de2a98436886b154c21a43f987660fe21fec3b307f90fde1d983f689030ed4240455f8a9a157a2adc54d0ab515762a6855ca62308049885303871a4c0a1e4c3b7079104c62aa8130a5e3085497852fb842e4bea974c38d25d14be61de92f8a55f07fc95752878e0e4a1a963c5d3258d4a9633092a4a4b70ebc92d52578432495a942c38525094a462aa9290826f0e4409b53238b3648ca147c391051d0a561c88294889f1564227450f8aaa143a206c3bb0819487610c921c8893156422444478ab2)) (q (ReplayFast.packedGroup 6 0x163c935553386b60b749424a29944628a4512553180a60882a97d52f05b60b74726552f9caa0bc4737552d8ad61202a73c0910b9a539a334c6a90cd154ae3e592390ece203c10d85ef047a18bc2e255298d2a143aa93c0d701595496217951aaa4702440535521aa3a1c3c37c551f82ee145aa8ec67509f5546e04885cd067154662e792d2aa2f1a5c361548d8d02523291ac0910b9a48d419c551584420aac3c0876caa274cbc1e15511847e086aa87c0410b2e0f0aa86c70707f5327662e8ca51939542e390879a993b542c64e82f11ae9542e16d82d919a1195e07f8657090154261698d68aa0b173c2f948199032204a647cc8f0962346aa81c5a929c532966528c5c9b9b1da41104ca5994a165c65dc5951b99329665294f919760bc41728d9ca4d70f0c93585ee9977535c65d8cd1094a326c0208c53047e536ea6d821aaa03008416054f9871a0e3ca244d8d894a3632a6dd4db0ec932961c6838f289237341788ca4a9d7173c41c54d1812213fc1fe5323a4f217ba6f0d4d10435358e0488338983b307401a802f18e13076619803b1839328639592390671324e15082a91485314e6498c5319423394a808c8e9943314c64994f91bc2328416c8d629bc30b94a824c53871e324c1c8923b04aa314c6f0932305ce30ba991cc531bc216541c78c93072248ec11e803304363784019932318a61654649838f072216ac11d801b001e1d943d794eb2a120f0aa75c7650e6200cc6a88c7101aa53fc05353239bc20e3c649839118a616ac11d800f2646364e1738d929bc3324c1c783910b5608ec007923b04aa53ac679950319da4c8c6844c53871e324c1c885ab0476003c62993231c59314e6e68c93071e0e4491d825518a653ac1f28de0aa13127409955078b0209b2a82c2cd29f23272a81c3e51849540616794f919bd53fe04780911a6e53cc6db52c784f609c42ed826c8ebf174c3af92c684bf48dc12f5461835a04ba3bdc2a128c21dec41654fd85520a845af54fb801e006c09954f9871a0e3c1c894f785860b042bd801b047553d604780a6a9e70e341c894f18bca027413654ef8ba60ce2a76c5530172073aa75c38f072253a62da80650475539e3b087650ec648e439888110672029c22e85eea9cb0244a6c54e389c2538602d83dea9bf024405554dd89c213eaa6dc7af078553663b287310155535e1c6838f29ab044433082c8a9a7011c99154d1a99a029a66bc46f01e9324e6498cd6a99f20e49ee80aa9a57023c0554d21804204ca649cc931a420b6c69554cd8e5e1d8aa65c59b2461532602194c0a98f1afc1c052eb89c24baaa62c4e1298716a41ef54c1820e04ca649c38d071e512464982f11a5552fe3528185070152f60239230a977166c1e454b9871e0e44a5bc0590465518630b9460a54f11b49534787870a1a34404430786ba050433682b106320c1c41087870f354e3e38281fd05524e3aa5ac57b07ba52c2a59c217042a0a3aa58c48f09ed4f5e32f93d6a95f1a3435b54ad9f8246041789050a84700ac0619422a95748fc149826504521622a1cc61708c650e2a54c1db0a2d529e28e868b0dfe07d49e3836b1019529610181b2a94706043508512a9431c2434354458dfe5112a4fc1fb00e211849f0549d817602f4015535da6ba0e8aa4dc16729331a3419d52db86ea4b6aa4bc6ff0a3a0feaa4ac7072925061e0f887f70ffa1c8439d818701c1524e0ff84610ac50c2633681410611524610383aa8f271e243c94751903e1d42a47c5250a46300256cc45f08a62b62a46c14b09ed28a628e8a28a9171a2c9bc548983f6057a0b8c171035d042e087810b03d5521e0228082a90b120c27754838022006404153a983f64ea2a40c52507f951fe0fc83670e020c9c1cf547d871a05d40f5547b82ee101428a54798dba1a6c34f92250b114fc603893f0a8ef150c9d39451005551d631580cb089951ce0b9936b818a4daaa1ac141286951c60d39240a8df512481c47918f221e729acc20126b14e263479388a8db0dfc9e952e982ea4ba2a35c1690a464afa9f3c80927cd1c76063822f05250ad615a82b30e3a1c7c240537d83fe4df29f1c1f1023a01c49f181608e9f120c27940d382ce0e140f880d3032a034406a87570e8a055a069c74f0e961d1439080d302ad516ea2d817b058150ee315943aa8d30a340f18316a8cf01c40af545ba4fa516c1615465823a07bc0cc54638d161adaa30c2a10c79517ea128198a8bb0b6c752545b8cbe144aa2cc04300fd515e0a1830ea8ab1f4c3fe545386e64b62a28c171025206c2a27c2b125095136158833aa897149c0fd94448f1705043c55449820a0b02a23c14b09e951162af880da64e1ad23c5c551070a19b415883070f162032a21c49b09a14fbe3e687e327de10d29bcc6ff26f151060618292a86750cc24186e70a2550fe1de83bb0a2150f69e18562a877032c1495439854218faa1bc15f0392039aa1ac66d060d50ce241851109e6101c915540f82761184a075431808601fca17c01b025950b6063807ea857199c0939006a7674ecc3e8533ba676039aa14c1dd2479509e94b86df0dc2506a9b2c53526c950963a987948e9b14ac3a6542384c648faa0fc33d283e141aa10c3850f1e1c8419d8139055e0c4aa0fc7990f2950760ee8514a8330894147828d0dde5062a0dc2250526) (q (ReplayFast.packedGroup 6 0x59c61b295feacdf01041e1566d88aa2ee2b35c34903d559a6307966783f6117c92e56658e024e7ab31c707275137e60fc811d06ca37e40ae5661821a07aab2fc70308be4ea2b2ec707273d596e2d183d0acb306040bc8498acaf052c18a5655886a1f343dd5653898655dab28c5190ab937366e68760ac9f5734b26c01b00fd1f7e2e785ef101e205c91b87670fbe086aa98c14109bd48b691680e0a19b168ca9850cba2be3adc1f2916c9d2b432c86683e51d294d5e3ff87d50ab6158c28c81bd26ad19963328804ac970d941cf525d8e064972b24c0392a5e53d2b23c039015254bea66821aa4bb57ac2b141b9aa5e39a416c8eac833f49741fe419d833a06e40cf4161807a086a0aec16103760572b22c1c10331590e29593c7253e067ab20c6ff0e9958fe1ee80c705195786b1480652bc158f60bc921aac7740dc16e8f6cac7314642165637a1120ba47bb563580c208e2b19cb2b06322c4a735c251048a39aab18ca85079a29da9cfc1f9273d40f683d8f7305ba40f2b17c487005558b629d86c0ac5706041ab562980ca08dab13cbbb08a62f5ab12d52f1d0141d673c907520d1588e5e295ff17fd588603184e907bd587e06d8f14abf30804afc561d83f257e622995f8ac373c4406a8e78ac3307ec2b15617a1120b4481f560da096583473853c982764ea23b5c76b04411f469e487d0815b02b474056159cf641b41f29076a0eb0f9483a44df879a4d0c26f96138fc61eeab08c43d2c1f0194970560d87ca4132b05d343276f4edc2b15609806239d2b03c11d2c0b4c7c2b15603824a056ab00c371058d57fe10095f8abfb078c07755fba6224a2c3d355f98e0e4e6c3d355f7840e4a5aafac46b01ed57ce2a086c0abe3042c24d476d8e62548a397c72f0ed902b61f2907a815302b400080a8abdf016c97055ed817e0a32af5c7fd103e18daaf4c2870c59579e0e881dd01dd579610181aeabc7016c1ee55e18c5656c2aefc43d2b61577610180eeab43118cad0475f87661d7aa11d4b3284552ae31294aaa7c307ec9f054798dd251e29bdc1f726f521162ee8844857b161415e46698b1a19a2a93c02f2a4d522e28e948a8ef7185c3bd544b8dfe512a9f8c1f727e150ae296942aa75711849d5474d86c21d32ad9c5a52b65563e28f958eabb700e410d55d980760f0a921c58f248553b61c494eca91f147ca4753c186e64f029d3c543274d181e2a08606a69711549a5539183fe4e429a0c5232681575e38992968457051c11555d588d65652a58c6792961526e1b1949aa5d712e4975547b8a7a51ea9e3c1f5278d4dbe29d936ea75f14f49d752c9875e4b223c1c2110f051e9e38387a6a54f030495355d383a2077407a55d1811e173c12e55cf8806031422455cd808604caa23c681288d572e2d285a70df1572629593a4ab8f0dcc1309534ab8b0feca2a8434ab8705dc28949fb93f6118422b8be893f7283422989faab83011403f55bf85ca0ba474055bd80ea0c8ca4455bb8dde1ba4331861cab6f1a64adb4edb9db60fa41f391ae9db73b6c1f18ed2ab73076c0e981b0ab6f05dc246853d0a2552d600d8145296927fe4ff95b708ae118c5f655b793fe27f422a8a12ab6b177420655b38baa16642c449ff88c2117c22989feab6316b41ee55af80be07aa115c22b062956b622b8bb8ab5704cc0d840bd840602f40f54fb19f620b6417891429f633fe416d8fb09f5f3ebc16d82d91fd13ebe7d782f1227930b66298243047e30b2ad4d3d7058d569e2ac80c103d5226e0fc815a9133226444d8588ab4b1fbc3ee55a3ab46049c08e8a66ab47287c0928ac8ab43185495c559f9fea421417891f4a5670dec959559d8c46162241bc707106d566e05b845d0c2a10d2977d51b0b9a10bc97785eeab331b8437486c0ab2f081c07a559584064722ac9c6152a895646237864cab1f05a4ac5558d83ea0662ac5c1f5033556260f481d919ad561e17882dd19c156161ac81aeab070a9c0735537aa6e2b82ac0cc61031e344aa96c4ff2a5a534296dc26125b51ede3db8764aaff041409a557d801e48c2abdcb4508a62cc298ac49d09f5348e2ab85591b024c546914bdd97ba149c5f5557980b2521aabbc1ad010d55d61938e1f82b637e63a4839e982337e427f8e1e95eb304457a557384fe5452ab8c02102693046608851f182555be0c280aaaa771554a9d556d820a04b2ab5c3c302ca02aaab4d2392a35559e0c286a50a914df625e953ca5df18bc238475d8aae155425b92ee8e47116c05b937c801713fc1d994d10f8e1c8c38f875d00161202ab2c5570ab234bc98a8de4aac7016c9725561808e167491853458e064d12aafc105058d55762aa8559086213fc56a555b897254f2aacc13d03f61bfcaabd31f0abd494692883fca5df125497780130ae648c2a9cc5570ab254e2aaac4bf2a79554e2aa8ae517fa147c60055518aaa1564aa7c09d0bca1032aa6c5570aaa4a92a6dc04129b5552e02384c5026528a6514954b151214ac545554b8a3e1494547428181720a02aa4d2bb07f5551e95c83a2aa8b1c0c23292bb255d1c6e397871aa5734ae43d05543819a11c2aa0c059010554fe13f8220aa7b155c2aa810709294a961de92a4aa771afc0d68548aa73016c1ed46b98dfe1ae2a9bcae515bf147456f55358d4206041aa53bb8e021a2c9dd526b8b9a) (ReplayFast.packedGroup 6 0x147c4c157938e0a0e8a93ac7050c793e7e93a8f9ea7374e6c943579184024e8638393a0a5174a2c9ac578f8e0a18e2bc6c7050c725e2e9a4935eaf13098c13a5787ae2a07e40f98a24af0b0444267578384c205d41b983548eab1a340b38754af030b6c7e5577f84c20dd413947558eaa1ada3cbd3c70f2e4ef2a12c35f250a5094a3557679d8203547a157218dee1bd42ef826d2e4202540f5574baece0aa4ba5577d8a6e1b02bbdc4f712815de61bd827aaeef3ce406a8eb6aeeb1814b835773842e09c2bb8c36b13f1542e09d950aad7b07ecb5e576fa44e5232bb6c05304455af6b5e9642ae8753c413a46c586fe1ba437085470d8919062968640a43f487c9de4b5196a25d0abb5c35f06c22b4a5bec29d16f95d961508b70a9fb53f4bb28bc4aed307e40f789acaecf5d2c14e8b84aecb0a745b95733823a5ccabb1c9ef140a0a7c4e957618a3a2b32bafcb6906c22d4abaec2010ac52dde5bb89f8ae9318242c44b51ae920aa45a846c58c1a1b12badd729005548b691683fa8e9b18c422f874caeb30a7c4d5575782221262baacec107ca45a2ba9d07505ce47568dc91d507ca3b9aba8d05105da4602ba4d74917215d3eb7f84f6ae9b0a84555574b97b60a845b4565b80a6596aba1c9df2e86278aba4c2a11695571637f95c4ae8f0d9c1b289b6ae8b21ec14f886496a30a745a85743853e272a944c6e90dc24a225bbc9dd053e285a505c3e523b527565bb8a0b13a95d06ba1974096ef2ddc150829d17995d0eba182a92e892dde5b082a916ed5d06ba08a12941727c414f8a0aae872f5c14e8b8099275d0c649899d053e265aba2c2a116c95d0e53789a5053a293a24dc5350936133aad6d5ad13e95d064ec829f13e95cfe08384c89e473c7c13f8f22ae7b4a5c0e98314ae233b8cb88917eae77115c4ae573984ea00648e857378366130c0d756958dd21bbcb4a57358e62029ab99c2b1260d5cc61dd83b72e5f11bc213572da2fe458c1f1916eae57117c22a8a74a80b14aca0257298dee1bd40849660ae4f099c04f563d82fa58f2b92c705073d5c8e1ac827aae4302648e853b7a76e0fbab8fc29f16e15c7614f8b82ae370304224571986e6557a85ac04f009a42d2b8bc48709e55c5610081f503f6287ab89d1c11dda0f948ec400b8b46002a8e8c5df04d93b6e76d8ee3236a0f948e8571182a63fcaafec5ad07b1298e0e995fc94b7296c531944f15155c3e569851f17a95c3611582bcad2f5a9cb4b4ac586b60d941b38ac481ef074c07b570b84ea09ec1b9826cae1329b40f78aceae0f085c13a564b83e60d94b2593fb03295c1637486ef0b0a198c245802aa8572f0c5ec942b159d2b0e1b2835b15855c0e1b2836715715bee37b86e90dea1b84b7d5701938a114c4e056ff80be0f72b7ec2b128695bee976823aadf3114c49d56f7879a2922b7ac12714495bce0ee8356ade3085c10c89452c56248ab77c5350a1d4c7e08f852d0dfe4c7ab63c1d32d8d5bb62928b7aa43f487ca5756e583025b92b75c51f02d2210ab74c53529455b9e90f944eadcb14d494856b38a725acaa34c217042a0864a3456e386ca51aab70c7d50f455b7e2d295e2adb7114c1e696db0ac55b762d285c4ad2314a408f81f700e211842ae96b50ff20704b4856dba8aa4e629d9c0b908a64ecab6ccfb103720f9c7d7564b83e6592ab6bc21504ad5b562468662ada707fc22d8562ad0b149cb4256d18af61604316415b823a0d940f7839f0f3e1e8c3a2875302b55b3e1b287a6ad9b0c9caff56cb90061e94a3f53018e0e0c9c98044238c02108a0a3c3130622051c11b55f38dd21b84af955578dfe555ab64c6ff023a14ac98f40f783c603daa28c54301e603d4ae994510362010ca4e56c783c603d2af9c6012be55b1623780f2a6030d9498056c386be034ab60c48509e55afe30086c0ad7b0354b3f568b8a5a5a2a95fc16706be4afaaabc1fb024a149caab56bb8406030423580f4ad7312241ff850eac8b150c0da545f842a0864188531f83de157c3fd87f90e8a4a740add64502b54c1ea4d836302ce517a980c1fb023a4c7c294930103824c1aacec6272b395ade27d8686ad6b14a408f855d263b4c740ac4fe59fbe3f941f28e649c3f0c9c70f56b38912570a70fc1f91c3d5ac618c9670ad5f089412b56a989f25aa2b03c13b03f60c74b0356ad806e1c6ab55c2252cad387e08e83651c3d5aa6242814989e613bc0a483dcad4f0ef41dc84eead4b08641de86610b115a8e1df8426a84f509c11287eaad430b74821531f83f6047c98f9300ad3f1a3c0b78504ad3b115c05b93b2ad3719842675699842e0854af65697a45613d2b4ac51703b613dab49c125153556f609d95bcad234a74ac6568f81724ece0a093b2ad1b1a2c0b4968b8d6a1d563aa8198ad1304ec58442b78d1a0adab43c54308595016a0294aea7670f3433693b2ad0b0d9cafd56838dfe4ea238dc71b0155590e08e9642ad03052c18b567f823a0dac9e3852b0ff61fe43a2929d02b20704ac6564386d6590a35cd4050d7159f608e812515c54c2698483faac4b04ec09e8b0ea07f07ec0fb89c49f633ec48448f7705ba40fa0dcc1b92c4959ee02d8448a7674ecc21a56798406569ab3bc52b06d257eab3ac4592ce707ec92e55ab804205ccad553518e0e4d443d3503d8e06158a7d7cfaf2079)))) (q (q (ReplayFast.packedGroup 6 0x14be2a7854d0d52128429744ed89da33bc1738d7c8a1718cc6a944ed8aee15d42b9858b0ade152c1f483e31a2e309c6238dd91832342caf7805b0082375470a84ed19ea0f0c92d849d0956330497c8e250086041c285802b018a07ac0d4931899eb016c2bb85750f5248e4c1e8ded05e233040218107080600aa613c5730ade153c2a68cf5184e30dc0208dd518864bac2708c2307be12c492d801b0f5a4b9c3f884b53086312a6eac54f0aa260fa67ac54f0aa2558c67a8041308a3754c1fc4a50ca260fc400584585e232ac25c94c8b0871aa429755638ade538427098431a0a61142588cbd0b82558ac22c0410ade5384270805b10021ec43b38c7d2d660bc411e92e51979610e2c5854f0aa21294328847d0e3e1eb41e192c93083010462f4d178b32162c2b7854f0aa2377c68b8c4f1c52538402084e11c3a129432883c3307f4cbc23e583d8aa6153c2e683f6b06b02441fc4d9fb06a334c68e82e51b3d60ee0c78530b07348e43f65837820e00aac1ad835307260dc62a58399ac2322c06d8d1d0082165c2a9854d07c638bc6f195630b52538411e84e1043638843b287310f5e1f6405383c308ce024424f86331bfa38e420c8e3eb06f0fa4c1acdcf29a638bac19c70d074d60c62e683fcaa23165ca88582f8a560da49c8582d8e060fea9a8c20126a117fe1c786770df117e62fc85feb05711b405f960f026d481e2de85b70b1140ee903823a9f5b40ec17882db1f5960a633e84f4a0773dc416e903ab04f4f5c1615825879a2faa56dc3cd15b5608e32e86590df1608633c86f90cba13dac0fd2e10b525bfc0328136b03b16ac11c56b98d325ae2c0dc70f24f5203637f85270cce1a34406855aa66b02e499a539b8e0a080422f939ab03319cc3388588b02f0e8c0e4879f0e8a519aa01c1fd0642500c9f857498bf65d22c0ac61508ba18f29aec1fd26b9460e8c1918f094a458a998c1fd016e1c1430a845d2661604ea91924f2a3560460fe806f05464d769ae80e6a8cf07dca3347498e925e4a9cbc703272d4fde38486c0a72f07fc9cb437d86fa4fdac07c46f085149a6934912689db13b403183deb01b19d427a5803864e37e2bb1d8031606271c14e8b2aa9fb53f4bb1580b8bb21032c04c3d92bfa601e2d886f8ae875d0c2154a0ba38a282c7785755aeaa45d2c02c3e521f9600ec0182a9053e26e2c01cafb054226fac00d417052618acafe40c3a96600ac061805905255ffe10a8294affb005400e8080aff707f4b9a57f987760edc21557f786c20d9c5d257f583fa0e82ad0c1fd0e0a56841d057efafde111abe1c57b2dfd3e8ebe190fb223612c47d157f38102015402d844cafe30f64bf7c3df00be48f2bf6c60d0d8d4ab61bc92acafd70a9430a84550c7d5fa62a086c6afcf08049cd57e58dd21b7432657e38b7a16dc94d57e18b521712befc24d2d65552638181f52a915f765488aa3053e2a5abedc32b063e295abecc7030dfe2f6abebcacf17b214945e857a9981a304c2928af0af4f5ea4bd34e918bbe3a42bc3c5e92f0d5da60fb9768ad8319e4b6056ab8cee5aaa9ccc619273152d633c94b4ad671644aed56578d325acab14c6812cad57862da9628a9630514a58547b8d3a51ea974c37725d154ae2c8952a856b0ed415a5433a87e50ca9f2c46327c94d869b0903c8b5f16bcaf057d5ad8e0c52bd7c6432f5d4c760fd931cafa7004c00d80828edf16942cd85c484a7094c3b7879eafa302641a4810d03055f3e00a801d01055f362d2862caf97057cbe4c74907395f1e2d684412bc55f1602c97b2a5fb14bc87fc7ef0f553d2e2548f4aa1eb43d487f8f80a1eb12942588f789f3f43d47cf92fcaf875f0c7d384ab1f2d5f0e25784ad21f95f0614b82a516e55efe05f80eeaf7b16bc11a5349a6925e4abddcb8f064629b2bd4d7a9052e0a945c0533f8e064cfc31e57a7af4e2ca2af4ca3b14620a7c51550b196122bdc14f8b12a0cf419cbc950158e0657ac1fd4e918b5e57a273fce9120b2405473f4e91a16240541208e90a1633afc12190b0a02b093c1249014af1f16b421e862ca6934d24bc75735a0ce4d7aabdc4ab078553beabd845508be2cba833d34924e9024e04994eea037419c785901b012200bcb9a8776af73093c12190b2a58b014c96257b795fe2c8c14f8b3aa037406c3c190669f873eec7e584a51f855ed61278e82af6716bc11b528da51a16542cb90fca3135ecc25884a723115ece8b484a922c13bae7758e5b1cc612947344eebaf6612c42538eeaaf673b5c2548ed0a1ff129c84750f5a5fa12a425890f6a0d741ac7b884a920e543ce87f90f521e63a6a87fd0ff21e60f8c74e50ffa1fe3a7a879c3e707d243cabd8d10121f20f9475057a3af46442abd7c5a52f5b16642e257ab8536290abd4cbd705362d92bd3cb45053e2c02bd2d7a52f4e254414d88eeaf4f0a9414b8904af4b237c463829f11a15e8e75083e921f15e867bd815320a95e7e2209298af3b3f7c0a99162aeb70864bad4f0d9e160f9478657578cc25d5abcdc03d1cb55e662cb9648a7bf173c04793df014d5e1e2c79070a1ff0f9487f5715a1b643741f28e98ae135e1cb8453618e064aea95cc70525724d82b84d7152e115e5e10081f911393ff67fe84a51fc159b60b4851f2b19589eb13845f2cd95e5649d889312a259d44a649839182) (ReplayFast.packedGroup 6 0x10042c440978aa6153c2a8854d08a2025c2718c0517d205cc27084472e36187c5068463181905ce22880970aa6153c2a684e317d225fc2a88c05130214dc2768d9f0a96143427383d302e648f40ee81d503ce03045068463181a072c34e929b186d072e2a9854f0a9a2fa40e584e903621084387924a89d313a46df84b1197913a6252941c8397153c2a68a0d29a62a2403885c3010a310c2528c3482e71534271854f08a2025c2a88c050aa62fa428684e909ce25fc4c084ed0dd21bdc30f959d088a30343318463141a25bcad3972903962bac0b98d8f2ba9072e2a7854d09c6154c5f4861f03961b445448e1f0a162f424b7c54f03961b442a68203040e2bac5e88e1f15111a762a7854d15d6127460785490a5a308a286c44708921bbc0f184f689c7138c04b84ed0aa215348e4850d077a1a744b78c0b131632aa4b7c4e3012e11444b7853b182925be2868537093a537234ec5510a9a114491e844703ba13849b78c0a8a1b4724271809709da153422893950a1a0ee44b7923d0d3a07744c58d978d2a145a4b7c0970dd2145c22884e323924e54286861f12de13b42a6942908c614ec50a898b1b2d50a604b84e30c3e4724228896f0a9a14ec609541d8952329a9cac45112de15442a6853b1815472629b86671b3d365e0bd817f03a20ee48e48d8fa4365f8260dc4472e36187c50484631811305622384490dd250724b7c50f0a221ba4a1444e38aa615346cf853709c6612241ac1812729138e04b853b0d2a143c28a81df0aa215342a98be5091a138c34a895f12ba152c34286c12b661be229bc0970aa615442a68835183625bc5f28bdf17de120c29b952892df15442a68c15183620d404b84ed0a9a13e4228896f12e6300434e86952b3a1234682c53b0a1d306e2a785510a9a341460248358a9e153460d88351a0b13e45fc48359836154c2a6883509f22f7a41ac45109da025c60d854d106a48f422381dd0772138434e85110a6a25ba41ac09718361ba441a84832ddd20d630f86e90dde1144276809718361b54368854d12de25cc5ff959d08c61234501850f2a3e145c331851915c207440c082af175e526c1b1878f239220d41e486b70bd2109a655c48d2b39306e2a8854d182b2fcc2a8854d08a2025c2a98be509da122491e84470192530a244c5510a9a25e42a98be50a9e30144bd86e92b3a1224b77469d888e48f427083d303ba026c28b450dad2a111a04dc6990d3a162204bc5530aa2153404d83ff17ca026c1ff8405012e13b46cf85530a9615344ae84f90d0a2f7c60a8c1b0a1a308e70c84a509523714a698cc48a1b0eec2864c158aa6153404d83ff09f22f7c342895d080a0eec2768d9f0a9612ac25084af184630546df850d8a1a1234c234c378e161be2087c0c10899026e04b810f0776367c2a9854f0a96153427c8a8912fe2fa45fc84010d0a026c5e8838b0a16187c2e192071682608c9eb9265173e0c8c6c784a11b2d142e2a6854f181a118ca488a0c8137367c04b810f09f2153c2a68bf90aa62fa4201897f15120eec2858a0d018230dc04d83271b2d026e2768d9f08a212ac25084af184636fc65384e1020e113404d8db498470f24a698c23197a0f9c2708caa986f153c2a684f917f225fc61b8667181d142e2a680970a9e25fc54483bb1b3e072c36880cd08c601c4606850b186e303c356939f0656170c5a04c378e1e1804bf186c08a17312c2e18084821f153c2a8854d1809025e2a785510a9a025c60285530aa215341ff8be4812f105404b84191b96612c2a7854d0a16043a60bc7672d65142e04b8415309660fc1dd84ed0aa6153c2a68be90c3e170c2db854d0a9e25fc2c48c150a9e152c2a68b410d0a2a249eb8d7d24ca0c8c5cf410f8a16303204dc54f0a9a5b74606846307ce283490d8c34812f0fa4c25983f186e025c04d840d03ba0eec2288d0509c2043c226861f0a9e1534606897f09da0f8c60b4d05b09660fc61b8097013610340ee81db077613b46cf84511a0a113427383d309f215342a7897f03be152c5fc984f096212940d18cbc986f612c1dd84ed1b3e154c2a7854b0a9a11440e981d503ae25fc5f48c371a0a113427383d309f22fe425884a5197a06a4c27d2a90a913416377844109ed30de276984b0aa6153c2a68be903aa1144270844d0c3e25fc1dd959d29623034ae783e307d2305e2318c37141a486cb6e4097b096154c2a7854d17d2305c2708451012e079c37b844c812f612c60b84b509ca13841dd8d9f0a9e152c2a681eb012e25fc5fc84b10a960f8c1f48cab186e041ca034c179a0a612cc1f83bb09da367c2a9854f0a961534228984f094a305c63e897f17d2610c201985109ee48ac02180f71886035c506585189d2110c0f5584f8986153c2a68bf89a0b367c2c98d05094a11f438f87ad24b60f0c01d8c589a0b367c65e82f11a09613606092d6b097367c2a9854d0a760ffc29a8bdf3093199c5f75847ab961622c22c015004e04baab8c0112ae1610e2d386790b1160fe20285530a9e15342008be8b07301149e75835808e12fc91855e3a5d615eca7155a589563892ab1c27d29d113b62cd84ec9a2f60f4c1c858a99eb0f64af18c4709c2310a660c667246913b62768d9e984f154c2a798348b17153c2a6984288fb153c2a8865108f914be2a785510ca2128429795a508f9)) (q (ReplayFast.packedGroup 6 0x28841bd836d1502590452f4d958e260e9a6c7c37b306535ee16e90349ae7181413a4d698e224b7239ac0b50c2e20b439a80e69ab709041218e989aaf5ed484d4d518542185c381939708ca4aea6a0d1891f8534de2bc8581058e051a694d7572919344e37797c5062933d62dd85c10b1133b6212980b0859331e7d6913705b23f8a0b2c165015132f610b97fe99770e3c0a19661186719dc189476b98661dac13a4ca5887257ba638c0d5014d30ce6768d5118e2329406a8c33197a32ec1c8838d29e236dc3b58dc918a65acc3b0876924724334a8d8db3085e57ba652cca5197b3544629823f19d932ee3b58d5118a61bdc372838f071632ec14c82970536087c5c8959113bd32ee1c8838d29e236dc3b58dc918e217346a88ca5054233b4655c59126465aca652cc7107220e34a788db70ed6372467696b3183b00e43b6c76d0ec9272e010801102591dae676876b071a0e444cb8d370bb609b40109509071a0e3c160499786b20964138476b9aa2314c6d1826f1a6e32ac4cb8c33009a091c6388c1d0ed633b24cbcd511b4609bc6558d3718a631c46768997007208fc6db8783246e1d8465d821a932f53cc676803929fe314c6a889cb00a636cc4cb8d7a939734dc6298cab047e15924cbd4f319560e3c1c895ef087236ec65e8ca518e2036c4e58321132d3296629838f07220e2c5a589cf05f6036c6528d68997b57bc0f381d7197a10e407a4cbd83ce57bc37b846b247932ae629827f1a6d32160fc81fd1345313630c968e988f5d243614c378422023c38a4c1b863a2d424fec9fd1a25306610792c4982b155c2ac850c93fb321460a8c4d186e371c60c85970072306c11e89fd019a32ac62385c50b3238d471d92c90f620bc416d8733198e35cc0548043020a49da623cc47183532ae0668c8503d207643178cab1c6a192407a4caba59249ac3d88df50e665544a7a8d4093fb15644fe8cab08e127f64fe8dc6995718bc6e38c850c9238d421592c92aa21eac6a0881124d9311e2d58d5b047e34a2621c60513fd306e60d8dc7186f30dc1788e3a986f331ca698e2698470954abc4c1b990a00e42cb821b0eca1ebc1e18c199c7612c42528e27198e556c70d4c15990a38ec2ca8c191bea306c60a95511a82103cb2480d71c15306671d8595190a306460dc24d1ab53066048803904361d9439880a701aa356a60acdc70aae15641f2850d1bb927f62ac8e0b07c60fa46ee95ef18991ae637f86b892ff1944240497992f23edc2528fb292f312c425391448ed7023c2b2c9790ace15943b5825c92f3086c4b787610ad248dc12e496f9b9a086a34eca3b023a2a8a33ed5e10196583a2a5c52b03ea511229bc07102b114362d483d889eb14ec5f4417382fe05ca276c37927a913ae5788463136513a610383a48813026c2c484090a29122635093ae888716a4a7043f7a52e0e020bdc1a3025d05ce0bd802a812f05cc04b84ed0aa615442a683f717ca25744af844309d213ac27a83c90a6a120c33e809b09121624202850e89eb37641f38c4689d7025c2a6855307ee110c274855117ca05cc2768451290a13d41e481d303c603c46408c4701ae27f2244c48d09d5110e2a6855307ee15445f280970b52110c24484eb8cf20522244c54d0aa60fdc4af895d0aa22f940b9809709da367c1ee809b0b12003c2218489080a5bba244c54d0aa62f7c9188e15094a370a221c3dd001e05cc04b84ed08e6120c9188cf507d2370a1fbc44302e612242468483077a025c276845107ee13a491883ff002a567422344e99b860f8c6ec43f782e60ffc24483d3088605cc2468483077a025c27685530a9e11442749231002a00b4ace809b0b1248f42e381dd0a2a10846f68d0b1c5254ac1fb44e988a2112c24483d3088613ac0b983bd012e13b42a58c191b860fa462384e3247a075406084e90e1e170c37c97fd013513a62a68d5707565d02244c173012e0ffc28684890b525384274448982e60ffc28684ed08a216a4244450d8aa215342288c1a89130f7c007805f2462122491e444382e60ffc22144e99b860fa462344438aa21534221817309da367c228939509d2145c0ee923d0912199c5f944e988a205cc2a8854d088625e44bd84ed0dd24dd404d444382e6025c22884e908861bbc3748441295213ca221c45102e6110c0f1850a8887114404b84e902e613cc37384430a170ffc91e444383ba110c28b44e989e213bc0f186ef0899138e370868682e7153c2a68173012e15446028a8924aa2e7c18e8d948397187cbf186f882e70ef404b84ed0aa6153c2a8854d08a230145f4897f02e60f541e981cb09c6079c06080c5088628342318c0d09d2142c2a5870f3045142e2c485f7084d13a62a6854f12fe154460283bd09d258bc91844e98a9e15340228c4700e22a22271c5530a9e15345f48451039648f42a88c0502e613ac1e9897f077a13b42a584010806162432e848f09c61c3c2e186f90bfe2d041c88c53173e087c5bd44e38a9a153c2288c0d0b8a118c506854d0a9e25fc90d80f28397153c2a6855317d2025c30f862b181a2dec2858bd1053e355a0b9c54d0a9e25fc2a98be90aa230141de809709da11440b9844d0dde187c6068463141a3764ae796dd07ce5a5c03d8c4682e715342a7897f0aa62fa42a88c05012e13b422881e3305213d43778679088e) (q (ReplayFast.packedGroup 6 0x24ec30a83b707760fec3fb87f9104e0c0c21585470a7a150c4aa8949127a1a2c33392cb06b20d8419fc27704c22492181c78f2faa24ec2a985e90c1a107c4aa97ff12921a2ca458359242e20f4149923f124a089412c838502de1e1c19f890f06061c8226ec9510e0607fc22e83b70776109c21285e90c1a146429e854312aa0fec4a4893d0ff21a2c41384778cce1ac209fc13f08ee1372c25c363295d6126434807312a25f5449d845d016e2534153984783fe039cc1fc73b0ffa4e5a682c3bb077a1a5468258378a7a5ffabeac62b2fa960ce492868b106a2522c15c50f12915f561dc83bb0196113ab89c01f002e01fa768ced105460a5c42c4ed190aa0a744634423afaa108c768982b003e0edc00b83b909f65c4c2e18082b0570ee41de8675243213dac14c3b90776187c22751f9a3f2470425291feb0170edc1de91f92382129c8004ed589ee25ea768d7ff076e0eec76a89810a423b444c64ed5affe0edc1dd85270a362614768c6010855108e21197d49ccf187c2234423917e00a41db8017077604bc7338ed10a4e231423784229da322fc1dc8029002e04bc73392a7116a114c1db8ed108de46da768c3bd08de3fd425391ec9ccf220c00f83b7002e214c03f80711da23ba476a84a71ccd3ba6251849f1cb53b461db83bd1cc63ba42568ed0afff05dca1f57d5afaa22da93ac2a924e925a62348446922b0ee41de813b027a2452364c0cb0d91245648a948d12d15f560148017026606d27eacfd11fae13fc7ea57b58cee0c4c0e983aaaedf19dca70c3110b56051a999d223287516c633e923e8397072c99985b0a353460484482df23514cce042982b20cf1814c0d45b1839616a4af797e10b625384a1d80cb0c5615cc999814b107a5f4c163831285ab0b54176906685ab0b547c082d71ed50b5616a82ef208d5c9ea1d95b105255b7e0fd820114dd58e61c0827a8397072c04255a7a4d633e2a9cd8230931538ea78842aa62f0dcc98b5479aede2d123e8c7d1273150760be9726a79707d428f9308a3df3fe425391eea1630d74a5741cb839611acaf745b18b6219d4a704e358bc60d1c1364ddd80b6521a0e5d5390772377471a870f2796193434185a92bde57dca7080c1283a13e42ec97cf240e03d40eb82032a42072c9eb94791f5b0e0481c4e3580b6377497295e100ce0f2caf780c12b2e613434185a92fc25f54a7094e30ae216642cd84f92f4e5c24041939b1c6a09ec1ba8fad17223504a2a4fad80ce57a485897dd2f6a04ecb2f845f06425ad45914ddd9bba3eb41c582072ba65b1cad395ee9bbb0ee438793cb0c9a16a4af794e1018250742ec8ddca797187cb6f4ddd8e1e5f3cb6380f5240e52140eb865d1bb93eb6af0805b00ce5e9cbff81ed010601142d497e129c215c42cc86751c6a09d413d83410d021a1c37d8fad2c724f2a7d6c45f17221c5a663cfad198d4f2e1e593cb07f55ed6bee97b5165659dcbea9632afff03d406095eeaffb0c9cbe0c31d161150ce29a9432af6b2c145a4829f16595dbe4e282a116015ca62ea85d70df15c5e51582a113291ae633386b8ac5f0d84a454fb5ac5e0a9c152899c9ef740147bd82db1f6946ae17382df23555bbe30585fd0b11587eb0f9082add3285c1518bdaadc30a944f746b98a4e1ae2b35c30b2cd55a56b3e8127144d5986b308a3aad1f2b8c5e28bff2cee300ab40c6dd0cc5556e20c84d2a43f1bfc295921e886f5b8421b4783936a0a7455b4775a4da1dd43c14b9197220c74aad5661934a0a8c537562f932a28c41548a3aabab0514a4255918cea5c5a205c0c5081555e62329640aab70c64537552b940a2cec1518bc4aa3f0a9c1548b22975b0dac5d655178dd20a3a386c70d2a2d54268af80db1e692e4652c83271721400e80184b1240153fe7ad84a51ec5531e964803b2821306e60d8c92a95320442f854858cea13caa2ad7c116be0a6c5e25445a88a0a6414b89eea88b2d7c15189d2905720aca228299052e27daa22c9db05462d9aa1ed0ad04fe431224dc49b09a5299e52f8a668817102c91e5435a44e4992a14c0bf05255076060861f08da48f29fcc2a72a894f6e05b934b28aa4e5a9eac1f50a3e0fea0e5c70903954e6e22f903d0ff61ef49cd53a38e06117ca1e539b88be0fba340c6812d014e5686b82d91f4d331e6639072a70f1424bab536f84d21a7c1ab479386c20ac4a27879328694cee21c960ea58b16f4c0c52bb847248ec02e923ea4ef010caa051c980b20954041509b88720f727d5c2db05da0bc47d55067a0ce0b64175912ea0cf3f641698fb69f8708941494fb386420a7c8334e3baede499271ac011270d38b671689c905522cb2716c2a5054e27e23efc591047e09fc31987de9c4f09fcae84e1b958a5dac5604e15895657626c9c1ad298d34267168d931a11382e3d187d508ba185405b93a30f42207cc0a85e908511e463c883369beb4fe49c94ddd8aae4f6a66bc0bf0406335a241c4832dd137669eb82c89b9b12740438fa28cdf003433744ed840a13b26e4d2410265371e2cb95d881d3010cc1b40e381c606f40744dbb854a4e6a6dbc38702761d6a6d9cc53184a091c66d4da383fa0aa405b933b2b35141e1fd93ff0a0d297e53e8da314fe1c44a48899f0c0a492c539845b14be36526d1ca7d2922267c2328a5f1b3f1c441d34a5f9ad2) (ReplayFast.packedGroup 6 0x254430a925c89db13eca8e84f689af0ea4458894d03ea0edc1dd977f124a109c21584510a3259442a087f9127a4a7495f43a987520e1430683a9860635a49c184512faa24ec4aa83a912a2185437e98371292135c2f4894d0a3a57ac2ad44d789ae1bbc1818d692ff21464c1b894912aa0ea44a886fd017e4f0449282032f7e019c9c1845107720ef42a1894d127a156c3fd87f70e8a1f9c4188941291a13dc449890f02720c74a4444d7860635a405f93c1124a60dc4a4816f12aa0ea44a886fd2faa24ec30a868d270611441db935b04b225349ab87952e460cf21d4ccd706050e161db83bb0a8e10aa181c30307520e1426b8d6910c213b446188bf0e0622fca07888289db0be43ac84ed0b86229a3acc4ed047a005c2c28029058a218444192f7025a01bc0dc450583ee01bcac144d7870a0c0c2c28029277e0b1cbda8d6911590e1618183a910c21464bea858500520ee41de81f111024efc26b8505058e1d6444789131216154c05b8361023a0e140b381990e961c8409c813d116a245a3acd7b51241141626b93bf10c25f54014858505f20b240c2875912ce141449b475983e2146446589290aa602dc1b5831d0eb205a4496853512624c7c495475982760e1c3ac9464919707c428c973289af2184bea84d7016e225226bd3bf10c2135c446888f8b0a00a416397b489af5f5446593bf09ae059c44748cb8aa6225226bd3bf070e07c4452888f1196073c3ca84d6919716142ba85830afa0ee41de81390282226445ac67509ed22066c7830290eb0ee41de813b027a246ca46897a90c321e46b4885310ea21f44308d8f1101218638988b5277e590443048b588a2494a43acd6910a607d4bea886d0a321c0c22c83fb0ff24a7438893bf10c2213c0b383a706b251923c3c85d291a21c21d4c30307521e1c43a801f0afa575c0ea81370b8608e243ac7130c420e442c280290b0619dc1d583a703a2074c0ea81d9287e30cc99c86f92c020d043514787afaa1e1c437887d10da115443c8471116a14a428d88532ffe21d245ac3b7077a46dc8f684a523e91e1e43e97d510da11541dc83bb077a1b1443883cd1ad2214c23891d32396473c43c84ff0a5621d4a94888087530c0c1d484ed27491b1627c92e287530ea4181463d91b2147c46d44dd8aea15f42e244db8b86247a26bc2b129350ea61db83bb09ae5fe421283a92faa22d445384510bd2181446182a70c2a22fc0ff934487534fa4bfc85e909ae0ea447093bf0c0a232c46f83630d1a572446d43a987760edc21297f90c9207c49f483bb076e109422897f90bd25f549df83a904de137436282a712b6136a26ec3bb077a50fc28781dd0dd248fa26dc1f107720ef44af898d1262154c05b86150dfa0e140b3863d1046206c3ea81cf0f0e566c09c866b09b63b521d4c3a909b9256e4c2892912ce256c1b1948a89bb07c4138825909ba0a9c36243a987760ef4a1f850f03a21b741d444dd89ba43bc4c289912c8224d24c2c615130943be494896706c6487a26ec98d09ba0dac8774985a67e14ac28f8984a08b425c82282d120ad4fa6bfc8601274b0eec1db93a5084948661dd83bd2a51485e30a9344916f075499c44d789ae0edc1dd93bf0c825fe4212860508a2230c362c935132259044c446418c1a5fe226bd4272faa0edc1dd84d7277e10ac0148585059218344b38937124214162a982b1118a00a400b88a5025a04ec08e831d2d863e4226bc3b707760ef421584250bd2114426b8505287e143c0e881dd0dba1ba41d4826f247d14169df86fd284e14140f88641130224c448d83632dce612a320c3fb0ff2209cc25892d06d6522a282c8bf115e22ec0ff962e89bb1374292852b1301137645f851d1175135e26e88bf0a3a135c45d44dd8a4a14ac4c084d7a87e07441d5433f867e14b42958972867f22dc29388be86070c0c19f84d7116221a4310894d076e0eec21584dd0849135e1de83bb06061ba419f850f129218844a888692faa24ec22e860f0dde02dc1db97830d8a10ac49289550bd20e14347816f0dfa25340ff855307720ef4a4b851d2b8a522c3fb83590fce202490c850509ae5dea19fc3030c42254443486e90dde5f5449d80b70aa60ee41de8519129a07fc95787f710061f9c19f88b10a7a150cbc18949127a24941c2816f1062485c3ad433f860618844a888690a32253495787f9253a07fc32089550a7615043068949127a51ac95f8359067d19064348519060618844a8894d255e1fe4413929d0e0607fcbea83b707760dac320894928c617a423884268feb4dcc9f487f4a5c719d4b5348d18bfe19d4487894102824b8c2ae430386060edc1dd88d10c0a10aaaded7ff1291234618188692b7a01cc2e188d0ab7b0c0c4a6886903fe5f5449d845b2ca21fec3de87450b862534bea893b10d2116c46897d512760ee41de93431282523448795bd11255a2e09386672d150c0e4a8886930925f5449d861508ba25340ff830311624e94c1589550a5661342f49014b09b0edc1dd8426b0570edc1dd860d084d4e96bea8470a42f04e4bbd464187760ef441a8535124a24f40b38641112513760ff89512faa24ec22e83bb077a17a4306841f12aa14ac1b593a529161a24c15430383fe254446897d51276117405b83b70776137418185192ffe10ac4a4860d0a3a2552181c7032faa))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc1dd907f234a165c020824b04361d943d783c3093a1adc25946dd876e47141db86dd05b641b236ec3b720da0cfc8e282f11fbe0bb48cc81ad0e590cfe07f801f002e0cfc03f44cb8b2e536a19fc831076e0ee41dd83bd019a0cfc836907f211641dc9798f1500760244053872b0e6648e43d886dd2bb10cfe066883101fe00a400f83b7002e0eec1de8083047a210c8d991bb09fe218419f84cb025a06147a696470152159c3958869a472534219fc96b24325ffc19f897690c30ef41db91bb0052005c24e84a302663f7a358c4e90d61210e07f8017003e020c11e80cd00520ef42cb804104361d943d783c3093a127c2568ffb025e0614b238f5a906300a41db8017077642448e091e50b2e010441880cd1ebe024405387330f620f0c24e8133301520c6b8980fe9017499c89347e18dfe5baa396c3b7002e44ccab68fde8e4b11949e146dd8ace024419c94d10862424426b90828d6f00a400b946089af163c20f909289670eec1de91e3094e3fb21d6c0330b224c8c10d40ff876e135c8b183b709ae41b4259839523323d341db84d71da600cc10686b7047a0ee48d7804f077a46ec1dd91b30966161401483ad002e035404880a70e561cb438a872501fe03f403b91331fbe0c9c163956d06de047a35bc3b709ae3b4c25986b7049a41b235bc3b70772135c8d785750afa3b6c2e2846925c615121cac359072a367c08f46b1872a047a2a2c8d7079a234a280c2c704c2506226bc3b70772585426b83e522de0b9c8ed44d7876e0ee4b0a8ebb05ce3bc2259c3b707725ec223bc597043510d637386dd0d0d10ce2d1976c88474c3c8e29005094e47ea1c2c6e70d850bf61f28f50823f0c0c2c1857d07720ef44778389023e255417e894d08660e1445881f51062135c2358d05084611bc49d894912a218b428f87032db6210c4a081390aae13c427b86e70de617d21bbc2030052005c1bb854502664c5a1c2c11f12aa18341c2437786ee05d4a524433929a0ee417e83bb2e3624ec229830311de02e430c854d023e25541c483bd1a0a108c21989491162147c0fa855d0fee1f343908435079a22044a044339a0a00941db854719d9108e08f89551a0a252417e816302d205bc45889250a8e0ddca5242fd929a10cc43482fd03fe0c0c477842312a2185c90897f90bd24d12219c8690846254418188ef0c2e484428c954488470c0c4778869016a047c4aa8389076e0ee41dd83bd0e16135c30084230a32151c29d88b1129225340f881690a9e0bf42138469127659443fb87cd0e4210d409c83cd1282155c27b86e70dde2342211c11f12aa1804bfc427987760ef46cb411f88ee108c2198279023e22c42a18667127910ce4a6811f1162146428e95bc8847108c2f483b70776114421342fd88a2119422d8951119624ea13cc4230bd25fe44a686ff096621a40ff83fb0ff61d1440187f704f21f344a6886903fe0c0c47780b5084617a437f854d023e22c44308389003e0edc2be801707720eec1de84d70a7a109c404894908d224ec21996db1282523411d890f112601fc9f88db700e20bf42808e8c84f3253437f8861096621a40ff83fb0ff2209c35a83590fee4a8418188ef084617a44a892b704b209e2259c6b1127a108c2f4894d0dfe153408f88b110c20c0c4778389076e0ee41dd83bd0d6e254430b88310a7a109c4a4846b1276156c9ab87fb0fee20ec40587e10f9a4b2c335934b26e60d644a084f7112604e40ed81fb0e425794280811509651ade21185e92e611ac608f88b10a8611de21185e92ff1108e4a686ff023e22c443088d908ee5ffc4a4851d08464eb43584423884624f4430894d11b211dc08f88b12ffe252428e86c512820edc1de84d1022a224c0fd955905c64de2211c49d129a047c45884772ffe252428e88d9116a254437f88610ab61fe441386b706b2108a23bc94d0dfe047c45888610a32150c49e84770a3223644a686ff2759236645a8951129a1144b7c88cb87720eec73348b58c5e0eec465894d11b2146445a83b92e360c0c47786172f29232e4a688d90a3222d4465830311de185c37f811f116221841db846b0a86107c49d893d26ae20ec23b48d9929a047c45897ff1292147445a88cb023e22c44a697ff1292147410186ff10c2514c492855b06c24ca2465c3b90776114422c971b127522d618188ef0c2e18bc434921103fe119499f4881a91a243c09d889290c30eec1de868d3065135e18188ef07720eec30786170c3225444b4893a823f20c44a686ff023e135c4a486c512820c0c47783892dd604f44494831860623bc1dc83bb016a02e4434893b0eb311acb8d44d7823e25341dc83bb077a20d429a850f287e1ba40ee844f127624941b1852b030a1a941dc83bb070259048d08431234d047e4a681f50dfe0eec1de893d023e20d449283a982ce0d8c346968a823f24f44a6852b03ea06143528029076e005c1dc83bd129215241d48941291a243c449812f0276047c7f38fe107c60f94b5a43a98a5607d437f934127fe157a181c30329225f5449d894d08a60c0c1d484d7292222c41de83bb0eb220d44a4816912aa253437f836b03ea1494984811d11251d6618183a909ae5244492895511625f5449d83b707762534b20845108b22544302842689af0c0c95983a91162253426b97d5127607d42f484530c02) (ReplayFast.packedGroup 6 0x115c46588d284f3096c442813b28ce07dc3a287fb11b6096cb4196630aba238408f8519256a486431e88a682c74c344638017003e020c07f888502760ee495388d3017218642a9838704b6236ca4481fb08a64eccb4187410e8a598c46b88e10e421fec08f84f906fa058c2ae88d504f222ea446c619276521c612d886c8f0f1e1c26e887108de2412438c25b076e0f941f3846f22bd1e1e3c3887111091e1e03a878690db1c1cbf3454591461374451888d07720ef4a46895710da263498997d50a8921c6039884e90db078cc1483b9077a52342a2d2f704b60ee44ad886d110a21542a288a490db096c1dc82a310e2213c447886c92b74bdc12d83b707725c524abc8a3003e005c04196c4911f01d4447490584b60edc1dc915b07d245b2452c0711d65228e44683b9077a52342e188a3114a255c4ad890512c5256e4c4888d04b60ee41dd80c12e3657742289671118524162e188a3111a0ee41de948d12fa22944ab89890e0e07e449e96af1209255e4be813d00ce26244a4c25b07720eec4ab9662914b170c43e85c311460ee41de948d12fa04f4446825b13121c1c9d5488f879a3aca446c11f0a031c441d3836d111d0e661f18eb686ef09542e2425b92b6170c4ad888d0732096c00f80250b06005c451894912ee01fc4c28451113e08049d0934506b217a413b850106ca0d9c136888306ee22924c2c01f002e25dc03f825b11460e641dc83bb2e36225422a92df05ce40b24bbc399076e0ee4879825b1146252444687050732114431f88230ffe5d7444f495b84b62234192888492af1144b8d89509277113c23848ad8a524afa446c11f29222234181839904b62224451884f0c2e118c6c78d69114a220c44f852b2a91223608f871104b657dc4278303023e170c98980170e2257dc00f808104b6222444280730e220e6412d92971d06074c10f898d11190e6612d83990606047c38895f7109e222444982991146170c4424399873224ec12d82a311090e661cc88ac92770e6412d85c3115a224c45148ad84b6213a39bc885052e22221ccc393115a24ec1cc839704b616142ba85830afa0ee41de8885112a227c128831f08a64edc44683cd0e6d24864b1891f131237d44be490b8b86228a456c399072e096c2c285750b0615f41dc83bd0a020c64444888d053e52344518899254e225449e889e8e6f523444c450184b616140148319111a0894280831084b7096ca48873689b70ee41dd845108aa117cb8d895e856b356c6ab425b84b6136c15a811f06561e1e0388854856b007c00b807f01fe1a1412d82b526261e1a26dc25b0aea15f42e2825b056a4c4c38784db023e1e1e94b81d3131a25da26dc25b056a4c4c00f801700fe0ee41de832106563b444648e9d291a26342a281e330510ad6193830284b726142c2802904b60c0c19084db056a256a26dc3032faa0ee41de84db0f0e22b4490948d016e3412456c3032faa245c4ab8677276a25f4421933089b70c0cbea88ad1226217422b83cd1b46136a456c58500520ad611282b490934a2ca4a425b84b626142c28029058e5ed439bc327023d0ad6163831084b726146cb811f063a007c2be823b0052161416480250b0609b400b807f1216256c42e88e51ad236dc39b929d115a059c0fb884900520edc00b83b907760ef4096835f023a3944a328e4f1cbe398c72e8e55032a096c77484ff00a6028c15a4db7816a07dc01483b7002e0ee4456812d023a39447278e5b1cba09fc1f180e69b2f0c844ad885d11ca365c2b0846309b5365e39d87fd292a246a682d7d51226136c42e81f90e0a0aa422e891b2da61ff439d895b01cd335e10e8282930b0c9c08f8711130a0e9a4c6c677062926161b6811e93031bfc2af4977863a0ca446448bb92ee146c29488ba92ef22fc291898092d742c4993931092d33fe42528fda92cf0474b36495b80e221724aac1fb2c092546229845f12c5253610197be9293185c30a88892faa22521b7c36f0965226e09e889a928302fc7e1493d8c325b6a49dc3b92faa4a9cbd2492d88a64d0a495c45f252524a615393e48eb30ee41dd8758916302dc05a88b0924b0d8c985492187720ef4489948d12ad1e1e1dc83bd0f0d243e28f81f50dfe5a3247bc2a5106d23be480829f13112366380935c91a309ec13a836d04d922d6382829f0c7d22c64af97d51201224e15482a106062222440c4590c2a4052421c2a90542210a430c36928ca4feca3f4843860623da418c30311c9174e33b868684bf024401c85970ba60f0c12f87a88e5b53fc7a646dd8dba092c12290128dbb40bc12090a0862319dc18846b18542433226bc7c12a3512ce0ba834e872b498c856433f867e3cf419f90550dba00ec19f80ff003e005c1dd807f0106033411e84770eda45e219fc6dd01fe007c00b83b900fe020c066823d09660cfc83b804108ee1d9439895231ea50cfe1ca86dd07c612cc07f8017003e020c12a807f019a00ec19f8091221642dc84180a7299a5442259c01f002e03fc03f83bb220e12cc1ac86b0872b03fc00f80170106095411e86dd004a160c7938f151e3e165c020847700a6168c3b0896f0ed209f4791843304da0bec7978341072a3d1219fc0ff002e007c041823d00fe033436e833f077a00ec04880a70e661cc43d8876508ee422c26b95d90d6f129484a44b38dba)) (q (ReplayFast.packedGroup 6 0x256428f851d11664ba44b243358a320aa4705433386b25dca180c2f30a02257439b89870c2a154c10c8215042e5a64a59828d10ee1b1437786e9015e07740ea946906ae246449782ff0756252a17fc3870432085410b82a90e0a07f486a90bb213e0ccc19a82ff06024ac239bc215042e4932362c2f30a021cdc36288768e6f0bcc280846508ba2572390d39126a61b1622c886a8c8314ac9a945d19306261a2c2c35d2fe9160e19598108a03032c3158cbc896715dc10a857f04ae17121b7c11d00de0572179d77505e50cde2f4970685ef1e8c3ff949285e712cc179946d11510bce280836f11d60d940f989030e0a160c1cf87a1103e1e6c3c7879f0f0a12cc31e88e702ce1a942c2964b06760bcc17b83370da617442ca8039011e097447e8777246e1cc440794f52a0a119493a463d8432085c1ba93028b0b0ac44718219042a1a0447a836f11d60d940f989030e0a160c1cf879f0e8a226c44344b386de241c25988a90b0a23e412d83812ee516161b788eb02d214944308886896712cc2c1c36f11d60c9c44344b38b061e8c3ff836f11d6240c38284b310ae524c47e44b3920e12cc473836f11d60d74b5d88f111fa58744434583920e0dbc475947f110d12ce10c821706e612ca2bec37b042e09ce30682728aeb07dc037815686df0dbc454854584320de481c44dd8e224ab21b7c185004e0054443812d06de239c10c82150622238c18e82b1023a3ea21b7c219042e0dbc45484dd0a03047444344dd8432085c1b7836d2606241c28088a906d6096c26e88f88a0322a41b58219004e0054443812d023a3eac7b744dd921e23f212dc18104b5136e1e693ee877b16ac12a92f087771384a0b40298402116430a8028877313e4c0643b783aa07740d84399808a02021bec0170d361a7c903433f8c0a1932184c5a318310c0e291852d0a52303a13cc1f503e607c44fa425b8432085c3508356843f07cc0f8886482c720acbb1411f86ce0d9457240ffaa56547cb7089c281ef054c75040298e0a551a012cfb52cc1007e038935c802f009407f801708aa118c44a8759109d005e07f80f700520c0c13c825b2b9a087c0b18127004a007c1db8017077a01fc44194912706047c444829f1f3d096e07b830304f203fc012825b0b0a007c2ba85830afa005c1dc83bb0d8a227c44c807f0e065244b8d811f112a0804aff893d06ca22249c18882843f225c07fc0f701fe0c244b9833f002e00a407b80ff061204cc10f433f802e00a407b80ff061204cc012846309b6096c1db83bd1a8221ba184c0250612118c26d887886131b144bd825b003e005c1dc83bb060609e403f971b12be0f348b640ff81ee009412d801f002e1c0c22f81fb0ac61fec3a2830304f203fc0ae9489279201fc3628115023a04e409e85850052245c45c867704060c4c98b82c68607096c1db890507ca457a10fc12502c70edc1de89691fe1057e381895481ef0cfc07b889f10ea057c181821f03aa02fc0b1430390ea1144012862f04b621e423888b100e207dca3397d50e8e240439d82a101cd058e012862f04b60edc1dc83ab023e23bcb8a415f82be25cc44f8875004a096c00f801700ce01fc07683ab023e1c1470f939f117e0d641ad973702ea24c20afc49d004a00a400b83b9077a057c4bd948d0cea246c44f813309ee04ec0ed81d303c6058c1d5821f023e21e438282a92805087e0129491023e57743828e1f117d058e44f802504b6007c00b806700fe524408f87051bf24e7cac288be82bf127426a84fa81ff0094381825b27524f84092891481ef1144012862f01ee11c4012862f2faa03fc08f870304b6007c1db801707720eec1de85010756074c0ea8205089e01fc377971509ee057c1508843112623940a093aa82bf0094381884f10ba581c42940f781ee524408f40f788a2009412d88712bfe0a7c1ac836706ca0d6c07b8909118a24dc05f93c081ef1904306854704ee22ac13088ae804b057c2a2825b003e005c012891f027603dc03f887d00e24fc413c874508a21fec4c494952d06047c6c7899081ef00941dc83bb02c65c6c0af9491023e07e42a2891f02760ef44c487071292254449080670cea03dc27b4163a922047c2a2891f0b0a00a4162825b08a22624aff96b106ce0d6c461899125d224d2012c5c30049057e485802481ff482443840258a8a1e1c0b1802501fe137400f857d0472096c00b815f10ba0204184830310b2087c7424309802e007c040827908a2096c427813b2cc621e20afc70f003e15f411c825b07724a9c98695f7023e0a5c47288f312021c1c22993c90e6d03fe26e81630f0e007c2a2801701fe0df400f857d04720ee4953930d02be246c184891282bf0e6410f815e87332404479830988a621c20afc30902be2402184c25b04a64a1a0afc25b07720ef44af93350efa1d143c4830912f619d427b889f027207e40af40ff823e007c00b80ff06fb02041be40ff8e1e57da012c0cd02c61e1c00f8545002e020401280ff06fb096c74c40ff85320a8c41840258f0e005c00f80cd010209e407f81630a8a15f411c825b0aea00941db83b9077630bc7428eb118623ad410f85c50c8a1924baa97150bea3afc2c982a30eea0c0c08f8e931c6a365213cc25b076e0ee475883991d65058e3c3801f0a8a15f411c88df1192058c42a827908a2) (q (ReplayFast.packedGroup 6 0xa84381861701424d9a026c04d2ee621fc0cd837b10c9066e00682730afa5dcc1ac820a809b15f400682732ee60d64026819b04170a7cbc8419b90ca1514428898f2c82217a026c00d03fe15f4139804d03360a8430b93448337066c139852b0542185caa2419b84e60a8430b80b50e06066c9b385eb03fe1ffc39e87d5292e039c072802f269e0244928419baee622cc1bc893881431ffc9cb404d84e615f41508933001b09cc2be86172ee60d6443b82a1001a01344a5400d801a5dcc1bc88bc801b21dcbb980a106f609cc2be82a1001a061410c801d042a15fc0cd8923127215dc1058f910562243434083e1127e0f347cc420b823a22420cdc2730542185cbb98359009902862be800d12ba262c2a981f104e60a8430b83890432085437e892f02ce1a34b8385e90ef660549f388230cd653b409c8305062e2462028cfa71f220b6c7b4404d866e5fea006c57d2ee60d64006804d06da18f44a988c712c90136bb9837510fd00362be86fd04b60cbc13986170c5e5dcc1ac838906da1c8410f800d10d621cc4328553017205a4345852527760e843fa85ed0f461e6c3cc87d52542202499693990502167c028400d84b65dcc1ac800d0a4a25144638958801b09cc05a86fd04b60cbc30b977306b200344258939128a0cd42a981690fea0fd4026959b0142519444840a18dfa09cc30b977306b20e243a5875325421f9c404883b256e4cb42cf884700a319543af404d82d209cc05a977306b20e2410587cf0fae1f4c94e87e90efe1d6c36d811b03364cb414180510b420c14051865509b219ba006c273016a1bf430b977306b2082cbfd938f2fea17ac05080a30f461e6c3a9873d0faa4a8408d8561256e0a0c02692d30eee00341d8959b1099263e12d88730a3e05a4bb9835906da18f4432887f0e0e4d44a5382e92795230637f85628afb5dd4bb9857d1182263c1bc8720931f5dcc4c78379129d263e4c38933aee60d64bc8457d930e5dcc1ac8c3f1266263c2be9791129d24cebb983590a564d4c4a7836d126530febb9872106f60db44c78933ac8224ca00fc327003d30b603881b89833077c0eb81b095cb14f40bb897c9323018cad749898e064d8a4c2c1810d42528c24b835291f323e40d84983924e06c24bec203036125ee064802a92ef0c9cafd497380b60e624b5c16903ea141a4b4c46503fe4c923b6c0d500661db4bef4963a7260f349cc8b4e92c338ecb07962892bf178c2c443778b560dda4adc5ad300d005e00b96ee92af005cba44951802e51024a4c017258903a600b80e8926f005c67a4935802e311a204c0170811026e00b809a9263005cc214173802e05ca061c0170185249e00b93f29243005cbf1491f802e606248dc0172739245e00b92068bf3005c2fc4915802e5d6a489c0172c79244600b93f4921f005cace490b802e5142484c0172b75241e00b95b2920b005ca114903802e5272480c017295523f600b94768c4b005c31248f9802e501a30ec0170c3918a600b862891eb005c95448f3802e4a8a478c017253523be00b922891d7005c91548e7802e486a015c0170055162600b858891cb150ca2948e386c2513a470c6a90be1237e143827491b735ec8104819a9d6206433448d7879a1f4246ac373025904c6098838091a7199c29386b4919707e4be547418e82109a464c70112d521860fa8860918f0aa4ad045858e021612456c1f5115922d630b88b485ab0d6416a48c5847e356a461c1fb274522fe34a977c91770104a8848558b0e2152429c67110a50af62c382bc88ef010423b48b989f25642458c7072eb922be6168db29157164c70a48a984023212453c7072fb1229629a96b88817188c20548a3812e32da44fc0971b79226604b8c3e912f025c7044895812e3492449c0971ad9223e04b8d889113025c69d4887812e3402442c09718f1220e04b8e0c90fb025c6f3487b812e380243cc0971c2121d604b8e048eab0d8c3aa487183ea4c22437c1ff2459218637f940490bb161cb82485b83de5ad242cc5252d19215e0fa967e90ab19ecb8648538af65aa20adc32702b5213e1b596c8908707bcb2148318c2a59d23afc2110ebd1e1e230937a857b19ec15e477586b65daa3acc1f32dc51d06216853d08191cde15a900b20460924736472184e61c8414e82a1129d1c86ba282728d8b030491e453f8a7e529206fc06f01bd15de013801502591406199890c870f1494a3243358d121a2c34696f08667086410a83108663025c6d54301af2e252c0fd889085ff00ec69542f38aee15fc2e2427385e6085410b95ed05e61404139873708e109ce179830104e65a64362874108b61cdc43d427386020bcc1398215042e5a64a59828d0dde0754a3483ab10ca216c19983192bfd09ce179827329661bbca348217042a0a340ea82ff0756243217fc2f3060209cc10b8215249a0bfc4a78703281e224217fc217042a0a340ea83aa84e70c04066854d05e6140410a82170e0e0e1c13982a906621c849ac833529660a34377860f015e51a417f891086630bcc180838704e60aa410c821721aa0cc485d4273842e1cdc3ac835906ba09cc4c74759a9661bbca34891d2bfe0c84450438785e60c041c38219042a085ca59924d051a1ba4b7989328e83140410a8217249a25821c3c7070a020864154833326a64d6419a892704b6) (ReplayFast.packedGroup 6 0x1b040ec84c503c215542b045578f320cd42a284c508ea12dc60a85190dd61b8c2ab85591bae32fc6c88c4502a615fc3af86c114f20f34543475f8f320cd42a284c5096e32fc6c88475188a054c0ec851903d2078420e81b118fe03c4701818f01ae264a2bfc799066a151426284b7197e364423a8c4502a6076428c81e10aaa1a942b0c1b1145111d63cc83350a8a12dc2b08d0708ea158619a87990a8a131460a85610ebe0cd43cc8545078e472425b84c5197e1fd42bf475f85e20b946d046a78f320cd42a286e30dd614642f486c1098a30542ab85550ab213fc5f58c07079a15866c08de505d232b223ac6e30dd6146435385e90d8215843cc83350a8a131460a851903b2078467b81b108ea1d7a353c5450d4e105c3e68cfd0f9a20242a2841d1a05202627f854503b210740f485550ab203d44fd47f58f9a15143cc8335098a32423e6c5450f320cd426287cd19461f8e1738cd48f9b14640f08799066a151426281d90362107420b8c150f9a063c1788de51bfe557470947cd85e23232353c799066a15142628e41199a0ba46cd45618d4e1aa42b08799066a15142628c150a3207640f081b10f9a33f468c841d19ee11d4aae8d028f9b151420b8d188d4f347c2b0c51903c21e6419a8545098a07640d886a500ce1bd40f481e50de215542ac8a290ac209542e1831505261a9c23889ff1b160b9c70946a7866a15143cc84c503b20efc0f480f508a2107420783f10f761efc3e687e30ffa1a9c6d082e519a91f5e91c87db2a591a9e3cc83350a8a12dc2ab85550ab21a9c3549619182230144b18be88ac30cd42a283c703ca1bc404297d32a820c542b08799066a151426282c50aed158619a8545078a15ecac485c48a8b15146e88d7f05ce33c22a2c5450fae010c8e487f50a8a15843eb8d1f008614640f281d90de20c541688ce12ada514ca2447d78fea1f5c1f28c288feb0cd424e85972cde1ec43b384770ac208f4120824f0a8a0b9c62b92771a5d158619a8545093a36842c985611862010c67382db2cde35943d8956d0e661d9c0c28c6b08ee08f404280cd015115861f287d68a8b0cd428c84d12a9a1514aa685608fd3054c62b47d7982a33dc60a8d8105ce37923e9c2e719c11f3e16882cd1a3d1e9e18e8b8e8f331b8c3788686875b09341d64793808604b236dc6db1b620b4c6bb477f8a321bac37196be8ef7315c3548c508eef16ac2e2475f8aae156456d8ae88ebb063c511474b85f20b12390c51d153d1b6e16d82ed1acd19aec18800912fd15fe19a857f199a1314715457f866a0ec410686e30dd6146436085570aaa15642c8857f098a12dc66a8c95197e1aa42d186510cd66094603466b997e13fc65995510cde32622bfc6e30dd614643608e31076215542ac86a91a4e330c2d195551c2e194433598250afe554469e866f8b9e20ca335c5570aaa15646038c0b17ce15fc229840f1c0d116e4db89b10a3a26ca19ac6e30dd6146419a845b0d8111d6ac08c90866b0cd433584752aa519ae2aa83030cd6146c2908af28cd715541818aef0a4e2baa22dc3350aaa19ac22d86db0cde1c843a583030a521804606474b8aaa114c57547218a3614842918af30c022bc2337c66f0a4615542ac8ad50a522fa236dc66b08b615542ac86db0a4614a422a8be88db719ac22d833508aa19be2aa855915ae146c56a445b8e4219bca9e86db095e116a36dccd51c2612b436d47218942127c70986db883a3742337ce231c0612ac20e8dc08cd70cd423a860d2aa5195622a8bde88eb0cd42aa847515be2b8223ac5550a5614945fc445b9986335425084ab197e1d746544335866a14640ec81e103610cd632a837f2a7a195433583350a42116c23a83791b222f641938a8e866b116c32a83590a3207640f0855506f20dfc0d88bd10aaa303c38081150aaa155c6028a8903f20cd222dc66b0caa1554293851b08b60dfc1bc8bd488b719541bf866b0a36149c32a83590aaa116caff83271515116e0f4845125ae116a335c65506b214640ec81e10aaa19ac1bc81b1178204542aa8bf90e0e08042ab8bf1066a29ea335c65506b214640ec81e10cd619bc36d837903622f1c390832715011c865e3855717ee04543d3879f0e8a226c54046db86fe1952337c37f180119ae32a85190aae076428e8bf328a60de45d78bc30cd61e4c5cc855717e615645ef81e50de20c5410e83cd1a4519ae1938a7c8cab14640ec81e1036511d62ab85551816303c23a8c0088b7156432a851b0a3a2f8c22d8a068cab15542ac863d08b62f7231eca010a4e28422d0c45d17bd167e14f97348aff37bc27f8e168afb04f44aa45778a8a158666a8c9105b6327a2a2d5871aee0b6468f45018a824bfa23fc6670a5a1ad203ec01100f90c162d2859b2bfa0f74b60957c843f03f4253847e801b087c387800d0c3e0c143268605043d0c1610f846900190a061398219042a0a04182827f201a42cc16d90a289b30c74193850087eb0bc47d443e18d2a58b21d0c72b1a550e1e448831911150cde33a8686866b04f4aba43058432085c85e901905b64322179c169070d087e10f82f28503086412dd0eb20460b6c869421f803a005403f96d683370ffc21440e583fe0392050c7030c7d0136736945d1d2d0036026800d08c20034b9d804d801a21ac2298876801b01342be800d04e6)))) (q (q (ReplayFast.packedGroup 6 0xe4a914991a9762644262911921ca26de173902e93233da44c88f9293633da44c8c2e71f4d263e33a814892cb1734655419f8b9a067a1c1c3830109076630d81d887db439482a823f21590e0ea43801d29761b3c4c8805500b2259400c859b2b2e0e0c1f6895f0c0a09d413d870f0c9a18748e883412dca2424ada84bb301d1d5e948840c87db0e0c3679487003a52ec2b0805908ea3e0c7c982411ed10e0ea4380550d9e565c00e94bb0ac257bc02b893f132201641c1898f1f4213043ab83ec931f00744c74383a90e57bc02b8383127f0ee4a5d43839322521c02a801d29761b3c2b095972e12574c02c896500ae57bc2cd8067077e24fc3ab97a7070616dc302929104ea4bec21447578eae117c229860d0e122cc4acc864c93231b3c04289911eee3fe41738fc093330a9414d8b689323521c00e94bb0d9e263e2b0847493174144870823f2155259609b876f0525258e122824b201d257eb1397a7052e0a942298b6c92bb1d7c16243838706154c597495b88aa2b5a4acd6272fb60cac22f963092a71784206490d84a60e8a403c09b0a291b3e36780848f8b0e341be85768d9f521c00e804500b2006c237876f12a2166c2e28579083a03b400c827b04ea09b41c683450de119ae91386cf254915b62c685cd076613fc32888070ada1f1438f866a8613422c84985cd01fa0ecc8098f15212a024401b86510b1a0c22420c5770d820e341c045119ef60bc416c9146880f3c2482b818f1ed905f6203851082f305f40bc802a8103166c4208045121a103c235844f01920202420c61f2db90fb659f80450b3647241df80670d0621040428b1107da2cbc95396dd08d624321f6c3cd2726584c1f6493f88ae52ec228801d0ac2016402b83bf00ce025c49f84bb0a6a130427880f503da081c3ab8b2f0706115409b8b448eaf114c5908b3314662a64b3b8321131a2c2a1c1caa116522c0451c8b2f167e2d041c1813d01720f340b483ed0f7a1d5a22bd70108ae11845974945b036151249fc541297524e60178c7092673b241f2919e88db11b4924492f88be22c2491c46110d9246606280bb08e1243608797f29217242c22f8455138a043c597490b968a271c229810f166123e6498969691eb1664bf048bd8682489a459c57701e2577a445c06100ba07aa10fc651043d16c62d785b12bc121fe021866890ef21dc43f8fff09563f7243fc49f09423f8a43bcffd200d21ce93294e890d702640f54865816e1854494485f850e4742428c46f0c0a10b2426c38b2f6a17fc3af895e90975e8473d40f181e22642423c0f112b520ee07888f8905f03c4c13482981e25ca240cc0f12a712026078966a8feb03c46e447e981e237623f1c0f119751f4e07898208f9f03c4ad447cd81e2608a3ccc0f130111dfe078903a8bff03c42ff40bd81e202f23bdc0f12b951dce07895208ebf03c49eb475d81e251c237cc0f128f9042e078810a8deb03c49ec46f181e24b42375c0f1105d1b8e07892ec8db703c447a46a781e24962337c0f1250517d607885f48cd303c4922457f81e249022bbc0f10df107ae07881ea8ac3080c485455981e2608caf84557923e1a1a004c0090006029a2aac039006e3db22a2c05904aa4dda19ac36926a10b5e317877685a749e4937425f8af615cc2e241e582d24f2a0ecc5f70c9904d60d6879281e304d46d080f11af20bb467340f181e2079413a40f18dc6076494b813503ca34d407889fd1b42339c1788ca3035a1afc20c953b08420e046c3849d1afe31ac197825e83cb04d46d08ce705e2328c1698d650682557c2bd86f103ca512418a95511b0e041437a8d4d04de31ac6cd876d1862010c02c8255120a4e02169c33505ae0b4c68f43b599260494a7e4335855e0cd41da857688eb003ca1743b581e227f40d683b505b64c1471843b581e227f40d680f113fa4c1468643358db633aa0f4c999063226720f0c4c32b9904d607889fd066a04d468f82e319d606b498281e0826b0cd41da810503d20b9c16f95651b62078407889fd035a130cae6813518ae011c1f28dd0876b1f3c3e98d7683d307a419ac3351a3e0ba4648433585ca1f8a0f4c6f103ca087418a820f01e227f42aa937d0f9e07842618c1529a607a417382df1c4635dc6f28dd11b620ed408294490b46165c0d6953b058a0d042a48e410c9e3514352866e83d31f3c07889fd26fa341c68f8ce119e20b8ca2484a519d60cbc1a0953b18c233643b98d1883c334341738e3081e30cd428c81e903b207842aa85590f32151426284750aae158420b841d036203c4353857f0cd228a43bf89ff1bd231ec27f875c8aff1a9c28c81e10f320cd42a284c503b215840d8841d082e155c23a8c15187230f4610857f18811a9e3cc83350a8a13142b0841d082e155c6598809197119a628c81e10f320cd42a284c503b215840d8841d082e155c60a81531b02361c6358d8b0aff063caae456188ea1e6419a8545098a1584334857f18a119a62ab8799066a151426284750ac21d7c32886eb093a1a9c33488290e621f343bd8cb32aa2103c64c8c5b255632e23e6c5570ca20cd423a849d187a554440c8c2a8ef7054c6c39551081e34d463592ab1b151d7e6d087e919a91bae2b084750f320cd42a284c50ef615fc3548da102a633522bfcccd02a6366a2b0c799066a151437186eb0a32) (ReplayFast.packedGroup 6 0x280253cd19d1d8e0f948cb4a01923e1b6a483d6d1120d2646174906291b7041401540d981b2236a4bfc0552cf5257e4af8125024e264a4afc99f023a26ba4acc70911e21b0242cc2e505d240d22f9c09b12a5159e2c082c2844723ac27b404b82e6144a00ec1d703ce03d2005c00b010a57bc00e85f308a2002ca43805700aa21640258c23019a565c2148223131a16dc2d2962712165f6c18f845f0acd002ea5d800b096e21642f98451003a308c4ac95d3085209d4aa794a30a2653c4374942892b329ec2f9400b80961efc005493f84d2179a434c09b0a1d2166a5d800b009613043dfc2e505d242523a5c6df0dde1932367d1f705e2421a327c29304d917ce025800b0be6103c25d45f3803a09ec13a804b1846002caf785f3117a0b9417482cf208d17ce2f982e505d2420484b908f20f6405c78d83b30122063c07e8053041e5ab22f9c41b097513664c6805700fd007600e804b0016107425dc2e505d2422200ec60513fe007420e804b184613621c1c29f2f1900762108605082e10740258c232bde52ec0339487003a015402b898d077212ec4ff85612b2e0e0cb84962712b25f6c18f939b0acf114c5ca44bba976521c02b86050096308c4c6841d008a006c00c97af0186015400e85e900ce0efc04285612b2e0fc4b8487bf0f7a1ff440e8b910c7640f4bd343b192be242a1a2c381258d0c2613a834504f503ee376851481b30bc49ca40a5a09a42a411f90dc809757bc052823d290e015c49f804b0d9e308c005811501b2108420b8309201a41348118f0920a2101c827820f076200dc06d80a9086202443958715247203f407d85f307f103660528c2300160364184c2f1216608fc87540d9abde308c00594bb209a036482b84bb09821054184907e81b3029411e86cf20a2408c82c86331e12036c005883f0e66205c470905a814b002c08a80d9014a103c20a841705e252b42b3905720463c242039059015218cc399881711c1159e08a82f1295a408c06d8f088707033421486052f5e242a052c38301b2002c08a80a505e2413c82b9051083a3c242039059006e02442e694ce814b0e0c06c8c23001657bc2b380a505e2413a052c43107620454178900d1e12101c811820f00a6168c01b809101b6029439587b324721c541e883f901fa03ec26a85f389fa414c95290368707036400594bb09820e0a2b3c2f120990e0e178905481b3002c06c840f082a105c82d9181232243ac7a1919301b6063c2c896468447521c00e8019082a105c20794bb0b361714387864d2b6a187494895d30109036600580d90446416c8c0917d232200f420e8f4323260244b59818f29b1088e20d918081b343ac8be95ef22ea416c1c18f42801752ec00580d904450e0e2188a8884473f2c262918e81b3002c4c8838304aa08f4a5d95ef01b2159c2f98223093a106c20e864f201a41347b6905720b2083c2d184bf0ada414a327c64f1df21d2c7e4464f893a131425f918d041a1d2c78e8f371e76193c79f474b8b9a00e4b598cab0ec21d943b187690e622044a918839054245c486690ae8be73efc26291788acf103c111cfc1098a45fa06cc00b13220e0c11e94bb01b2088c2b384c7082a3efa2b3cfc7098a462a111c2231f7e3db420b8ef915b63f22111c4c520aa45e420b8f3d15b6463206cc00b297603647b684c520a903661c1823d13221654547800b01b2534c77c40d9870608f44c88595151e3cf4005c5670e96002ca5d8223098a26441c1823d10d2480426282df01b200e47b140d98b9a164410d87610eca1d8c91c8f630e6220440488cab2a4617ccc1880ab0c62036442c486985ce002a2b3c74b001652ec11184bf098e13144c88383047a57bc20e856705ce47ca2b3c2e71ec62a3c06d8a890ace27ec218872b23ae21a48ee474b80160b9ca5d8223097e13148fd800b2976088c26289910706095411e849d23d242e420784171ec647cc90080db2d661f7c31987610eca434454f8caa801752ec11184c5212a57bca5d8223098a41dca5d838304461314005899104aa08f4809907f00a6168c20784172106587c84986332a2a55cc17182d104fa407c82f8a872085193e2d1856c801752ec11184c51e2a088c50094bb097e131c262838304aa08f424e95ef12fe424483b83b30016423480885cd0b1a1aa410785a3107220cc407864f0ca61da48208433020a1d2a005c6512126404c2e6858d001525fe1118a01297612fc26384c513221274af7841d212241dc845809109fe420cb0f843107f21f2c3e387330e3e00244bf4a01a976131484a422393220e0c12a823d297657bc500841b083a103c53c8f7d1ee63d9c7ba8f7f0762014c2d18f810b9a083c24e86a9107215b42c68833101e3de432786530ed23dac11181110e9529e656f82e71e062b54048803904361d843b287630ed248e4398881113f602ac80485cd24de60c42f982a10a4a3f9c8668f8694030e0c5008a7895bf0b9c7f74a89951e159c5444a9f8fb61cc404e8009153d2b6e31996b315af49e44704ad58b2216548044a9f8ad6171c24084fd081928065008a7a951f036c545c0392a5e27ea544c0db012232844fd4a87868253c253dc5c313fd28065008a799eee288e1738ff894030e0c12a84d9ad8e170ca48898d17222804b13438789b20e1a500c3272e5527f631988e093f7)) (q (ReplayFast.packedGroup 6 0xa645c24e4f921e1132720c625052538c638e89049c575f7414b8ab69c475f7414d8aaa852352e402c94b7017e0a4270bc01325e9385623680848f8b1c3c3e2496b8a3e25aa23fc36b08fd234e37f88d29c2707ecb014e0983f23822483c643120d2546a59895092c71c14bf549019c222402314ce110c51090612089629317197c4c5417f83ea4a02040c081001505f60bf817c9173051445c4e11ad320032371c21d0dc538362d985769c170dacb454e098c2e3eca703c1f92ae920261c78808901b0d844064e05854621b2701d26504625a92175c2eb05da3f2a700d1c1238a12bc7ef4d0788da00346834dffa88a37fc59144bb897652b26ffc9c3053a2bfa6fcc535085937d60b39464928b17dc5368329165111be192832914e111b6302846f08d917de1938325147111b6b63846d0cee17dc18b894501e53466189945f11dd0c3e68c8215061d37be13d8309070117de23785f69bd309d46f0826c8bef0864236870f0c0a19342de861d0576186cc0d85f701e609d4a41826c8947128c63f91be9bcf092c7504de59d6e09348284de184ea0d0413d4dd9978e0dac5644dd78cc259649134d8b8072378248dd45f123517de2368d8b0bed37468b2917107ca3af26e4d1631d760f948b74dc1a38e47741f28ef28f4f1e9c52bc3270632295a6dec37504d9043608681ea9aff45348a883e3229d11b6b62846d19c3181413d4b0d961a28d2484d52327ba49ba428c85121060b348a0485199c20b3489c83e3226509066298241048a336a18fc32b063e2952236c60510a2002c387846c90a3181413a83bd261a5cbca7883410bca027442897070e1e16f469d846d2b6a142448449639afe314a06cc0d91f2502964b18aef07c60292577caef21b536de18c832714592e4e5c98a70991b323451e4db3858252d41614913922602626d8cc01175e0d745e14dab968e0dac5504bada3a20064b7d47758eea2eb26d1d77304ce0d4c15f88e69b4323ac2794d078c3a341a6cdc07b11ce23ac08584f6813302641364d97a3fa31ec8de88769b231c3c19f4d8b844a4c326c4d60f0b5258a41ec45f788de03ccb638545062a0c3c36f86ef0b4e1d2c10c92250bed21861f3915a8c8f03b407581ea8bf3045406c436386c62182123c2b5204639c4123900c8bef0e3c32385f70bf219fc3af8316918b1884bde42b5856a2314126824b1d0935fe6a4823f19c92bbe825823f214d262e1a182c292c7262c4b18aee8eaf35fc87246dd8eae16221f6c6dd07d9361e90590d910b23e526c0c2f11f2535fe75d824d20a935ee09d96649af30f9c83246e398a61b8a6bbd5b90256359a6b6c7010d664ee4a3f40fb83be03ea6b3c1db013e23ba6b2c38f11de00ac0f5810d062d301660281ea9ab704ecaab4b93965a0c8c5c94d578dfe4caa446c88d14d92bd605e8af49a9b28e4594832116212c36591832116192b6e3788ada9a8b00fc77a4d3d8c425f1269dc91f0f892bbe816909f0482438228dc51b15dd2f8e5f192309a6b4b841ec800f09f248c2214c0472462131c2144d2f871e162433f875f028d349e736902907ca409a692d10b21f20f8c8804a23a1b643841f190dc897758dc25d8a229a4707dc4d94d1f85ba40da68cc67f062534369c58a5c9a0f179c2c44d058efe095a681c125024e286a628c5930b2e5e1c84c469b86ae1a6c628419da53e0672680cfaf198e0f940dc477f8b561dfa67ec28704ad2bd605d88fc95db2bd4295851d15d933dea148cf58dde138a678c0e9193a042a63cc69b0d3e24da337c38d0aee19bc63c4ceb8d360d5a673d1671d7e0f948b94ce1a0da0f8c83b4cd98a565d8210fd25b265e087a446ca5314d2290c4468a6499ab1a84b154ccd93760c744ca4c0580323012661d265282d32fe3e692e6997b100c91e4cbb83ae079c0774cb9acfa5a5453f4cb7a86a4952659c0f107bd32b612882451d1d1af635d86bc99571b9c1a183129953017411c40c38032030a651d63b20b5304682c8c111f91328638485fe993f011c9194c9989c257f2648cc9113293256310827d04e60e44387891f0aed324619089ba991b0c8458a4c858dc608e263fc4ad10ed31ee43b84b123f91e9e3d38a6c8baf175c63cc69b0b11030e00780c298e327e44f9948b13e914467bd85112d424252635c4b11ec52e9ea579463174d1ae60fd86b892ab1bfc4aa4c618a36149c5ea463d8c7a146c28e8a0698b707ec4ce4c578f9a1342628c69f0b11311e04d96d4988b1c241f044a7894e12c47ae4c4182164b9a61fcefd1e06129477f46bd8d7a15da61ec541085530e60d58208986330c425684af22d130c68b284b1232130ae2558fc6985312c425791c09847211c1ee467f8cfe19ec2c44c21813605cc28a45e18bc215da60ad31d2c31304616c912a981f400c8e14c0ba85250b41494c078bb61622602c02102991d763ae81a703422b6a5fbd67d2d2a297a5f8c65f0d4529e653c8bf11d8a0f8c7614bf187ce0fa48ca4beb9d5e45341f2914e97d3391c79a83e51e6d2f9e8a8940b1d5d2f8e26084289207239c481809e97bb0874629875f061a20a42c44b6d8e121b0a5a0c239124e23bc0f540c38036030a599c4f9282d2cc6ad6845313d92ba6a1d847095bf002ca1d82550016072c0404adb829a07aa54fd15905e23ee2543c10512b929ee1c882870b56) (q (ReplayFast.packedGroup 6 0x4dda69bd377003634da689c525141913c622f954889df495491184ef09e216ccb1a4cf79bce39ea608c6172ccd2e5e2cd97e0961f0c740388b1516222c3c23086ff027a30525c9c2d120412b6e8d5905f05c6425254fca9f2091294e173902492f341548a982ed231d242e05282c6911b482c86c4877858a49f4aea417b898605ea423c90f088d146e18185270a35047e08f8dd89013185c5ae4635a94618d2288c51107bd1e4e2a0842c8df32f6c28e8bd28c8f43d4835463182762e5a2acc55920dd181e24b82d48ab3471c16d913488b3116490b4511a586211a0d2c1ab034a07aa251c6771ac9126e04d8512863f0e3c052945685230b1cb6887ce821b57a42ac8a4f052e29ba052c1090219020e7468e1512160a440218115039602942288067010a5f4caa080830f2604cc02b83b9131a11aca3686f9072209044468d7a8523242c0e5808105210b566cb8877095e128a148c291010a242c0e580a508a2385424d84fb2fa63a3412f8511058a0c7c74197a705aa2e4460e95e90ab30a94bd542d585aa3504aff849915ca568c7b697811f510c7e70a80a50936097cbe9890b0396021414884fb1d1a144416283bd0d0a54742288067072250a4bd7827b06b2156427b8139198e181c18f90f5059a25e2303cc111a82588c3188607054a4e7c51a46079786597c533455989ca12643238ae507c237ba288c51124c90ec61d88a308a230e3c0a58a532919126e24d8e1504be5f4c162851089370a44052808501da03ac48581cb1c2a5244a23825f2fa64b9c2118e8319ea50a491f851110120b1a237c46f17250d266898a38861328b418c8a308523126c04280a501da03ac70a94832fa60a4430384f9061215641c6837515b60d2481c45599d1e09b429cc60d04e90c2624d80852922385405282910c0e1a1427c97d3290603b40758539071a2b6c18481812f5e156420f84d08a733a3c1a2826d0a7209d42cc841f0b8a3064961877a8c0f133c93e85108523126c1de80a52fa60214a4880ed01d638541c8829119ee50a427c86850dd25ebcb6e8adb04c209ec2b98607070206940bb94429baf0474711449b810a3854052890b290603b407587e30396126c27c8e8f1bae5dbc6f4841f082619ac2684dd7810a385405280ed01d61f8c6eb831128525ebcb6e85731d39375e70a80a5121602140e580eb01da1f8ca41849b0d0a11aca4883770b32237c91f938d04f6375c764453982ee14e224dd44704be126a764c26f07022b942a18efd0855375e61e88bf1df90d26963834904e1344e6898a188a7314e44be4db786f206d2689ca2f2c8228f260ec3292ff92fde13a8ec904f5242ea4180a5010a360402197cf2fa6020caa0813300b6015c48583b9131a11ac37c8391048222346a446f9814a5f4c3c980eb01da010c04180570df22fda485c79309d206b44854bf78de20684a374291852257b2529cdd70c8d22366db97c1111918d6ae1838086370ca4192831b14a50a9e4af82a717ed0ec6aff8a38814b0294042801d2ba65b1c60e84ba814b37741d88e1500ce3a3404294831d1e0074ae996c7183a3cec0e58f45018251d422697a70a8a344c22f8b91014a18d27a2c40d15ca3ba4b1383271dd2256c08e8fbd07c63eea79dc085003a574cb638c1d1b0321646c04f2fae2e28ea485c38b0f26081448592d49e47183413a827b06ea53c278fd65304f517861b694f08bbb17742f0490b834220ea31ac0cd121618d4b5d94752fba5e9caf48a2308be1d14595879f2d9d18d6b138ee92b6a2b944ad98030c6a1c1c5a24f159676117c59c4effab463e8277ec9532b6a17fa774d72b14ee114c5464a23823a05721d8ce8d076126c61608fb090b321644d843b19c2a288c0e5808501020074ae996c7183a12ecb8d80cd084e1664bd785c50b5650a41d84ed184064c5a60ed7d31dd20212511ca231bba109a511cc1d1446385404296c72fa61664bd797e10b8a1b14040857b0b562634162842503c23b447ce902d05b24352768d627064a3b42511c085019a43848118f2521be00e451190e9302610bc21895ef21b9288e70a85992fc202045114d81a04636048754ee9a5ca02f43c94c858bfe3212764c261070130766ee8c1d084d33de1de8cf6983b0214a4880851d92072cb8d80cd1c2a3ba4bd79429076242dc8da90831eaa477c60e88ba9dd338542cc87769dab18341c04ec99a4a385476497e09da32e4458584591a993b262cc84269bbb37740404ec7820a5e12762c449088e51d40ea81e32e413b0e38886772e793a766f082c68aeb1d142ba4e97864a0ca453345f9871e19dc41440518bf20142733c0411ccd38ae99994749c4738ac71182a52fb932369738422972732345c942c9aa0e0b22749c1eb050a2632747c5790ae21712746d49101090f1637484b7078a144c331890f2a9d3a162bb94291c693a0ea2a97b69a8b00ec6a24e67807200f477e4e2b9c562b42731c6ef0dd2198c4874e5f8bca10aa72ec49f23f535eebd388a727c235ec515829f14752c2e5198b0b06422c82191c3231659396e2958a209cab28bc1ae8a3c9af72ca451888a727c12c36aff8b11168e35ec51c4323853e2c1218fcb0d063e2e2c1918a6695b316741e4495b95b2256c5784e51a23243e425591148b4311942d04af785422bda14dce5105360a9c4ee4e51942e) (ReplayFast.packedGroup 6 0xb9c8d642ef85de3f6454f89911edd2a7e17182e11f010bbe54f82eb85d6416c1778f6c983b30748d482e305ce417260ed1a9183a4142801d21522a93f6617282df05ce3f6275ccec11d62129475c4fffa4720fe22c1c0a5058115d638283a30b061e7c0e485749ffb48f4224862707bd3fee14393769e530aa4ba6439980b20e62716ce2d2dd22d22751cea301ae3ca2506c6b92e8119fe1138a0c862f19fc18b4905844e2412290c63d0a413fb68f891f3094247aa7f3c1a703421bc27f0c0132c9915f6ba088a70af93f7e4bd844c9f6b014c7da4fdd88be2bb27edca891fdd32f61c682c082e705cc28b48e5805625ec65e4205a89255b410288e49d1700ec1e187b10e661d9c05394f508ee3a2a7e1d105300a3a927dac27f12dd3ece1a794e885370a6c5828b49054227227d8d19b23460f947664b77ae962dda1a7d337069d3ebec0080c701960f6a1a7c34f2c1e15bcb1f4fab8a8636da762d4f11d892c4eb9f84d2941b0a1c4824521940628542908a0c95ef2bdc5894f57a44e1342772d10d1eae03547724fa994fe267c1548a669f3b06cc96c80989f0f43dc87e84a121f53e0e01a803f1c993dee10b8229050e28027bccee124053d3ea0b925529d12a561ad8a949e975c746094e1b81aa3c6a1a7d3372c1e18a4be1828c823f047c3ba834f05a915f6ba08c930afa2752562c41f01e50c5e690813311de041418b47759c362b143ba4f4588c2117c4e3497b818a25ea02ec05d08992bf630b861515f91ade35b908a9dc306a40d181ea9a4300446904ed993de281c1b489ae91d7027c475434d83d60d344854af395e647e272ed2572b8530febfb8bc706b62eca579caf3095630fa579ce5d23890d465e18ae106d230021a7d5352eae0d441a7865d2cb12bae579852115d524ee209893a9d1b10942208cec9d17024480e4c3f894246ea28bc09b0a2d129e61f84a71e963d3a744c9f90a5626b273bc36926a53666a3d95b70b11365606a98129af31c1c0f24ccd8036530a478c8f10d8521ae04a886a996732cc6bc8e7499670f8c1f48e76985f04143e74be7a4c23cf2586cb0d094a3b841f18ed8961b3b747734a8789f6308c27b4a57af22295a4c5cb11063a28e2339c6731d191efe5948367168d0ec603881ff0ef258621a5c34b0d45091e23685c30b6e0ec41c78311131a19dcb1481db03a6050c65986030c3e19141238d9908ae5d4a123c46d048e115c86546038e1e11b400687c50f9d0ec62e1846d07620e2c3b5831b1b3a30bc1768ce4876318142e1860306362f9c1ac846d0f7e187c322824708ae0ec475b80711ed11efe2e187bf0d06180c18d8be706b216f42db870f08da003432685f50db611444c582471ed20ec40388ec1161a3a9c5948b2d05ba1bfc9f0460397ce170c387846d252e08145438d950c863a2415a8ccd06da20bc3018b0f00e203741a44e899b2a1924543870f252e08142db97a321e62164043847509f20f7a6cac5c3150e1c3c94b820517ce16f42db846d001a1efc34182b5199a365422886450f8a1b6c1a4831d16222c1c549964116293656236864d24924a2422b836d069201c477382e71cf12a1e38785c3150e192477e8f78950f1c3c94b820517ce16f42db85c308da00343df86831d12114432287c50db6091c1a48d9500e22a1a744c70f252e08142e1846d0c9a4924944836d048e115c75b834900e236564e489c5109e26a25f3c6050b86365418d870f08da00343df868317ce19143e2882f20712f9e2e1870f08da49245f382b508ae5d42617c8af07220e2c6a48c2f07d23d147b44c91992226fa6ccd0f31b3209441228e8b07c63a22780c07114613b761f18edc98af13e462b94429de33a8c88183e521f5399673284b11de131ae6358f009e9b3b4c06a8f4c9ef3180c2f4846d1b2a4b741b682471eeb27144d489c906c626f27b4c9bf2bfe2712618d7472ee226b2615cc311f7630ac7e54f67a1b63a641f490e09acf078c6b34f63a3223f1c17890569ebb07c44d14f5b83fe07d44c947218a561c827aac311063526567aa89949e8b01c47aa4e879d820bc472b4e6f8f9a124a67bc6211c612c3e58782e705a239ba587cead059a3a02529d12120960b6c8b4494984d216223dfc5b71292294c387846d19ee10d467a86870bfe193433a830908a2363c6ca8d6906da0d2466687bf161d36666cc824504a23a1a6ccce9b049242724a4cd990c8a25226ccc70f0e961a1a4a4c70f08da003421a86870bfe25247a2823494a711b400690e51d76463482a8f3d04ea1db452985e522f131a66348d831b323524672876d185d24ce49991989eab28c414e8a2a99ef32b467b4f518496094473c4f4584ca222a79dc0191bd137662cd94bc95af164456b821a86370c6c18441838036060a351c5e30d452b6e6ec912492f32b6c4bc4a538e1e2524343488da416223452990f09cd7607415a4d978aee1dec3164cf7a1ca3a8412490a081ef439407b8fa08eaf1d5c67b875704a2365a39bd02d1d3e093c87042b58e6e091c15a8e6a9dfb4b34bbb90e09d9319fc18a4e8d8cea0f7a445c5ab2575060e00c8183111538562cd87769bdf051c91d4de783f25e4a60ec2ed22a10c2660e83089bb3460416d90509b2f3a84127902e8bef17dc1948a6c950f39c476082db05e23a9c5438e569af75ee482d4d659116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x314423680cd06aa399c10d87650e621ebc0538f351e86496c77c4355a0b23c2482d904b209e3db42aa903b24b50d167a182f11df10bae089827a857f0bbc81c956d2802150ca52411382260e3c1c6828184de131a089c08304aa16ec2e0801d083e176c603821701da01e403d826f124e0a04a14891302264b1c81c86610ebe1a14264957105dd0a0604185c10b76301c33882172bde03b4075825500f201ec67a890704c6366c48a902509f5088e41886171699008eb33883110110076033808304aa008c140801d2d8e2634af7949100f60bac25d82bf29823484a00822310a10bae2368ee92c4e0c9c17583452bf2597422f813b17290d1623683450caa2ffa1a2c46d1dd207e4193812502ba1d0c3a2929d0f3e51fcb928c1328da3d744ad875918190bae907940105d50afe25d940115b50a06b63898d29220a0200ec08304aa5b1c4c694910502020c12a8023057e5b1c4c695d30b8216ec00e8c0704de131c089c5d706a9007604182550046574c00e96c7057e15841a284250a821704a4885bb2bda240c48381131d8e1a6c7d641138d061a1426184b51052044a1a2c5c10b7611b42ec8419126e4a4436e954f139657b426984d125321a143e642bf884e37e4aa78274844713ec087c6750445008e060808304aa50ec2e094910b7601e403d80f50406008c0108027021e243c67a838710ba122c15f88db09a215041a24387804e243c01080c101ea080cae984fb2962123cbe385171d1a0866213860d0a91043e04195d32d8e007406080f50406008c013810f088622e410c8581091e57543428087022508663628401126d04be13a827b04ce0e02011c08300f201ec011802b042e09d4041807b00f2008c01580c101ea080c0f682552d8e2634a4885e9025e0ffc1ca846d04320e1c450832112390e56139894b112230444a74387aee60d6410c89870ba257ea140c38705010e0e1398217070e0e5210cd77306b209cc30b8382825f020c03d8079004600acbb98219042e030407a820304aa574ca1d9491084a1b1435f86e906ae0d12011c0c101ea080cae980830b8201e403d80230816573c201936b11ca247c221842709c613e4097826f05dd41b686d84cb204541ae8b184cb20a9419682b84cb22c9418e26585952182592479a5061a1b6408c87390eb20bf12ac26540998dd21bb41a3865f28520c4404c4113804e044c3af8936a0bb43f42659034a08716a484d5041893e543a81dc7a90f6248e4399951b2a4610bcaa1405da9d2017411d5029893a132a812c0bf285221741b850218dbe5a02396c6b72c8e1cb257aca632bce080c57a95dca03f130c262842a8b5b16b4bcf4f4b899a106c2674bd99e962f62620c4e518810d2e3af834b0aed405e2a38c3c9e8f3d1c5ff454787c2254c36041b38a8e06ca361c6e10dd21b0a805c3410b051ade35b906ca00716449b696b29ebb14ec9a64f4d8c1a3c8c2154b6d8d2e2db2430c4ff1e9a21841738b0f059a3d461f4913690c35d5443082db07c6448a7a6d75315b53d1eb8f8bc29a5334a49324c5198a241c26cec21500ca00aa6c6cd8d1b393c6e294887089ef24c427b486190c23ac2773cee71cf20b6c7544ba388d60f625cfc501294104c6a518130957f2afc18c97d6957f2e8c55f8525173d3c6689d907905b647722b3cde10ace37a2789cb01167e2c446268b2e9e1f150434b93f69e17147c5e94c5b9152316a751c8a91d4607dc4fa4ee583de3d72765cb1d15f20a844de4eab8cde30ba751c8a918b629b2721c9f313ea14744fc4cd999b25c3a243c021090e368265ec225287506c60f681b12e11316e0ff8c5a92bb32f44ae4e418956127c8894e0d834204b2701d33919520a3a6f2d16905b644826d1ce7d1de60b6c7554be58a9a15442a98be48e6f1cdc6b3cf511bc923ae475980c9a771884bd94cb39dce3d6406a910e98f707dc0704c059e9a43e2585c2352f7a4b0c7064aeb95d6445204cc26d013202546024aeb9dda03547af40dd9dca0374751492b92563b2a500c1332982402a4c8d111094a446a495c0d51e8d2206b848d4d161658cc390888082e705cc2a445fb8bf62802386d7db2f751946801899105c60b7c84b456d9ace263229fc5bd1a7513fe6599074898f51bc177417b820605ea240c1770a7d0dc67088e40806b31ec28c8aea800b1c0c495400386e21c32000c033005e00d478580671c863c446ec8f1b097e3c4c328849d0006103c78784c71e2e13fc240871f0002001420e8f190ada15a43e383fc91b7086446d4c07842e301a4c3c00d08da261a4a7c00d08da253a48ec00d08da2472450c00d08da22824bac00d08da25d246ec00d08da2372678c02719e12d0610a8b4086ab368c1aa4d7783c635da53dc21514f5240e03d8902909b1c444264d358b5234d269dc70f1a7515b6250856c97bb08645ee4935aee624d26b6ce032c5131fe1b38d6c98f70efc63d4aeb877e31fa28dd5370a362baa402c6110c26201242ac855045a005a809c06504ad23ae0ed81e311d50646799819303223be2808c08f1a564b3c12e4e819cfa3a042558e748a4303542904927924e06ca807c12b025200aa799cfb922aa063c79940dd81ba036c725500b820213da7add21322d119ee0fd8f5a828f15ec33d81469fb3189491f471d8e3a08bc377891a953f0a844f24991a0c2) (ReplayFast.packedGroup 6 0x1d948a18731082619b64fd913e8bf319b42fc8fb68cdb44b417290468cab0354823824d00661644bef96470eca061439487310f5e029c0038077225a411c01981531f6e021c24e8801226e17e66ec84c5228d02064b980808bb3063c1cd45d186d60d9c54b456d8122490c9ee93d08ac358a4af08e3a8aab5dcc38485bb0b8223c229dc01d2bb90e8e45483a2870b1b7c1c244e3970e5a7c5c644df8f660f4226dc085048d1306236800d1241128e30c969c89231b04245c6930d2224da04cc0990785102e87f83c2878b3e1c7208990873700e4a7295da872f08f4bd743959a564f74a8243879e7e3d941738f168707244404143558086593a1a3d27d2946516a1a2c25528750cce33b941a804701bc011431786563812180c13b063a384a148c9210bfd09ae152832b0745088e09e94668417020c75041bdb02e4d720d8c32710d9057e04180f2826b12e4a60411388be057a085c5dd1b2d02667338d4480970c9c46540238652522200ec08304aa0074005846b2d8e26340258083292201ec2e0801d001611ac06094bb04aa01e4b6380990706008a04cc00b297613e47fe841704e9012e041807b0b820074005846b01820954a1d94bb00f2085cae996c70046130434184f908863ff422695cf082e159c1e240238046110c67a844c804722e4b60890f11c9007604c820b036204d40118113003a03b40758451010617042dd82752e0e09ec235804b0822088c1c68261068e507413488e7126e042c0de422384ea0964a48822314ba0c745c342238a320d642368b91305a1fdc3c7938b044614ec5c6831d14d5088e1c085430a7a2f044068bd48133020c011825506220ccc00e80eb00f201ec07684a304ea09ac49b8c512c5209ec04c85bb0b825a94131820b00ce524409a898d027206c418b87030cee0e3c11e846d019a11ac02596d10db617d409781850a861cb45af8bbf127a2ed2105c1b10226007407680eb0106524412a894b0446082caf64223a92211ac5dc845100ce2d9414888d7179506c609a80230226007407680eb08a2020c12a846d0362088c44e8a8d04ea09ec105835903762932111c3270225082ea48807900f6098c25187a683770a7cbc588b4836306c409a8113003a03b4075808304aa01e403d820b0666128c193870708a2019c11181bb06024edc1e6846b06890c061808a48868b2914180c2632bd9088e228846d0729082e0d8813502260074228806708da11ac105822314b229dc542866d2a61088e3838321172a582c5ce420b803a020c12a8113026a06c4235802301da03ac22885c100f201ec03381bb04e640f43fd87bd04ea082c1c894290c4a098c37786e9122a239c08586628417082c193892d1491082e5228321169906f63388581004637a4331404b80f201ec215809d25f6553c47385f30922012a0ddc451116a208c3ff88b083630074235867501060954b1480230226007422894912bde1e9c19382752e0e09ec0d883590446082c18c8a3e836303b4075839104c6366a09ac113003a1144041949104aa11b40de846b036204d40fc839707362a3453a83450c7e208c3ea934b05222a0a09ac1b1003a5244235845100ce2ee409a8301179504d60dd81bd02690c060898083292206c412a8291ac521e9a0d8c01d0106524423583012e12008c22885c10b760954033846d2dbe08040fd8703068a29940d88d9914d64d5c3ca827504f60dcc12c83591a1906c60dd81bd14d204d626d87bb2685008e00e845101061704a4885bb04aa01ec033846d0bd2008c1809709122211ac20f84132bde06c409a96df040207ec38183450c6e299440e87bd125a29a433a8a0109f2214c60388ea804717a4089801d08a2020c12a81350522008c1aa9491044711b45c840238522044ca48846d172204d42f4808304aa008cb34942880470074a4885e9026a11ac011801d022617a409a829108d61144190822324b90a4609a85e902260074041949104aa019cb14898d02720a4419394910bd258a44c6813905221c1c228846d070e0e562359631276d0e1e2f4845106ab49741a2c60f0c2e1854a14846b14890a46228831724ba0a4430786172852290a18bc45108da2f342358bbb09be0f3436693b685231144b39860f285211ac0114135803a03b4075808304aa01e403d846d026a0e3c199831109461f8c18b86850bf224dc15d846b08260a44131856c862f020c12a962906220ccc089801d0b8252442dd807900f611b420f8413184215b495285db19ea13245799429062e3d1c42c4135822652443d34113803a11ac00e95ef0106095411e80cd022604d4044835520463c24806904d2096406401d834486ab0bac1c38d8b1e4104d60668083047a04d407680eb06aa0bac1c38d331e4243242bf964720c6239c0c2849d30890e1eb248f251e6a3c7479b80410b463ed21aac0ed01d6020c6729023201a40642bf827f04e6239a09ac13520463c24806904d203215541a2d4f50b46014c397953e826b04d4175964906890bae2ca859722d104d686482f11f15044e00e808304aa03b4075807900f608f4066821702260bac09a84a300560d541ca838719ca416c7b6900b1a3d0e1e10b835508ee132c3b28d410e620e1a1cac76b2016331a1c3c10b19e253cc4fd8d8286ab15fc074876b19ca363426541358112008404e842b026a)) (q (ReplayFast.packedGroup 6 0x263493f873f110217442dc473f962a28f45968b491c122c122e8c5d1165a0d9455245b9a2aa45348ac905f209103b607585db04da020c13795e700220afa075c26f02e2176c075826d13960bba075c57f04de05c41c685b901d603b443f82ee8b730e342ed821704ae16642d5846b0bae5f342fa457f803a03ca116d11f0b1208b4162419183223ccc79f818d1f8d05c613785b9017e0e4410182172bba098c04188e70afe05c22dcc2030bb600741378ac51f3915ae05f83708a97175431643ad817e24021d2c9cb11b50286073873f01410aae019803d1cc1092624e8c8c833f09ec6de82748313189c9ba4081874a058a003d005000e09247fc4007800e3e0201ac2611b65001e01a8fef1e06001c8048081033d00d60408e6903123f8c1f28fe90b524cec21c8f8907b2090c20884e10069001e0c48fe311aa0204734800703120aac7c08fe3200a0f947f488f504ae0eec20f8035806a132a155cf811f4e09342a54249831216e47f141899f0209242078fef0836401c20e90091e060eb456a8188849340147fc80811cd215ac78180d7082e33442cd868505563fa469a84410b523f2c1248f8115aa59247c792fb0ebe232a2b5cff90ad63fba394c093249e1d622b5c59b05563fa469a842f1f9609247d38f8115123c0a155c08107ce39a2124c0811cd2166c003823d04920aaa204d29108110eb60408e690b36001c11e824305571ddc7c4419f9cd21db47d3418981225acc0cf85cd073614948014007810239a47d38f030c0a40240038fe30312401c7c0876d07d23fbc2088ff8831318bc30290091f4e3c0c0408e69000e3f8c7c0858f01aa0934bef964709961d8c29694a8800f02047348fa71e0603540178605201218bc6698ccf1f02093456a97df0ec21d943b180f90e521cc43c08811055a0aac13e88eb200e0eb4b2496470012029c2f8856b0b8e3e3c0c4818b000e0224045826d00ee0cbc6f081930426542ca3f48eb9f4e18148048f03010239a47c0876d082a3fba46acff90b730fa42a5c0811cd10b2611e808281033e0404180811fc60b247fc854b2bde0f8c7f4454b9e06152c8048255085e02047f18fa71f1222ec3b287af047a0b247fc8a891fde0f8ca8790051fd2540c20c80348a97095421780811fc63e9c7c488bb0ec620443b287d9047a165c1648ff90bd218cc2f885ef0b963c0c13d80db06b2591c2a5846681030b247fc801d00160204217823d04aa3e047d3943b1f9623548048ad50b72576c78148d5882e3f6c78145b98ec620447d38f810bd21644319926f0bde3fbc2e384031bd2232a164c01d05923f8c20e800b0102103c7819009085e08f47f7951b1f02305c3e542c98b720074041823d04aa3e047d38f891f9622ec3b087691fc2497c46a8fe900a6168c86684332a7e09f417c82fb1f1e064c16483411b3e306a46ac0831f023e9c12a8f8911761d943d787310ec248e42cb8041194a57bc7f7842f1e060244a8d95d907f202ac8048523083e401a2dfc4110d9116e600e85b904aa02122dcc01d0c9619147d386492012235c7f188d51fd23e2404285a300a618bc668823d0b7216fc7c08fcb08ee0b4c3b08fef0ed210cca9f82fb1f1e064c3af92fa91af11a400548d58c9240247d3862f039632947c082551fde0b4c7c448cb859a064a0f0cfe103c119e633c8c46915332d41788e0e91431a2c28e8d56913b078c1898ca891232bb4bd4486d8a56344a42ec85d1eb6464242ec85d230a12948b2485da42612848b04859aeca2ffa428caf7137520c63878686901b2b4479489ac8fc71f8c6af48098a4e132a3f1c2db1a8d05be0b7941e8fab00ecab547bb94064d4c4f747b39e12391c1268f248207040c706445988da116451846f59d820b6c7534179aee605e437a4759807253d2397c10511aa5122396c11d2d2511665958b29164207ec22c46dd8e22174a129c07503f21c14129826a8d9b13f4ab3405da8ea0172362c5ab056917862f0901c8d7f107c13b466d82963eca2f0c5e1219d17e602384c52801178617390c2832717847568193228617e47a845e18bc2064c00e80430cda44dca6986af801633d49e7800d00863f847ef466d8bc20074021819322860f8c9e7913c8cab0074c1c45e1a08e3edc172912c8327064c86b4495820e4bac27084950d32143421e85f485a7164416988ba832719548529047047e1afc89b85971176132c3b287310f5e064c8a58413083e3cc4336913f22920e6c06a9041095a06147569145228e3edc110c043245d064e8238655214a1afc89b88bb0ec620443b287af0e621d843b49237047e132c02086c508223cc48a48e27208212b485f9145228e3edc10b809d0d5e17c4801862f0ad21b340c98529225e1b740538007044209f42f08f4d17b11b7632a90a5208e08fc06a82a11d5a4334a81913c8d9b22ec3b287310082165c11f80a927a20a84003896e8d5f35d4357852d225e02a406a8ead008603a47f3922e8d8b1afc89b90470caa429445d87631022165c89f926f0eca1cc43b092390ed208fc798866d0eda546c1508ead085e4334af7913c8d7f19548529047047e1074207841b1e62452c89f91490d275acc2c885cd01220e6c3b090032472520232ad0d71e621a4432a8eac8cdb3cc433690468d2309540414655a08e093406a8655229617e489b847707d2) (q (ReplayFast.packedGroup 6 0xdacb5e817f01b606721c8c07110ad0e3e1b298032bfe019c22880f2871b30dc1d0438b80260ae468c4371a70a4ef21aad3270d650ce61ff844e85ff12d4bab42fb84be0dc40b142cba82e22e46ce41e783ce09ea0f8c4ab000d079e0f881e7083e3f4a0f3c2cb1f9a079c0f88efb05963f347ca84191fa20f8c7e795ef05fe072a165c42103e307c416580811f2a07c477d83551cb21674bb9845101e6310c21784171fa2062404889390e5648e419c83f90b8e3f542c486590cba1a9cbd6823d05f50d5677d8f95083a105c6ee800b1fa63f4417fc23d085e0bee5448f6e859710747e94241885e2a220f8c1f1059609047e942cb9f9a3e541f483e31cb2170c0e58fce848319240f8cfd71f2a07c41208fd313fe0b2c1ff8efb036a036c3068fdd09d621b450a42cb884a09060f8841308e23bec7e88fcd085e3f5c7ca8fb91ede02442cb824b041f0e6c23b84cb0ec2148c7ff41f19f9a3f5c06680eb1f1a3bec01d94f50e661ec4455800683cf0fa472c41df88621ca20ebc1f70e92519a0d7c77506b209c407ac26104d25f3204cca5f024e2862040c08118a6087437b81e7013203d41d782573072002c07dc40f089d03d60f381d701ea0264629821d04ae020437b81e730721134005409987160e4404c86f70dca077c0b1833f1a120204207841b01f60e4404c838b03be058c234860508a2020c4578995035e1bb4372838f29a6306436084f91e2631a41c7838b192211bc03887211891077e0418cba835f06bc040859b24620044a5e86ed071a1bdc37281d707221814963864d0836306436083f6835f0204a5d809918a608740f381d707220e2c077825702c502660f88cdb29f21f8a040c09903be09c41c8838d29e202046d38c6d075e1dac1c8838b048209ec67486050b2e132c1cd8a8f1b52183420f8b770a5a36b2040c08104f618340d74081875e314c10e838d03ae0e4413d92c70c0a0064040945904ad077e10780991a62353c0ef8d4929f20b2c6a341df85f6077c64e42fb87220e34a788d550ed6327466d82410b2e0e6a107c259013209c20efc915193502660ef820f0ed60e441c58c9d075e026413786051056183417d94d705fe53f426584d11a36106420f97410b263a2c2308cfe85ff32743b583c1191e0b544c3841f2c92036c45442fb87220e2c5bb838f16a220ac64e876b071a1b940eb83f705f6061460c85970996199c1cd84191bf502661c6839104ea53c41aa83af18a202646288c9d08561dac647898105fe314c3b588bb0ec620443b09239093a0e441c5882b012217341cd83fd0d9a490a04ccc9d07220e2c213882b0ed6026426587a91a2a33e491c952508e10d561c8838d193a09d4a78876b0076314c3178c5106aa02641e787ab047e204468a926f19f10f3e26595a71a290d566298c8f13020b4c17fccaf096237ea107c1df03e3326c6af82f119b5077e0ef81f11aba336c12094f91a8e083c166906083e31dac0ef8cdb0b2e0904631803b04361d8c4088115071a0e441c581f11a6253c46aa839b297e490a0f8c5970076086c3b287af25921d8c40887310ec248dcb2481f105fd077e1c6839103be14641aa86052e850d561c7838b075e0e445a88163048253e43b58c53043a095c17d84cb093a0d5217dcc5319be0bec67241dfa9f2077c6328c5d05b632221d7c01d1975077ea7c81df041e343c71b82db1add083e1c6838b1b25077e3b5824129f20ebc629820f071a0e441c58c5103be06b41c082750d4a53c43798d1b19be345467c86530b9a490c91a80911066205421783cf0e6233cc49c95ef18491bce265849d2aed077e376838d0dee1b943798391071621046878185073609d4a788df0835f0e340eb81df071606bc3ba44db88da136a0f8c1f124da5744a8c82ff2a0a14b437e89250ea250e24c3cc9705e2350a4c0ce3d05e233224b9cc952e1523162d58dee828f085430e8621028e23124b7c2f105b63be490e8f2c92b7007403f44e989d225f24a7d5e712f9252e4bd8448926324c46d0493d88da28ea496c42d085611a4aa74631827a18c2493ce01185212b48ff491d8b1e1f5248ac18d1a9d0aae1558f77006239e2489c49d29ba3e7a0b7c68f02dd19e62c7926e84d707e413544878026121a1a6c6ed0699161e2c386789223166c69a44e78a4e139a481c287175923c662d8ea283eb07d4772448186fe1202075c46d01d523ae11c857b042a15bc7ec823291ab5474543411f86b2047a440cc5709a5081610294008aeb0a942ba487f9a6e48ea26cc01d09b121361c88f7a8eb70e447494759842e21321b7c32906dd0d3632f834c8cf315ec33c473f8b525fc22fbc23d0bed140e345851d0a0519ae2c484051a0d0a0e3fb92a110060e243ad828302724faa2dcc46d0b7209ea2e8cd89288d16e607582708367080c274837f036513a648895e689cf07ec4c042bf808e12fc98c40eb81d6176c137860b003a03ccaf38a6308d6107420f8413294a0afc6c49447061e19ac264808705dd0afe137801d01e6107caf394a5083a03ac15f8049010e132493e9038857f579c15f40eb803a03acbdf84e70fd608c411297ac89cf09bc075817184c2131a076c4e71f5d03ae0b8826f01d64c1417740eb84de18340b885db042e17a427480eb0106057c5318451083a03b42cc87772dba247c2358685056a) (ReplayFast.packedGroup 6 0x38e46e39041093a07c471084951c5d090e0298e3f10f210746e782431a3a127c6fe841f1c72322c61392390f52371c82081f11c42578c717449f80a638fc20988788487378c0298e3f10f2154c2a88413191637f461387c30e32166432483772cb634b20e3d51b0f9219e2029cd1d00a6071c6e7824307ca378a121cc8b00a600cc2a982431bfa546cc0987cb00e6305a121c053038e373c2d48e2f10f210e499d841107b234b471c84e10486132c24f8e208a73093410d41c79916014c43c840f1bfa1db46b0405398aa322c01c859110f21b542a981c7037e1b4429c8dcf00a610446fe951b246a1f2c91c87330f52537c70595d880a714e46e785e910f210ac6528de30592014a29ccc8b10f2103c20d8ddd1bfa38e411e869280a7154c2a886911a5a014c2d183d10f721d9c23b434d8dce0d3418944f780e2171c39c815888df30cc18d43f7811e02442f042a58a8614f469484fa83db4cdc1328a7b287503fe0758fb3042a52442dd857f003a579c11e80ff0c1e1144075801d08da03342cc85e9083e104c306846b100e241c13e97bf129a07b415283f7203639d21fbc0ad0b260fdc7228e811d150fde2c98f0d07ca3a2c2559078815b02b483942a585ce3704448925d157d03fe0758fb30afe0074066960d17d20bacaed87650e62104cb2489fb218500a674180ff04fa00a2129c25300f2274c1a8846f0e224b7415283f688df01e41298d8f06a337fc2e194fc84a7291c1298351064e2d7a1a8cd8f0e224b741a883f7955e2dd45b88a470a564f1c3fc8d9f253a0db44c88b5486a301e44e982a588c22dc2129c07913a62dc4230807916e2274c523807103664e5c5b985c3010a3a620d9c07103ee1fec3fe87450e7650da078c1c90b8d03be07892e080f311b403c8393036611bc0148a4716e63a0c19580ef1bcd00a61a880bf0366020caee846f00f211b494795e708d64b6c19282b5043a0fdc1298a7f14e60a940144253843a0fdc1298be1158658721fbc39317fe29f42fb8253854a094a1c1ca7d023a2b821a8c0bf0366020caee846f00f211b41a883f7054a13dc5408a210706117c73b44f78e0e0c7c13543f7872629fc195968e86a30fdc1c9846d17fe29f41a882a526be1e8440f832b054a094c4b1821d28762f7a237c1b300f22bfc59c80bf010657742378a3508da3c54b66446f86ca2a6a1fbc20103f229f2114c327063229520d9c1b308de00740d983f7044e089411480bf00f20e4c13985c11202160453195e70b7214e41c0883d04c21a6c31595b119ea49f427b84fa8a7329ec29c43f7836602fca1483f705190e0e72d8a8081df1e8c3ff80ee863f1e8c3ff892e836701e42368b730e0a291c19381b316e20e3ca368aae8367291c03c8b7528fe1e8c3ff846d16e603be4978b7080f3524403c407b8ed6010c077407984e62d7c05f846d178a299c5e18703130e1144b0c87f9104e0c7c56495dd04064f04033808300f201ec1c18ba503661dac4c181eb178e30fc28c81390d1a5a0c96582e918290c7e533846d178a1c0cb0c87fb0e8a581c5c589951646089418f499580ea0ca4511499186be37d24c3c46d178a02fc96b8ac9010e568c5e1870314ce117cb038ff3171613ecb558b23010601d473049818b224db410d496fa05e445c79391150d26441a4a8cca307ea001c16cc2d903250fd616d83f4922b164448a483f81aa20fa492c167067524562c6905a92173d0c4b78f0881030204b3c49058102315a24ac081092923ce0408fe690d7020443548d581022bd245bc081201522ce0408c40869702041a548af810234122c1c0810b0522a60408eaa8bf702042fd488181022c2a429c0811ef121060408ee08c070204301483b810230ba419c0811cdd20be04088809057020446a482981023592288c0810a2120660408cbe8feb020448541838102060a052c0810149069604081a48bbb02042ee47e9810232123f1c0811d091af604086bc8eff02043bf475d81021d723e9c08118451f4604088b28f9f02045a040f1810203c23e6c08110751e66040882e8ef702044144773810220623b5c0810fe917d604085f48ebf02043f4475181021f4a3a7c0810f9d1d2604087cc8e5302043cc40bd810202f2390c0810ef51bde04087728de702043af46f181021bc2375c0810dd51b6e04086da8ddb02044794669810219a22bbc0810aed07ae04081ea8dcb0aa42329790853311b43879249095a170c041981b0532170c39b8afa85331b94236800d0b7a1c3c326861d0c364924c0d85c30e965f9414c8b21146201c477187d107960f34592885316461bb4767923129a6004473089730e591bb62e183bf161a136c33088c485330a640398e9e8dcb11b42e189bf0106267403a83291d6d12b62568b308a37020c15a44ad88c256b2181c51b291e0c0c5fe852b17f107c625681f08d9b0204b6887cc8d670b9c00346a783c65d3a32ec08110d609b22e3c1f7276114ee7a289c508c62d12296c08104aa385c16387cf1a7a097a291c3ff0d91042e040868502150c8e4cc832288df02fc29d43fd802200841e0431f8fd60c7a1fbc01d19f90dc63fb878f06e10c7e05f8e112832089418f82632852239c67e43cf844a5064131891a878324144a843358a560cd21d7c4f91a510e8631083ab0eb222da1cdc4f90cea1d3a0cec11d0a56)))) (q (q (ReplayFast.packedGroup 6 0x1872122c27d04e61892121c0112b55014e0298282830f014c0c340d380a6034a110c0532841073e02981ce839b236c68c41c78e1212420dfc2850f9d06a6236882b0d9a4be20d1d19120ae0b6c894417b9c02249c0f8900081c316a44c7850c812f330c7d9405381c205ec0d180530836320a029c0e10352316404b8c87034605ec02984af1a2e103c63b41a981c206a463e8097190e068c0bd8053083614bc64141a981c2317c07081a302f612fc0238097190e014c2a7854d081e106c63b8c83307a1aa43e387f105b614cc63381852afd068e0708c7300a6068c0708c8309566104029859301c2025c6438c830816162a0d1c17b01c2025c0298411190e31cc63b85cd307a48e43d4880f24b631640708c8101c2025c64380530f6a594c637417b910a038604b805302f6220c0708897110e068c17888a283471aa4122889f29a621d2070c17b00a6025c44181a310f621d425a88870352227c070887d270e0b6c44940e18b1a154c0e380e08353105443e85532a361f2c39981a310f600e417894df0352228a0d1c1a3113e06fc43e852f082a225a0dfc5532a361f1c38f81c708f9068e01d8dd482f7014c0bd858d034606fc01d8dd5078603843d687f10b1607346f584111c3107360d181bf00a605ec2c680e10a9e15442a681cd0486104465884bd1bda2fe45f9853d09c2088427a4243807616341e187ad0fe2162c3d492371a220bb416d8daf1ae2489c45e832f2a3234fa0e6c05302f6068c0df803b0b1a0f0c17887ad0fe2162c0e684111a2107362c682f101c233ea0dfc053037e07342078243022a092a121c1bf039a106c2078df3048632c425f83d11bd9092e67d82f11961090e0e681bf034605ec02982431bd611f43ee87ef0b16106c6f94243881e07360df8db9034605ec0298cef039a36fc297857e839b10446e2858b0fe2204c17694eb05b6369469c88bd1ad506fe0d1805302f6163436c8553037e073436885cd2a361f2c91c87330ece203c1218cef13f65acc49485ee8487106c2a9951b0f8e1fc42c5871f08fa386468885532a361f2c399803905e2537c66281a9830a0afa0d1c17b00a6154c1fc81a3035256946e2840f038e37ca0d4c1a302f6014c0d4841b048610446dc42438aa6071e2c68cc083531b642a981bf039a1b4401d84111bda546cc0981c70f9624a43b384771a15068e029817b0b1a12842b482430346154c20892351b71068e2b4824300a605ec2c685530076375425881a90822068c12541a98aa6104428441a38ad2090c198849d09f6138427285e10442010c0d481a301021bc403f45e182f61044029858d0aa648d427acc3b07ca374a198c5530a9e153427a8bee848712841fc849d00a605ec6e282430076375470c8107066200ec2a983e51bb635642f08d951be515a633380528943014c333817b00a616341fc85530836103c91a8df287f31274029817b0b1a154c35484ab094212bc1fc83d11b7e103c284d2351bd50fe625586a90b1a154c6e1840f246a37b21e8c17b00a61aa428c858d0aa60f441fc8509081e092a284c553081e52f42b992eb246a374a1fcc0971b6a178421543d18d5216341fc8ca719de1aa401c8d53299230d4bef87b70aa61544027824d07a215a44c043f9881e154c6ec824ba46a32c20bdc09700a605ec6e5824b093a106c71984af1bb2332a125c09702f6372c2078df70b36024404b817b1b96014c2a9854f07f21f1c38f87f108fa3874c1a8ccb0496106c719417b812e38a40298593012e05ec6ef85091c3a13842f08df7262a03822f0c4e108722f92284c09700a6164c25280e108fa37dc38f84110f5a22ac719417b8076014c2c9809702f63874252951308f905ee04b83e5189e007402985930bc238cc25a85090962332c1109459008605ec0d486f08a13153c2a680e117f214246fb45e1812e014c2a7854d115612ac3d687f10a6206140c78221199515fe2088dc4893f0074a2c4331ab9a312a125c54f0a9a60ea122c54f0a9a22ac25592fc812f014c24f8097083a221420b887d048a22640488c27249e24e2122c59d0a9e15341e48421093a309c44b87c70e3e1fc423e853110f6063c25f88a2812f127c1988097113e223c2cc824b0c0a08f412287771129092e265888681c3309c3e095d8812f025c24f805301c235f42098db9184e17843e540e1812e0cc424f80530b2600ec20983c30f5248e46138d850076164c20983c30f521ec491c8767184e092c67d409786621924639809711ea08f42bf4097866231cc63a86490bd2025c36c81bf039a1b442a8854d190217dc27c8c090c6e0f944118c1f0e7a00740708a088bef025c36c81bf039a1b442a68bff07ca18dc60f8823003a1cf40708a028aff132c62f4331893e014c198889f083e014c24f833118e612746e284af0942329c2bf8dbe8bc31d9c677824b8b2a092caed457f820e227c2098db90122309c3e587331272573461a43318956129419882431c4a225c6418e190076104c6f9857f1a7e09bc68882ed1b5d15fe2a9808f01261f2c39994df127206141108c4a866315fc2f08331083e0bb444345e184de107c444457f8962265c198841f1146594c43a4331883e0cc224fc05319ba0b9c6a54243895612c466240539a3a014c71f88790486315420e8dcf082637f46458c2724721ea41f28de3083e) (ReplayFast.packedGroup 6 0x11a4925860103b24884697853f11020ad20dfc23d01fe020c0df82b484a316a43908339258506fe74785ab247608dcbd68f3b2f6903fe10381b9047a06fc23480fe837f50ec2d593370e224a5c0ea81d3074e38ac28597b50eb217fc65592c1037e5de207fc23d037250ec2d597ad0eee38541038711252e074c96e80c101064efc6c785f70bea4b041ff86c9085603fc29a82a7074209341288f6c8bef08f404187568b7f18149254207837218ac30f86ef047a020c388825f074e0ad41b697b3118a006c16340c1837208f404180c1040e57d20dcc711074e17dc96e81b906da16f4236800d0b6e08f404182b52c1e48ec9bb867708ea16cc32287370742093412883e720990e861d084a11d0d0e8673895bf1c9906e62fb85bf0b6e16f41d0823d0e224a5c0ea8137303a006c31092dd0106139423a895104a206e22fbc23d01061c44afb854f0bed16fe30285bf047a020c38895f70bef27fc6b345bf8e2219242a7d5f708e1144e2a783e91db90d56a6284e100361a1440c430588e2583c182423591821bfc1aa41bf8b5616645ee412b8b7e04ac2e18083046a091c2d5946d0bee1874289822f0c5a098c02481be8c5b1c3c33b85bd0b56170c91f889d17ba09d2289c6770b86144c462461d8b86020c11a82470c42187c30d86432f66191400c87408b7f16f42e18083046a091c236800d28da074c2fb8c330a26188432197b30c3a006415d91d104e9144e33b85bd0e1e16ac236800d0bfe2f7404d862c8817102c215412b82561c3c96e85c3010608d412385ab063653ec6908677046e073431080130c064994b5b412b8e1e4b742e18083046a091c18d86770b8604a409585bd0e1e16ac236800d19ee08dc462801911521ba430d864312e508d62e1870f25ba08d428985cc846b08d42cd85c30c0a16fc387841b0a860764c0d923100225c2a2dfd5b9131a16fa332c98d063508d62db870f0b3611b4006946d046a191432485f70cee17fc04d85cd083656e4619862d869609d22fbc5c30b7f35a418d42358b6e1c3c2e185bf24a608d22dfc70f0cee16fc2e6d4d30d0d16fe2db870f0b8635a42df981b0c9a08dc30d80192e1516fe2db870f0b36170cbd7842117ba56e423744a9a3d647cc2548ff28adb1c346a645138cee0c6a253c82d043a3b0a24bc9210be90fde20b917887b3125cb14927c878703ac9ad427f8b9a0ecc10d89810cca1d82107c5970122083a02bc05500ae214a0d7c7f70ffa1e3c39d833d0386039a0d4c5bf08e1042e342883a81ff097c911955f1865029e00e8a630dc211b4afb846b01fe029c085898d04ae0c6a085ce9104e903d6ad18229053e340a053c0ff08d633d42fb85a50dd21bbc00e846d0786029c8758f251d32436c01780f50822042c873827d095601e427c82732e2903d686d8f2521d6033421590df01ea594c98290d9030a1aac2b640f59e4a02448758f932822496a053c3c308d633d42fb85a50dd21b8400e80cd014e45a47a1803b01ea45f4a9187332eaa1ec4b7f87d319324b24aee84751a81029e07f846b19ea17dc2d2801d08da029c07a842b035218b42ef8be904ee3c841ec96111932594c27c8f1d094e09fc03c41a9803a25349828ef905e23c2207ac0ff08d633d437486ef08da042cbc48512814f0f0c2c680ff08d61b8467a95f70bee1ba4377801d08da03340538eb1005e06a4208810b2b3245944a681af0d5245349ef838101ea43020d4c01d1d6245743b6904a814f0f0c07f846b0dc233d400e8a632bce17dc37486ef019a00ec05383f30122548c215872b0e6648e43d8881730624b2492d924309fa12743528549040602f44a687d103523ef41f28e56814f00ec1e1846b19ea17dc00e80cd07ee029c39987b12592127425286b30822144c6908c2a8d673ad48bb83e5193245aa1fbc0ff08d633d42fb85a5003a11b4044851308560fdc75a85df0c5a09f44a683e5260a45ac7df83d91932462427c80788a2703fc23586e119ea57dc00e95e70bee1ba4377846d0822151c2ee810b081a253428981af193209d44a6826107022faa1e1c0ff08d61b8467a95f70bee1ba4377801d08da43a48b391931e82164c1e180890122023c8bd90c70822151c0858261129a0e043ba915687873afc7a0893919ce1ccc64c87b10786461a07fc46b08da17dc2d297ad01d6152caf6941901fd19e63d3925d172101ee043820300f517de20e85f68c6f12847be82e9212d189651496cd19b117de236801d0ede11ac2fb8cfd04e917de23685a50c5a177c13a45e1879a59541f545b3846a21fc697458b8b86020a2bfc70f048e20c403286e70fd10c16af7824680c711b4006861d0c3e4b8403183048ad30154227455384f609d41b981ad29c515466f0838081d3010c47c893100b603a20f8c1f1099500ce019979a8a9f46e48d883e71dad15363eb872b29bd14ce22d852f90da284428f8a148a13386c81a44f59e2e035481844e58de63a72257c04328b223cc09644a185ca1aca202c40510d112467248edf1cf63bbc3498eec8787459c7a0803b078612948c9447d8b2655ea21ecf292eb1102e925895287f30fe454b835f162d0fe61b28a948573008415c826c87a310044234331a0aa462c8c68f3d0d2645e2197ce9b099639b215fc6e3046d0a0e18685b30472006c3af4273887a0f62125c46d001a)) (q (ReplayFast.packedGroup 6 0x9bc4bc41cfa0aa3cf40178067231a16440e78063047a5acc156876322fe2044a739179231e43944fe84152315073e8c690e522c6415479e80670eda0fa41f2917900c645fc8b790132085018e75d8717039e084c8bf83e722de2e5c0318d908427073c20e918d081e45e475d8f3d21ca1db482a41cf9d76458c1f483e5039e45fc8b786450afd073e38b83e52fc245ba0b7c16f14fe0a7c533414d84e64dda06dc59122cd00c60a681cf0426036c0a4803123010526178808481b74144207841b0292036a109c01b077a0214109905b20aa58348259417298a135410f90528427006cc0e823d029a021417884cb22d1073e228814d003660742e1823d0b5608ec1de80210026073c2cd9231059651d407989fe839f02140e78e7109963ac20e7c3e9031745a4178904a82df01e47d4414d803660742e0849d010a004c9189189029304444a841398cda505a052c52308e1002600482550b8601840f181d303b616ac09c830b014a49f416282c1115e053432f865b2f06098499b97bf029213e4043847113fe12ea09cc00904aa16ac09c926912a20404aa596212c1904e60048255005a254408085ab027249a4aa5962114a60f948ba41398012095401685ab05b603e4891962124d103e64a883e51bca534c934408b805a5d9c06a8f2d05b63c22016c6f51ce1002628585ab010600b411f806104720c2c0a182f926ee078c09c90231ce240e47848165247e38c412c826f008e416406a802f20b640dc329920f19c6127482592c90f521ec43d580f90fb61ccc40880a92a46002449c82130116062c0d1816f097a195c829418b831620e42e581ce82cb16ac31097ad11bd00b611f85ab00c208e418581e303a6020c285876b010e416c8118e71005a011c0c28f0914a640e406a95770346059423e450b8b56018411c830b12a108fe2d580830a16018411c830b03c6074c81c825b12a21bd4abb876b010e09340d18047030a294c175823f09565d9cb238f428a1716ac03082390616050c9bb849d12a2142c6f284c5008e33d4718450b8b2e01042d5927700c208e4185814b04b61bd429c876507ca1ebca0b95d91e6d13f6122923e847f16ac030823906164ddc04392771ad213f413981852a1e132c3d887b30e6602a411f8efc89fb00a412d44db8342069c0f5446980823e0a01fc03f007a5822233c51323a90b56b3e808703cd07c609787e2837310742db859b0c8a192c2fa82752eea534c373809b12420d2c13d841b08d20df42e188d708da103c22881f1070236040dc82d5185a0d2221bc709117d0ee653183b888630bc42508030880f15dc1a1874e87eb006c97340d79f92035c8c9437185ce232a1b4d4751d890cc6198844686ab33d425b8e62866348f439f88b912f50c1663c85f485af505c12b42d5938a26a44e489bd06e205fa156c41b081e0cc2139c62108da003438786050b7a155c13985ff0bc609d20e7c167039e1e5419e4183830608e2139c5bd0b6e170c3108e03086a099464a423f88d2607c32585c30c4211b4006823f0a7a150c20d86f709f616dc69484db1c0658d42f18751122d08fe2db85bd08da003431085f5013611a42e181f1081e553c26d862d1c0507c632485b70b7a11b400685f501361a0c325812b28da10aca698275069625420e5ca33145628dc6268a2c814307fc05040fd86d2190206dd053010a03f482b8f09080e413c01b854c81af0bc482c403180623b0420e9193010a106c8c8891520b617dc06b4031a0b60214018841b2322166c7a1818f081e45f4a6f8733102e10748c989150d2649bc11e82d71af5035e207917d0bb23d0a042c08501ae3f0406d841b1f75036e04280db1f92035c20f8fc081b73be401d858f077e021406b8fc101b618bc23685c30c8a192c7c984111f7e0244484926f24d60354407849d1cae48e470b983109fa1dcc6a040db81b6395c01d83bf010a035c7e083e51f7a3f142088fbf04e64b243d487b124721ccca8d842f060a0334a9140db803a020c12a8f851f263db445d87612472021406b8fc108e210bc208951b1f7d021606b8fc1010a3f2420e80da810b021472b8f931eda3be406b8fc10eda0b542078fbe810b00740428ef91f8e0d547e48f6d01ae3f0411e86931f7e103c0f88fba81b73f1c7c98f6d1f760b5472b86911f0a08fc0f840d79df2035c72b83551f92072c7dd8ddd00163db47c9823d0b8610bc2c880db15be18ccb59964715121d940c28fbf0fb210541ff8f2308ce2bb47e340d79eda3e4c03381cb1f76093406b85911f92105c7df8a89085e10c47de960f04ae18145cb40d79f26093406b802f03963eec29c83e7151e1d943b18fbf0e621f643c08811082e3f2431992732a4e17bc2f882ad011617240f983692cee208421b84668397072c1f48e5683973e4c1df83f507c608f40e58fbc86ab3e4c1aa8083047a0fd4285435586aa17de11e8ddc8a17142c7e0453fad4a0c3a285c41f1eda3eec61584ca87eb3eec1f18fc51f7a540c7b68d4109950d5620e84171f823be47df800b04823db216acfbb049a132c7e283e907ca3f047de82738b5212746a084e104e60d52084c3f505de0d0445e8cb70f320b0436f810909e50a9e3338006840f1c1c1c741bf893a0b541aa817a81ff117c81e40c1837208f4041871101820034103929703aa03fc0df85bd0b6e) (q (ReplayFast.packedGroup 6 0x4ec2388e94827703cc05383c2826300b402185c30216170400782570b5608ec2918285026216e40db8380826300b4021800f04ae16ac11d80130582022e26380430b820054132891f04ae148c67e85c3021616ac1c08711010e1a1c2bb84c3013604c40d18a29011614ba098c1a31452116c045c071161e022a016c043008e004c0078115005a35a47358d8f026209ec13a835906da096416081ed292214ec1a481710276022c4d4413b84b2087c09d8233109e27140698b1a84672c7c06989c8843f2c4458a8797160d05c61a4898b063a2c545838797152504c6007802d022a011c0218e6b1b1e367ca4883ab04de07544758247051a14ec14d88511e5e51e409d831d12a903e609d80d2805b0c6c047821f02e2003c01692230262058ca1d92e0805b0c6c10f817104ea010c009800f303a0ad4098816304c20b04016808b137a26ec158903701f2448a098c043008e04c44a68552843f010c023800f03d905c60078047008605c40f6d81d048d05c6007981d02e2058c0f697af051d07b60b881630343098414041718216003c0b880bf034203ac475828c83430c6c021804703da488c0d041ed817e010c023800f2e4e06860988dc882e30c6c085800f046605c4047813184ea021c02195e70b7203cc02384c3097204c4215817588d6553a0b8c043056a042c0478087093a16e41ac804301e61144af38047098612e409890650c1a1894bd3410b8086011c00781851ad2042c0b880cd14c6579c4a68081040622bc18d8233056a097c970890b2c1a0bacb23410b9ad2042c0ba81a0821713740854175802a00440078043008e004c12b85ab044a154c2cc81ed04e24b1c2ed81750bae08b41a941ed9ad20054008800f201e53f4a368b77008e154c2f48c9306b22832085c1a1047a010c02380f30b72298caf3808106e606b46c480a71866557c330810b15e658546e484cb05ce47120d0c0430342298caf3894d040620a44c641a1802a0044007900f005251b471686670342010c0239755015a097c16f83712e323ec20d0c1631b120d3c7d7862b04c249940858cb682e351b400a8011001e403c021804703420c6c0b18e2d0052199cbaa834f02e206840b1804700860054008800f201e0c6c014946d1c5a199c04797551f5e13840d6885c83430054008800f201e011c0d0821f035a07b4216421f801e010c10f41a1801e010c0d0821f84e205c412241a1802a0044007900f008e07b42a981a115d107b613781ec8343069c0d081ad002a0044007900f008e1dfc0f6826f050a10ac0f5933b034e06843bf946d06e6078c0528381034e06840f581ad002a0044007900f0086011c00982c100120dc4587821f0a423c32122c16304ae16ac11d41ed801e010c12b85ab04760d3c99b82710b8207b40238015002211c41229577084a17cc2fa8eda848b1ba414582452aee011c008800f19da0d1c66a8635070212343ae452384ca21320f6c00f0086095c2d5823b008e17040f692e108e20a7c29145458c1a2e7a29cc4f9066d148e23889ff2195144e33b85c10db5142e3738cab10760c4a26bc7111b3e5ed42ff834310751356782902b204e135c96444ab86e22b6a23bc401089d0dde370860f0dde10742f48451022a1274343859906ee5ebc27c943109b208f46b4946d11e209fc2be906c8433086421240fb801a03ec23841a3843e068a220ca63131910ce384890487ef11840d9949287db1ffca4b43e78a82071a1dec68d05620d8419d439982ce51321c5c9ff05a50cc602d8568861711c4201844e81f725ec07d423984aa08e2170c02f0e2a1cacab7808685b7011c00e86ae80bf12d4975857b2c42531402f885285a7443c81682e721c1015e2618056859716a4b1042ad9276113214fc4ff05ce119a13fcb910f4e117c33c4241810e568c042414f8382053cac6423f986619dc1c588e714c5087e1b8904484270b8c1708006841b08a40b781cf863a2e2a084c97f2b81023e0478ebb003a023c75d8717039e042420e823f083e458c83582132315073e084808f1d76090412a9055043e458c38b808f1d7608fc23b8761247246340e7916f194a57bc8bc842f2a363cf20e7d0ad20aa087c8b18717011e3aec11f906b008246342c8820d0b46073c8bc827f231d073e38b808f1d76439411f9055043e458c23b87610ed242b421982f9219a50f40e7809d0ace202a120c08f01063aea11fc23d07da08e62c58776843f023c75d8109055a08f41cc83ec842712ac8c74109a2fe023c75d801d001a04248b194bb1bba002c022823d21ca41540ef8417082a463479e918b0c6600e456b918e83bf33d41984109a1ca023c75d8109231a45fc041823d20aa0efc00e800d07c645bc2d484432bde016c00b906b231e33d48c182f1091e021402188e4839f42b40478ebb04fa50ec86695ef22dd04260478ebb0e2e04242a2825504e61dda084d17f0c660efc0478ebb003a003438b90ad20aa5cb43ef82d3088657bc86291790802110420180e90212463a047c1cf20aa3cf40338be70eae084c862808f22fe1074bcc9162811f019c0e7808f0c0a5eb412b875721ca415479e83e922c6077c8b784172c1e09048bc41df8426431482a8f3d07d2458c0e7806717ce077c1fb408f9e7a084c862808f00ce1d5c8729055005e16a42d590b5215a50f42b24213839e) (ReplayFast.packedGroup 6 0xd7c58e860d00050bde17b8b2b06fe35a4551437f85ee2cac1bf8b49168a0e3c4e381850a56131c9e387f90ffa4a7439d84dd2c822c741b693bf160628ec34e80b512ce079c5a193210a6a24ac2e344dd86fe0dac5a442f7968a0dfc5a486ff071e271c0ff836709ba0bdc41044dd864e28ea263c38f0a750dfe5a284f516561c241c7851106b20dfc1ba8aa3163a059c306853b117e2d0c28f84dd253e131a288c5412fd913d6306837b2fd10e3e1c7949116550e3e27a838f167513d65a2893d064e24f49809685154651b45a4438f927a2d14383832711ba020c1c788d51545137655181f30d3a0662263c1f30a3e543225ec6710cc508be0078019045e246a21ec80d087a1e0a14ed20d16b20a744f543f589c20fd4a6242bb8b020aec13644af895e11842318a8c895f269422f89a289573f84257407f80fe0cc423844a388da375c086448d8636023a243c4db08e9116e30b859e83f707ec2af929f132110ee0e48778880f2b6c255961685bf0ba477a419392a2064c17382de81331cb404c43ed93522a4454e8a9309462a621d7c46510b607244b443a58392216a1cccf190ab20f946d14295815e070c9238294871710e4215438791e6480a13fc32b04fd0dde1af839886271a7c49f42f386d60bca141c6df05050c36007871c80830ebca234033808200ca022c04512b509ae382826a80b3078c02c4027804e121a17ec5730b0d0beebba866a84ff07e42ba405b8c1217ea02cc1d31165015e3028083286251b4a2c805911e64b54a7d849d00ae015402d8fe124be010c09a800d05f608f42f4859909b209c42ed88f105fa1a1472e944912ba4f04307837704fe41b4832974116ee35fc60e845f06ce1be217ec91f126e198c3748c790c9d0bee2628ad885d72574186840685bf0b441748f6a8327001c0c982cf12a10b36299846311210516040814504061f34aca42058216081215fc3ed0f290a7e1b3979083af118c03888d90392075a145c47502160e92134c5950b2247da12dc2e905ce3dfa122c9e108be278a11fc46117ad067e375819e845b50ec0a6c4710715042e1168043029a095c00a8013002237841608e9d044a042a116c02d03d9083e6618310829b005413a802d0086011c009800f029a3fec123822c829b00540168043008e004c007820f029a08b612f822c829b0534123422d9d3a07b2107c02d002608b200ac02d00260054bd7820f045b1a14341888d080e07b2107c047008600540168605027723d4bd840158086005411e802d008e5e8c20f8e5120c226dc82e40158276083c2e1801508e104ee10780430d0a095c2d5800f0b72298c053813b0bea142c11d4015847e010c2cc823d005a011c107841f20c2104c00a82570b56005c2fe80130022003c364823b048a08b471d84fb093a41741738d26847f083c0218685002a095c2d58017005a003caef86f303d9083e02185c30d0a005412b85ab002e00b4023800f05a603cc4ff888d03da09bc87986f3266e530c2d684f92aee10920f6c25b06e22e4c81a4165937a2c5c1548b1c826310b4821842a821716046f4402d821604c4016800f0756074c26b86ef0dc21ba4bd7831511be0afa085c131005a010c0238013001e07b40858247061a4ddc0b28602821707b4021810b01e604c41078162846f13e4043420f8262004c12f8e9d2abe166413087770c5107b6021810b01e604c4016804724ca07b40b18faf10c107b63028236821704c4016804300260044107827b04ea19dc11b810b010e08fc20885e504d2067c9fb87090a8e50ec374850b09ca11ac00481ed06520092134c27b17ee15440b18a63062508fe016867704f604c40238c3d17ee1544a70423784ea09ec0988043008e005400782470b6e08dc132827311be245cb2985f50d3224b2107c131005a010c2cc86490eee263422081e305f507b60128327011626fa098c1ed0bfa003c0088013002a00b4021825703da16642d585c3048a09c42f4810b044a08f40238937045a3b5426b94911b1e1c4436e860f0a96021c26188a5093a14e4288823f041e17a41348dc102620b9c20984fe84d314cc4488a290542599cb768ab4841f10bc832853314523bf40388be92c1a10ec758820f1d6908fe307823f20ca183c14f843b026208fe299889114520a84b338b82826337041c382e7026241bc2c98e8a845b089400a8013001e08b411f8cea848b089413785db258e31e41168353047f076c61941ed8b86042c0f6423386e258520f6c27504f6010c12b85ab005a00542e081ed0bbe09a43ac8513070107b6021802d0cee09ec12b8225002209d471a85c3002a23440cf826d1bd224dc11f8c33010e324cba08009064e022c1b886631d1212f4822417197fe0aa45e1413189ea39f2045c371161e035428482d11e0d00b601680430b86003c12b85ab0476011c00a808b282a31e49df82612c1e09d42f4813b08e227fc47890cb17221e9c76d925d0c1e17d2045c043005a170c00782570b5608ec00982c10262114407989ff01164cda098c013058200b402185c3001e095c2d5823b047a011c098825904ea4cdc1a7813b08e205c477e961b046603540f64233859a3aa20b8c47109fe05c475482cd1d6d05c60b881ed85fa3d220b8d6490b2e457c16691308263010c01685c3001e095c2d5823b008e04c413a9337069e))))) (q (q (q (ReplayFast.packedGroup 6 0xdec0cf859b042a51b438485bd032e19dc13e828704c61a1c35e85770d2a050c04389452e1213ec02081bf0796051403c84dd2735050e38486770aee1a5435e868706f6081c0a188ef021610ca103c46f0a163d5a0fdc19b06f6170418d419f86ea066e2cc827a832f15cc2d587090b824ddc91d976f00360b1c0cac69706ea24d2067c0cf0e12170406fc6870cee48ea067c07d0b5617142aa8375042a02ac067946d1e4630f406f823b29ee480c0c940df80fa08542d580ab019e3c8c61e85c50aaa0dd42899611087633d2067c59b08362562055c5ab00fa0854055859b1c2a09542aa837504ea148ca788429019e144c67a885f00222f8a067d4e929ee5b62055c0ab019e037c1a7817184ca170453d40df819e583ca0b80ab1b1e09542d5821529d2052c2aa83750a26071c31180f31872197413a40cf815609542338edb09fe0854a3681c705ce0bc498280848157020c384946d0156505c91195e10cfa01942d787e904f60dec947814b04120d32055c07d04be02ac1ba846709fe218417382f12abe0212055c46709fe0bb453c407d8b8601f40298605278a4ddc00c923b0cee067a046c12b001101f630080530e16193492485c32be60f8403e94cb00221d2c385927b033d01f62368247084e01f4ada40538c921914236800d0e16170c4908291092e09cc04186c12476106c123401f803e51b4067401f94fa014c0118bc3003e36c460080cf030a2ebc5018171028a118c08a85850f361e3c4b6897104fe2ce404681c3016a02dc1de825317be32f45cc408d8b0a1e6c3c787a30e7a1a340fe938f01ce00bc03480ab05660b841c6808d067902aea4c82b702d60e32029c0231786280c0b8801f175e30042c2879b0f1e1e8c39e8db1019e06140fe8971028a06540908117015654cc16e8bf929320adc29e81c304b2014c06f938f01ce01a41c640df88a2066c2d040ab832a048419385850f3a209c3cd878f0f461cf43cf87850d1a061438281fd18fe1ad42f685eb0a3256e40cb9499056e4a1417a816d0a621fb43f992370e661d9c12e80ab01be086a0cbc2af056230cc5cc4195864e0212067c02317862b8453e8087064e04740424053940607f40a285e9029a118c99b845b04a5007e0a280231786280c0b8805304a602d42318705003e29f2029ca03004605c4a0a814c804707ec1c98a671ad207d40a28053040e033c56e813d272e1fec3a2802315364e5c3fb92a10e060e4c5338195281e2af2067cd690726299c0fa81fb00a6081c043811d019d0656a138ec304a6087430b82a11059033e0a2839108ca1c0c1c98a67272e1fec3fc87fd0e8a4a7439d80cf0a0a2cd409e8159032a03541f741959086363c59e40cf838607240ac806f019e06540cb835906be146428f8b19130a2cda1c8c39314ce0e441298d9f284e18c49cb87fb0ff21d1494e815907de0d6406a819502ce4efc2a543ef89f63e821c8c4650726299c15080b5072218c427b439189f61b72103c0870726299c0a28ae1023a021474b831d16722e64a13825310b2185c2538ae10726299c08e877d0e8a2fcc09e853680a735a404381fb0726299c0fa814500a62b8408e80851d2e0c7459c8b992c52509c10e825310b201c4231873480a7367c0fd839314ce35a40fa836d028a119438180870726299c02980712926503c3fd8abd0f7a38ec1e583ee80a70d640a286750726299c3888391040e38ec9328d89055e4e5c3fb878f0a9a059c49286890da615dc3158253054202d40294207828a0e4c5338391040d15361bd8bb2840f081c1bd8b9a840f0e4c1038a66872311941c8454b9712081e08e831d010907ee1c98a671ad2051450189af0e06363c503852b010e257c10381e706da07ec4f3443b9c7613ea103c36b135d05161038bc5087605145718d8f1b3e300c5ff836d2c822ec2103c20702b605160a28a7e890313ec0474145828a35a45e28a0528da300c380947f0f461ffca498bfe88772ffc0a284611409090e0ff84612c3210ec60a415b810e32e40424145a92229fc5e2814517f6090c6018bff0e0e51b4571851f02b5090e121814517f62f1453f836728fe1e8c3a982f315c65aec5f0961d17fd090e5e28207864e29fa0a2c14515c62f1453f8327040e2ffa0a2cbc514fe25d41018ae502ee14f424094a506e604546018c3f04860c9ca3f879f0e8a2ffc44d854b2bfe2fd45f084510289152eb0e8a7e81bf02d406f45478d961b4c31f452f8b3a1084a5e81b4819303241db80c5201d1486269817b00f107d60fa867b1a4502b61d084a1015a0ba47b983e51ee11446043895f0109139e05d970a88bb117494a44dd89ba01d4039899e89bb270c0388a34827704ec26e860b010623d43bb8cad1b911376209838f027617f430584e708d6058c36484dd2875139e22884710106298c00185e911ea5ebc3bb980d078626340e597a715fa59ca09dc08302751376af09223282e35b492a44c7921e24ec727438f8bfa182ca48800d0e22155a16bc44305ad0b568fb8f59211225948f0400380060bdc59d8a3b168a139c40187a528fe2cac1bf8b1d06da0b541b592d515450b5651d800305ee2cec27388030f4a51fc595837f163a0db496a82d486ff199c34683612895000e5a482f728da28ec59d8aa300062cac9808b4480072d241bd8b4928da2a8c17b8a3b05aa) (ReplayFast.packedGroup 6 0x3aca48802b00f202f42aa831a817b00ac03c83850e1202fc34380bd09f501e608686bb06b203aca3680872922003c22880a719421af418d951d0ce217041d6807914ae3bfa086c70901d65244015801d08da4bfc34384fb00620c6cb6b81c680634bfca2f9629038e00c2075c46b28da033c086835928da03aca488451022757fc120410da8da043407594910056114423686c72fd21b0c28c808702b6090404288f7106e4d44251938d07f10436086946d01d65244015800f08a230f421582410a324d441ac8554821b00ac086954f0d2a10449fb410d805604349ad8f22821b1044acc40eba8da02e4067c02b086e1c24007846b0a82405cacc8021139620ba05fc37516d902e6043808500ef033c1c1404f805a55b2015d491017e0074b6b80a7017203ac007846d040e16e42dd95e7009e016c1c08413060a31e41ab80771d8e0a2c17580492d361b7c015822b058902fe2cc801d08da1ddca4880bf08820c6a05fd49108da16643bb88f5001e007405380b90786372427c97552e2a1104bd3810d056a5834001962505e2044a027c04f0173007405c951d09f6107c23595e7017e080c4a780ef0216280205fc0b908da007425980a70bea02fc3068a63083e5244075800f07020d0c63c8cd508de23d41818dd0817f03ac13840bd88d6258205cc46d003a02e405396d70b76016c20980eb2bce01dc5318435078652442f4800f08a2107c2fe8515017a0c0c0439709023e14840bd81450376185c80a942a817b0074b6b8599040613a405e829d061e22ba05cc00f08da04ea04fc3230a56388a03bc919013d003e0078077008e04d400e8a63001e10742078077203e13eca8e8c9f0ade11ac27686a707ba577490140778836107400e8077017249c44a68bf7017e11b4acc8e15052501de20d841d003a16e4b6b8275038e01da05cc01d0836253c531949108da360425180851c2a199203bc077003a106c4a7800f083a11b405394911c2a1a1434181f080ef007420d894f042e003c0539491060a0e02027c01d11a9003e047801d00ee013c05c82070b7608ec20d96d7069a11d400e846b00ee013c05c800f2996081c17a841b2dae103caf3859b0b76201c7a592a50325003e00782070b7608ea05cc01d017e577493880772dae106c20e81c717ed01de02794910635013e00e846d009e3854220404f814e250420e841b047a007423585d11b120be4097840f08a203342488001017205440aa804f00ee1c9c3c6832d11621ff440f846d2c6222d4b7b8a4482ab3d4c8e691d90d2641da0a8c46b077e11442368a4d14ea2a341bd8a828173106c207801d047a107423585d1292219dca2f859b014e071c1158941068a16ec1e38c21092205440aa845100020efc236838d114e158c3fd87bd07d60c9c097841b081e11ac00e80cd07220f345e78b6117920e2405c88d50fc22b2a1c8cbbd176e14748f298131ebd0e3623585d12922029c4a083bf08a211b41c6832717722d945e5837b8c2a0dea1c6cb8117da302430c837b817217821a2d4cb002600440538941083a19dca2f859b0b7600745318275054e30ca097c41b083a0074053812f2dae0d34a4881c7068a0c14b1c4345881e0d1420e80cd23ce3d848498a8b0b2a48021a6d5e711aa37644be42f5ac1e0ee2097c0a7068a04bc235845108da000ca488e1505ea18ec1a688232c521ffc2b687032c3224bc51842f588da000ca1482f4869b0d14236800308a218ec41187ff103a1ef423583bf08b222c45978b3f079a0faa1a2c41d003a11b411e8e151cfd0bd657e97a72cce043215cc2b91d3904be09781b7a9a6023a097c41d01ad02ee05d81b7025d090e038824285db0854a6991f3011e0b9c84142e181aa0b4a0b9d319240605ca163c215047a377439b42a785762524163429d8216236a148c25704bb0d14af74215842a457a124cf01137d085683482e72371081e00e825683f70d9c51e419f816a0a844b440d981b20ba41688f9082031274085808702665004a36810116ee067c4ea813d03f6555cba041fb9866306a0cfc49d010e51b45bb810b032e3484a00800d021e21ccba0868116a2306c6ad419b824a2ddc0b1800d0c1a071a0cbc10b29810656a6a95d50581057e14e8b53153e0a745d5414382be050a0c1c01d0211057e20b841d003a042400541438742167464f4125824a0a9a07ac2d32e22324a06dc0db143e0c6450e40db864e0c7455d40a18c2e02d423280a0819f0494b7a403f807e3dc2055c777056901ee2cb80da80f3023c2a2946d1b1e02ac067801d08da1c24343833700f219dc33892e71722006c339807a819f1c242e9831a8157363c03e81630b76003460d8cf50a2501ee07a80871fc901e638486870ce216ec2e18079003a5b5c12b8957019d01e638486870cee19c40ca82c31b1e00344ab83710a021adca7e40318b561714004c5c100fa066c0cb870902860dec0cf859b0b3215cc2d5946d006256649fb869500f200241048182801300242858c33010a14b4216842b26765d54178960c80f309f4004807b0a1630cc615922709a201e203dc2c3303a006c23a80d9185620bc01440318336065c13e87090286166c2b986bb03f602ac0af80a7017e150435e85ff0bea01e403d8675006209220fdd2230b5e17fa055c1970b3206a405541438b8207ec2cc82750336)) (q (ReplayFast.packedGroup 6 0x11c600e8f6888df00747444457803a115a236c00d0a2d11ae00e8c3088cf00346bb445b803a30e222cc00d0cdd115600e9430889300746384441801a155a21dc01d12bd10ce00687c4876b00741da4431803a18f21bec00d06f909e600e8278804b00740124017801a005a214c00d126d026e006809a882b003448f43fb801a245a0b1c01d02c50fd600e8b5087df0074bb443eb803a53f21efc01d13a90f6e00e8c9287af0074ba043d3801a243a1e6c01d207d0f2600e925e878700744ff43b9801a23f21d6c00d0db50e5e00686ec87230034477438d803a11c2104c01d04110e2600e899e870b00744d24383803a27321c0c01d10cd0dee00e886286bf00744dc4357803a26ea1a6c01d13510d1600e89be868700744f4432d803a2792191c01d13790c5600e899a861f00342c44303803a275a180c01d13550be600e89dc85ef00744e742f5803a2762175c01d13a10b8e00e89ec85c300744d342db803a27ba16ac01d14250b3600e89f6858b00744e242bd803a278215dc01d14050aae00e89a2854b00744e4426d803a277a134c01d1359099e00e89b4849700744c94245803a26ca120c01d142d08ce00e89da846300744ce4229803a27c210bc01d13e9084e00e8a14841b00744fc4207803a283a101c01d134107c600e89f2801b007400641df896a0fd20e7c9b3135a26d422f95fe83233b3473982e71d5d063e5678bb9016e4f8a0c4c6050559061e11481cf14cd05d62c787cb102e003a07fc63b267a03fa079c60501e500e68f784a509623fc2000cce10c0a18bc01c81550b1605d484390851cf2422400088e1102a1cc43d7847d030e20fc16941758b160554302817504d20b1caed87650e6206240c3818f01520bc4659418982ea0bb401c959e830f18142e182151bba0bb415582c7007218bc7fa8f771fee2b5c00340398312061c302862f02aa05d401c8269042a0b1c176821b1fee1d8c408926f082a3faa0c4c1870c0a3ddc17683bf20ce35cc21394f10682101a0c3c58b0c0a1b3c302862f02ea0854163841505aa0bc42c6920502aa18bc73c907d05c224220bac3bf0c0a606c2c585c302ea48ec12341758cee16f42c585c30c0a091c0ba93770032006c30182750576092a0bac5c3048e056ebb7923a82ab3c4479c82e71eb105460bb839b2866074c9d34143844a3b2208fc88d1b02047c0f6412f8976101c60e811f820a0baa086c06702850426a0b85b502723ecc29f84f281e7183406440ef848a11842318ba081bb0bdc22a8463138103264ff841708a2042406489ff001a16741e3841701ba03bc00b83d707a6530a077c9ff001a11442bd80eb12f648f437083970a720b5c29d40eb803622e41ef40dd88a227fc225800d088e211c4a595cf08920e5c00d82bd03ba0754457853a8193032420b84510b3a1084ab083c901a627fc2fe80eb0dd2189cb52850f059a037431b851081d717f422889ff001a48f40f18189002e5a94bf7865b0cbe17d427940c9882e032421095611b6e11444ff844b1b0253f40cd8c9281931084228841713fe112c006859d019248f422486e10baa0f1c06980eb036a36dc6c0826f06e660e40b1947304ae2154a7b40eb801a13142ab40d38326105cab094d3083a0b6c20380470c0a03cc00681df13fd0346aeb8380819f0b1443b8ccc819b051422f801e817b10c404240a78ace09d4133950081030fec3fc929d0ff61d14038814f010205640688186813f0bb425d409184c2545cbc1408190de070cac54079823a0d7c069400f801e4bba015ce651da5009e98d8084803b0074079800f804e19d42d38ba3004e1a0c007801d1b92009c33b86710056487400e8683001e08ca015c0270d0619dc01586ef0dce5244007801d08da133c2118dc9041a02f2015c027292219dc341848d004e19dc93e86830cea00acb83801d2bce196437386df00f25244007893726de02041c08775126611ac394408180565c1c01386ef0dbe007446a947b1065009e0538027013e080c00e853d0a8603ac2fa80cf1da2298caf3808101de57941ac82a509da5d5c23986890822061428c800f019a04347e182e901210336007801d019a02145f4975501521ccc3d8925b05ba4482086c0792922114423687a7041a229c2ad87fb0fee1fe43a2878f0fce209c4698a5b060225dc27140eb804e080c00e95e714c60204077809f001e03ac0d68933011e0b8c50540eb803a579c013820314c60204077800f015a3722067c027013e00ac0d6827a817b17d4bd840bb948604745554027a92201e401380bb070200ac13a8341032502ee015827a812300ac007801d019a394c7cb8ef71f4a3e6c04894c707ca244c7cc4027813e021c085812d260a009c23a828b08d6023c1ed800f003a08ca04fc02b001e10ac05e802b003a027caee894d09cd027e04f85c1003a298c03c9491005616e413a8bf7017638d42a880a70bea11bc047409f81d616ec07580cf013a05d42bd801d00f25244007846d021a0d1c18d85ab0ad61b1400190612f4e027c0d1410d817a0074531949108da0c3c18a828b046209b41a08d871c46128c0c8821303cd03ae05e802b2e0e162400e95e700f2524400780eb252205d413b83810d365a9414584d081d701e4a48802b010e16e42a88192819f00ac13a40bd8056003c72f827480f301e4a3680ce80f3) (q (ReplayFast.packedGroup 6 0xe3c10b83d70c7220943d282ab06420e8a03cc0531f5e0d3cb55826f057a367c10b8319011d014e048800900f2014c16b834f2d560682029c091001201e4302804f07860e34060825700a6089415e40538c0a024403c804f07860e3406082ab00120374a698053219600a4190821681bb1814063c38d078612ea060c057097502460608605029a0b5427c80910c2e0bd47d7804e81831814306821305aa17a415d80c108a2107c20e863b1f460f144128057005212543d282170a023f0c77886ad26bd030616980f305760aac3068213018243cc02b812481830b4c07984fb0d0a1814306860b0bfa053447a85a9059613841ea84291f3e0f14085841902e6112c42081ad018a11140bc92c6812318140a682ab0122085c280860505aa17a4193934881230aac30282d50c1a084c37e860b0bd2367c6b4871106da4a5c12281f5068607440ea811d0eaa146428b929108120f4c12840798c0a0b542f4800907ae367c6b483ab1b1e0db4155824503ea07441098343023a1bf43aa83a90a32145c15d85fd252210a2029c05702160aac27c86051f5e013c1e1838d21961a0c1e7831d0579013e31580cb02a100a66b4823709f50026029800902c61c440608003096600a408e81ef1b1e0e9c14d836d09621bf4275852b0e9a1d52014c0530012058c06080031ad22a44150834c8037103c364838c8013014c004943b003635a438880c129de153c25d804f080d006e00d802919e9006e029802500360024147829304b209840f1898d0cca146c00183f902ca04ac0c1807905525a22014c6850d06020c00d80092876014c014802d2ada021c23a82b50b9a3d5406e838d25c2432a014c053004a020c00482b50742092419381888037014c0048091004a006c19483090cca3d543f580288037014c012946d0a1e0024a1d801b0fd6146c001818929de1bf45848b2904924f2200dc0530012024400d8311131a00a60f1825f0fe9006e029946d0a1e0024048943b00360a3c146860f0b4a031c1ee851b000605940c480290dfa1a3458482c105861e2ca588b248053020c029812e8037020c00d86850012024402980290a3604be0b2818916120ac41248ea68053160c14487988037002467a828f052607740ea81e30eb61232004c1f300a616acbd680090e224a5c0e981d500520a1c030812f003613940c9412f83e60024388929703a60754014828700c203049df8d8f1ad2020c2d58053303a1fa436e87592582128c1a4812f074202940388b33054a0494011406189ae121cc0e402980121c4494b81d503a603046b481f300a64cdc030802d090e272c0144061a9de01561c684ba8013014c2d597ad001209d2014c5ab00aa607414e81a48013014c0f985ab2f5a098c1328261050e0a140e7830f1c2a00245fb806103260a0c91382c30fea08bc0d5813109a238ec0144061805a136c0d380610f9d07ce02985ab2f5a09ea0e7c05304bd069633b889c8053181c014412b869a0aa454b4053825607cc2c582730372091c38786050b6e16f402986830c8a17d404d81cf1ae60a141a5827b034a575cbda81d3303a121c680412b83e619142c585bd0b6e1c3c14b81f3047e018e322858b00a616f4228870f0c0a10d422083370bfe48ec123840f24960c4c2f381cb04b2018c09583ed063a087a14bc6830372116428a8246847f030411f81a58e1e07cc02982730b7a18142db86450bea026c13a858b0372091c142826304f62fdc04681a5081508fe0f9858b0c8a1c3c11f85ff24760ad211fc58b0c8a16f42db870f0dce0df428a82b483e71c3c302800124f649240f980c105320a5c15182eb08a60bd20f9c6050e1e492422b8000839f16c4911834b041d062600182a9039e51b428783670311073e1a683650313128c2384183869a0d141ab81670e0a07cc1cf82b10f210156146923f11d61bbc0e64045847e0b32005cddd04aa002ca1d859b2976195402283c900aa16ec01f85810306105c20781890899060ea5d8655008a01542cd800b1bba16ec01f858107920954a1d8183066210740c4cde906a900fe18783d308ed00ce2348033007d007600e81ce82a300740c440f3803a03ca006c00d02a1032600e80c88a43003442a4143801a050a06ec01d01b9033600e80cc845b00741164173801a05ca153c00d054d092600e82488937003424d41e9803a07a2080c01d0201057e00e815e833700740cd40f5803a03d2156c01d0559078600e81e083eb00740fa401f803a007a263c01d001a131a011c01d0045122e006848a8957007425544af803a12ba1f6c01d07d9015e00e805680ff007403f414d803a0532289c00d0a250f9e00683e681df00740774165803a05921e8c00d07a103ee00e80fa861700741854355801a0d52182c00d060906a600e81a8814b00740524517803a14ca24bc00d092d03a600680e8880b00342024515801a16ca288c01d12750d4600e8350838f00340e344ad803a12b221ec01d0879143e00e8e2c8a1700743dd4409801a10221d1c01d0745141600e8c1a821f00340874501803a23c227fc01d1c8513ce00e8c5a89d70074765405b801a016a274c01d1fc1139e00e84ea89c700745bb44dd803a3dd2267c00d1fbd131600688e489670074797429b803a0a6a258c01d28f1129e006897a8947007429d4491803a3b6223ec01d0cf5) (ReplayFast.packedGroup 6 0xe7409e8ae70f3e13e43a2807702b903c603880f102b103a60cc854101cb01dcbc895a281c3066c1ed40dd80124ff4001401da8da01f400e40d3886e3c2a055c6050155003627c800c819b0a8405040c992220382032c57100c9016e2b8805a8033006418640c78c0a0322062c5ab0a29030e0fb84f6818300549fb40ab81360bea04bc6051259024625c849480ff16ec28940658b020f4202dc5790809013e1c6840f076e113a00bc4e708be005a021c465307e0392014c46308be085a010c387093d007e2329846802f118413340158c0a0054004860b010618342f4801709460b4c20f841d003e367c6b4836d09ba0d240388dcd065d007e30280150012020c305801709460b4c20e860d004207b46c0810b2802007c1b9828a80430024446401f80121274836832f128a09241938e552f21005e30280aa802b181400a814d1b02042c0f6888d020a09bc09684a70e5e040c0d39473072207aa00ac017003e00846cf83ab06da074c00a802909f613b471d94d503250056010801f0c0a0054a13804f07860e3425d8205080d005601083ab03aa074c0e88d9f04de0db400b86830d0a1dec21485bb00861a44032805b078e0052032cc330476121c0c9405b8c0a1bcca7b97cd26d61482021c0172e7a095c02b84e9006b0b040c940218042005c27d8021002e1a0c342877b0852183430285e90a02016c1eb84e307b60f7c02188a7027a0d64450806503261bcc30797cd2cce229401a406586b2045408584c30206381c9488bd303e235445b1405b802e1a0c342877b0852007c0328605009e50641e1838d00b612ec203810b0e5d016e302805a80cb005c30686850c0a09bc021805b809e0f0c1c68c1c8087005c30285e907ae138c1ed82ef2072130c14586f30ca2595c307851d2cce00d65e98b7d040d008600f80170d061a143bd842909f252c4010804f01ba042c0994021802e13e4306860509c60f6c1a881010249007e00b86830d0a1dec214860d0b320b2c00f802100860b5c27095b705fa016c3158143006a0d3a02dc6050bd20f5c27185ad087a20d41b1815e8087007c01086e9002e0b2c34186850ef610a416b84f909c212f4021827100b6097467e405b8c0a5f342d6978f088a016c297842510820bba02dc2092fa207aa021c60d0c0a17a41ac826f069e0f5c27183db0d720d42010c0170d0a1814341877b0b7616646cf8d69075609bc0e8834f05ae16b4bc784f909c208dc236821901e612ea00fc0170d061a143bd84290b76166430686050bea1bcc04d801f1b3e35a4137809704ae110c086805709f2008c2a481be803f005c34186850ef610a4379820f060a007c01080170d061a143bd84290de6083c2dd85990bea026c18283cb0522183400b86050bd20f5c271815f07ea229c021855b11921fe44138361174d010e30283d70bd2138c453852707d614041ed84f9276e0f7c0388361060e1122010c5bb0b32005c2fa809b060a183430285e907860084a1d83d709c6057c22f8461008a081c28e88c88043005c34186850ef610a4379820f060a007e1408096802f181404885bb19ea0194228838d083e10741c78017004239440218015003e2c4c26484a7090a0b5c288401f8a0218142f4801f01fe051200ac0150091010e302841300fe010c6c040218c0a01941c7841d0826107c1c68cf50b32008411c807f287600b40bd84d306a100862cc80910c0a01942fe84410b76005c20e838d19ea0314010822507fa013ca0a8faf032a408424784851b3a065c02440218c0a01941c7841d083e02442dd8cf500b608f41ed83d709c6023c0108aeb180a01c44048e7a80cb024406182570c0a031c06180c1012216ec2cc85fd00ca583c03c8edb2e22108406996a51fda13340b74065871e031c06180c119ea181403280f52e22112c0278419082e556c0df816e80cb042c17683bf1db6505c03280cc818f030c67a85990c0a03cc1e18edb0bfa1054063941700ca042413782ef0216033626281072ba9031e06180c584ae0242061c0c10b32181411c838f011e008406183c308c250ec1eb40c38b3218142fe84410df60e3c1e4823900ce030467a84bb022a042c07484d918160f7c1fa83d707b6050460a40c18122166416985fd01e603041e48d2505ae03a46c040c185a603ccbd140918b32181400487770106024416982b509450246302841d02750086010838f00a707a4193831d04d90086029802119ea0cca029c5990c0a002447a877704be05344c681e3098d008633b85990b7608ac01080c1041d008667a85bb0a261b7433b822b00a6181401080c719ea18140488447089a106420b83ff076e134c0bd843109220fac066850a81231814228841f083a0ab4269817b076e12441f5979105b50086302810b093e07340108079018a0c2c267407987860e3417683bf1db5014e30282d50bd2014c03c82c50012182c1c780910c76114407997e11a49024630282d5042e20943d2826b055501e6029860500f2024402783c3071a33d40958edb0976030c24f412b877e002c17697110555024602980790122181416a82f50c2e17a433b8cf50dba1a1c1eb86fb029a18e4156881b015e078c9508cd7131901e60298079041e19dc11585990b760306a6192550bfa5a9203cc07900a6024615e85bb19ea016c109860505aa1bf417a86170bd2)))) (q (q (ReplayFast.packedGroup 6 0xdb40e981d500020104310803100c21e640284041abae07546cf836d0b86181491d93772e7200c2000c0132bae075438785bf0b16170c1238137056a115c00081b900c5004e05185bd0b16004c2e186450002115c30d86210c0a0ad40a38f3b00d1004e0208013017101062e18d910836103c009858b0012017c30282b512dd004e2c5870f0026010412340138e1e004c020c1b9067d004e2e185b70d06125c21985bd0bea026c0208bf1113a056c00980ab2672025c02c8549011a13b202cc5b70b7a17d404d85c30d06125c219804117e222740ad9339012e02ac2c58009098603647e140418b6e16f42fa809b0d0610cc24b80ab0e1e170c30285dd0bc6109c215888b008213ec2a1820901a21afa009c58b0b7a16dc38785c30c0a1d241fd801301821a0c2fa85dd048e026c2f1842b096a0bfc44580591865030600980b98156162c2e180092f61017e38785c300bd004e38785c3002602e402fc27301bd004e387874907f616f42db85f5096e178ca65801300bd02e6387833701461c3c2e1858b0d0e19dc13985bd306a1d241fd800903b203dc22882b5039502ae2de85b701461c3c302850d0cea0eb42bb8433013602ac3a486a304e902aeb07858b0192091a051c70f0b7d01f61a28075046101ee05980e680ef00246c040698b8634ea02fc0ab0931012e06a85168043020c0074017801e012c02f82150042162c25790db002a459c10a9687002e18cc3c9950905aa213c120405fa096005403d91670b160f2486d869115de0e34853842f28763cd413a95db0ec21da491c951b22ba3c8c2f2841108720ffcb85916522b622443588516804345a4825801504f600840a4404b8016003e0078eb1036e0e82007c00f002a3afa007c3bf1c8e39c400780091d31003e758858f047a5acc26587610eca1d8c91c87af10223b0475c925b1156021475e808f00be3acc1f18eb70822003c75a40318b561c4c33b85ff2f6a16f43ac865f09fa0312017c02f00d21c6a00ec01504e9001e03e8007095e030403b800727a60d6400e804b09f6547401885190d7a183c05c80a3151a0aa495c40a3800e012c9e9835926a64e441ed80a3172102e6a3693d306b2044c05c4031802a51b404393d306b2071c004803101ca0c6c04240c1a8da5c2403b800727a60d6400a804b07ce150400480c12b320dd403e8689095e5e445468a39128a29849af8705037601cc486879b26ba293410e878f052901de38486870ce219dc03e8015086a1b0419b800728da151404383e1092612bc24081870952106c2114007800e01dca368709086a33d42a285ff0f4e02e2049c13d0185001e049807700e251b41f793d306b2007400383272f92288a049c0090b8601dc1eb93d306ea024c038946d01a60f0c1c6811d00aa036c14584551dcd036e73084e91361034e004943b02e24cda049c07701250156004946d2d5e32f422a8054812751b4567807d05522bc203bd3d306b2118403b96cd01d101de00a846100e251b41f793d306b25e4403b80db2d22047412187030416024c0d9807d0aba034c0a240dba7a60d64230979100ee01c410593d306b21184bc8807728da1c2406d85c315a1036e23093970366174c06d40e9a8da1c2400480e9003a170c5688703281e1a1c33b8aba81d34f4c1ac8009002a1184038946d07de1c2408e80931446527c3a187450e064a743fd89670aba14643608c4509822f4a049c01527a60d640e385190aba1fec3fc8745253a053c0ac4077800e012c038801d28da5c2400a807d01d9001e0258071003a51b438480770126001c594894506de4f8c0c78747016a1dc45b294132875001e0258709003a0474a369709002a4f4c0e39305010a001c16883e10a820dd45e88bc3284a2ea2049c01d023a4f4c1ac800906ea2ea404980a30b860f5a051c01500125aac1f384fa81272e3c3d380f88097012c5364077895a118c9aa8bd680970074a369709002a4f4c230809300ee012c1ba846127a60d640418a3114ce2974039843702ce29ac28f855d0fee1fe43c7929d250a06642a082dd1de5024e00480150b8629bc0498c4514d5024e9cb87f70f1e4f4c1ba835914ba4e149c5404b88c20074a369709002a4f4c1ac85c3009603a45378167272e1c0c00f87f70ff21ff439180b301621e3c94e873b188a038c53580a30a3e1a3c283938b02360ecc0498211281901de00e946d2e120054294855d0ff24a7495f807681db4f4c1ac9691023a090c381814509f210dc5e68bd3027a4d1c4b340e9803a00549e9835901d25a4408e82430e062eac787814481d34f4c1ba8a5c809711840388a6f002a071c00a804b00ef02fc52e404b8a324e5c3fc929d003a51b4b8493d306b2059c074401da8da5c2400a93d306b21c243528375009600741348ac108c201dc03e8ad1272e1ff439d80ed152e071c28c80ff00e2287a07fcad104d25c240cf845d15562b1c116862b023d03b63fe881f0e761fec3de80730c76038c1f885470b1e00ec1ca81ae80ef00242e1800928da0074025801527a610f40e38077071a06a431580ed0d7901de1348461260a12ea00ec04b27a60d6400e884928da4f4c1ac807700110076a3693d306b2092c193801c80ef118437295ff064e170c513404ba8da5c249e98359159e091451280710096002415485c315e1012e51283270096) (q (ReplayFast.packedGroup 6 0x24012803b012a4f0cac98a6514861b241e58037273500ee004806f075e0e9406e4005803e09a402280ed2e12028466c855f0fee1f9c0f8820d26e20fcc06480290ffa207c3fc929d0012009401d842f000a18ec17b86c907964e6c036981300d500ee03180a103e2007c134804501da5c2466c855f0fee1f9c106937107e600a400a803b004901ae235958e80775a8c163401f8052061405080450012009401d810109fe31849cb80730ff61ff400f87bd0e76207c05883f1015e247431d403b80520614050804501da0024012855b0ff61ff43de87e50e76207c06580c117aa07c44a18947016607fc039886500d602bc9b0801f27360fc436b8613016200ec3ea93d10e361cac09f84de81970114279804501da00a42ad87fd103e1cec0c28009004a02a405780c9000a0bdc01b802902aa0324022939b079604940418e4a815f01cc07140a9808a03b42ad87fd0e761fec3de8009004a02a4064809100e61a2c94a80e7019602bc0e180b50a0e034c1f9862b27d902a602280ed0ab61ff440f87f70fce002401280050c764d8430a80d907020dec10680a905ee0b8c059872b24722014a8d850308e611ec23c822905b650ec27c84ee81b34d8430886150ab61ff440f85470ff61ef4039801f07e2070c058850727a2493c6b140b38bda18ea050c037014102960768091041a2da439293968143028402280ed0012045c39181ff01b200a42b187fd0e76039c05780a5018a2b1c9cd862b016502960048029014205dc096805f05a614f4052937f0776082a050c045022e07fc06c80ed00120284014805f0ac64ebc3fe86e90e76039c05780fd0671028606280a11555045e02280ed004a032408b82f71186006208bc045001200a40648501276e4d841e5811681b301140768009004a061413c80d901920834237817f0ffa207c01493b7000a13c41e582f7022f1854052936905c50366014804501da002439182790ac61ff439d80e7016a03645de8b6907fe1b2407ec3cb276d0366022852b001203b413c85630ffa1cec07380b5015e009439180d9276e02ce1e580b281b3183c9fc80cb0c56034a059c0090672017a03ec0151bf214d40984045842e29b40128945010601bc00740298052011201bc02500e601f2012cb29004a03f40c2800301b22cb437e8a3100122334467834504860ec43c38037016602c408b871a808702c438d402f838605ac0b68043005e007a012c003068a009458b80d9165a2a5cabc8b2881e307dc07840d9800e0d12012c0d9028a0094596414580061bf459483450006118c06c8a310012090c1d880b515f60474ae38a9681b3036459340fd868a118c00140d99652000c1a293971aa21fe457d929d04c2005406c8a9706e609da06cca3105e6259c0a28b2c8137122c2f1809b17e1035e1c5806280ab018c06d84ba8027004c06b40198556051c12580d904620064101805505c201841b28335294e0ba46bc4055828e092c06c823106ca0524030935126a6014c02a80e481b303f4155801904060e246c782e10d16036437e8147049605a423e8e0a8293006410181470496147c15540fd81fa04de1b68d9e81fb0aac18a8147049613d417080612c81006603082ab028e092c01282e1003203f4b20831503020db4a0486a106a605241c480150a6a5b9409b834681fb051c125823101ca03f20a4c49d004a0b840a3824b0876021c1b5964103ce0db418a401980320b84012c015188900661558061028e092c00c80fd029208c200cc14704960524118802500320cd20a4c14704964efcb208314828f051c38892dd028f051c03082ab046251b414f82e0828f0aac6b4823100c251b41708367004a0394aff801980a60064b578cbd093e018c25d406b80d601ea0a2c35927a503860708350824f049c78d4143949a0c745a74141877e027a09dc0411a4d04de15c827482674cdc02f413188560ffc031412f83f206f203cc1210e350006000807881bb000406e40e180020382027c001009d015600080548037000400d412d800208b2095c00102bd03d600080f48047000401140038002000a077c00101dd0116000804481f7000407d4125800206a2052c0010149047e0008b968237000421e411380021412086c00109c504260008776820f0004251410180021be207fc001076903e60008b90804b000401240ed8002229a074c0011d21039600083da81bf00041eb40db80020f0a06cc0010709034e0008b6681a3000452740cb80022eea064c001059903160008ad0818300045e940b9800208ca055c00116b1028e0008b80812f000455b4095800229ba048c00117b502360008b84811700240f64069860a1e62031c0010719018600084ae80bf00040a64059834617e431b8f628097005413a827b0096016404a80cb087e38d42fa4059805a0824334404b88ea0054025901f010d012e0008d8f071a1154016840f0872104420183ff0096236c1cc808b0a2d012e0078dd100962fa2028c01529a63c7c216404180020104173805103da041402c823d04be3a7202cd4d321b641b425297150122438a028d4d300820b9c7b3404180623cac75294d321fa01041f482d280833a94020824f21d50106a6990fd2d6641743b38fc301220f142088175221100c6819911d05ce43a2009c4a104b64262000c0131b3e170c004870f2bae) (ReplayFast.packedGroup 6 0x13e027804b0726011cb8182f5005e231c5b58ab5055207f49af87a30ea601349b28b7b05e62932027cab5005e0bd415481fd0726011cb81935f0f361e3c02687050d1a0ddc0b38b4f0cee08840e48e1f149901361c98b83008f001c17a403b805e2ab4c178b6e805f0e4c05c802f000e0232017c0a301a21c0401480b8801b0104025800d16d20d6c020800d16d204349ac87a30ffe24bc046400d80960034017804d017100be020804b005e013cabc8aaa805f012c180845f2c810036020800d05ee006405c831f28fd003602080ed001a010406980d100535b2ca49400d80960034129852700520d749c84029801a094c29392af0ff2209c025868d00825d7c469400d88ca07fc020804b007600a49cb87fb0fee1e243c787e7009e150cbaf802f001a011c5b1851d27164a149c48259055e0fcc2338c32808f51ecb2b8428801b010402580471696044c00696fd16c100be2a180410096013c47688e9272e1fdc3c781ff030a1a3401d8029148600bc1de9499067a2d2c15782590cee08ac1108c33016e076c0e9846716ba100c1dc404f88ca0d7415497908083012c0208d8f14a2034400c8d69149a55e450d40418082013c6c78b82809f0104028804f06b2367a028cd8f0119013e0208d8f0e060be4232949300e235a41d587f91572074c94e8967023a5a445bf8c1504a60e6c09e8b78808335a4025804f0dfa1a340fa8041156a0c042328d9f06b20dfc12993970ff61fdc3fe87450f1e1cec02884f9156201c4111813d182a0b3c1748121056e526411a85cf0386404463d4051811e0c7436e8aa68083012c02786fd007600a402083ab03a2074c1d4811d04a600c40a18c33055e489c98385190a4a2dec948805b08510106b2084650081013e05c80a31ad2013604b84612c81012e026804b16b501366c7804c8087054c08c812301ce038c03d8042809b001c1c1404b81560e0c5ab804b16a60d9c372404b809635a4554404b96ae012c1c180ab08ca14ac4c487f9253a2904a32811d038607040ce80c280970d641b592d51551011e5a58b5316c60afc471404188be02e201dc23d007500fe4bc802d05dd00ee01d8037005100ee01f803b01060de40048d810516013201fcd9f007700fc01d82f4807f010401d8029001200fca368b83000a293419581d6808300fc01480050076118c55a8a4d023a09fa01fc0a300770014014803b0172118418b80d0807700a400283251b7500a60148b008063023c0168084805300a41af80030e0611940048d8f160a35a4548964115f20db451580830f0e01c4121818d032100a61af800308ca00240028007053e2c12008c061063a03ba000c0110002002c12b80768023166c0148031166648c400880150002064c08485ab003a378404d885f0be900c600082ef032600a4a0b803124aa521409c81e303a622da018c001032600a433080cf0b3600040149417066e1c440058109044a3604072884b0942023a014c001006200a420e859b0212106c20781c7032637846c08cf508a2006c031804f089e07541d5810d0256037cb20811a805310742cd81090836071c22885ab0002002c0c982ef04ea37841ac809b0bea33f42ef885f2d4a00440be923100b2360401483a10076035428482df1e1100ee00c85171f56037cb6684fe80630efc04f859b021200c4000819305de00ec0798274807716ac1a08369013603a42fa403199ea00040c9800b0b36042401886dd066601fc07a80c701b6573c0328de8806333d42d5814100ba036a000c59b000200c40844001a9a600fc67a80470016000401d810504ae022a01fc11f0016095a018cdd90b3660d402394d30b5633d401880eb07823d3a018d4d319ea00c402394d300160414000803b81f6133a018c59b29a610d4c1a800b097a10a400085ab080200fc36481dd03aa078c619877e805b010401d82570b560054028801d29a600c4016813504f6594c08185c10856126c2f2809d26762114206810f060a012c27d8045025219fa01dc057007501169e691d10be901060048031a9a601140f08051002a017c2088031085e010494684d5205640d46608f04808b005401d94d3003e04ea01dc49f08aa23cc13d403780e601d400c4029894202f2012c0e11b01007e00a80d708590016014800527a651b4b848359008a005400f80c904d240f41ba87f9065a4a7445682db086e07c44b38018803f001c002c045004a028400f8029000a00dc5668bd514d601bc42b4037806e024402280ed003e5c240508cd90abe03143fc929d05e6025201bc037093a0014014804501da007cb8480a119b2157c3fe881f0e761fdc3f387fb0f7a0024012803b10ca02bc31d807307e24b2405487a92ad24dc201dc005008a007cb84802500d6009402280a5003e2b4c0769709014233642af87fd00520024002881f10ca0f2c0768bbd0d920fcc2a3896a806f0014014804501da007cb8480a119b2157c3fe873b004a00dc5698bc7007629c201bc01f01420114076970919b2157c3fe80290012207c3fc8827006e03045668bc100db151c23f406b80e64e6a01bc00500520114076801f014233640048025006e5c242af80c50ffa1cec06c80ae806f0114076801f2e12028466c855f0ff24a7401b82f314cd00de02280ed003e5c240508cd90abe1fdc3f3937107e6001401487fd0e76))) (q (ReplayFast.packedGroup 5 0x108c6078c6b002e0f9420881110eda24e48e680891b39006600d800500425e74602801880430014769401b800a0e842508d81010a0934178801b0315005e00b842c8037001426597551856350433081de802f1274213938700720fa47754005802a001413d400b85e20b62002c00b0009004e45e84c8800b12ac00a82c90006314416484a1010a05843b287af007a09541648067094200148148016800b019c0c984a100260f6400b8d411001000e004802f000600145a387030035001600186fd003600a40208071004200ec55080050e22020c0178dab131604740c8836d008604b409997b51ca60a1c41d4043805200ec550811d00e200844c58107001a158405a8093167d006e02081070076020c002802907620fdc12180b5022a003409682d301ee026459982e50036349a020c005020e00ec01782a5058a0d34b208137064500ee6b48005801200bc01d87bf000a00a408381b08077041c001800500521c1401d847100e204ba01dc029064e0012017c0291b1e00141938003079a0024017831f2f2500be00382c4805300a40018019147211946c78a3d005e28649e39641145e4efc95e800c805f35a4014c00514720064001800703f61b92006c03b005200bc17b80d308ca1c0c0ff803f06b2290c0208b69001a0dcc55580bb0a5621c40e181c1038a4eac04083b0808300a4017800705ed00ee0148b65005f04dc0204029805e010c100845f009600a4c1688030f4a0d9ca3f9391003100a6021804b0a4e094c28e8519007651b400683730052011c181402980960d9c021851d007651b4006802f0e0a00a44638a4b09122912025c03b00860e4ca3682f9021a294419389228077010c00a804b017e013401d851d0a3e2ae201dc043002a012c05f804d009e00bc0288ab91566149c1299365090600ec9ed8ab080a3010c00a804b017e0134027802f305e14a45bf825326ca120c01d93db16f1013e17c852b060101360218015009602fc017845f040260b440187a5009a0be4a3f8018809b010c0178015009602fcb819390809700bc021845f002a1c141c9804b001a4f4c384800706b20c040b3812704a622fc18181e527aa147c3fb93510f1e0b3c9424047a94606d425f807c808700bc17a8463008e061401782f50552013447f88fb149a013c025837300a2094c021947e80a35914016836721d9013e0388185005e0aa40fe868d06ba16143cf87a30f361d1439e878f0b8e038c03d81c3039202c419d8327056601e40ab40438f461cf43cf8745055207f4078804303ad011e01782f5055207f41c980472e064d7c3d0881f0f3a209c0268705156a118c027806d04a5) (q (ReplayFast.packedGroup 4 0x7401d80111b3e0db41d581d50e2235a42e08027006e1a44012804b05ae240c29c86f3010e064a00ec0071b3e0db46b48001003a1a4401282d72ac6083c65b922705162ccc0238022803b001c6cf836d1d86095c27484ab0069001e01f801d001a014c00380f900a6118c00a8001004e1a44015802500960b5c014802100a2007c0d581ad00920e5a013c03d04ae018c25584ba801b013c00684ab00a9007602d8257004a0074ab14025800200e40168044803b016c12b82d7041e052c00e88bd06825214013802d166621ac22d802480b717042dd806709d20f2412a805900a603e406687a680b30054188805904e901160568042804f09f4022402584fa0092006d6af00190016002802680b309f4153405784ba0032028cbf70019013e65e800c809b09f4053404b869e0032023c0050c8d010e002960c808309f407f403da876003201dd427001900e60029614806f24040064033800a4132017c005209500ae113800c80530a14006402184c6003200dc00520a100660028e6c802f00148114013800a4032005c00520b5000e01b8002800b00141b8800b00610016000803f000a0a2c002802d0216500400a81ad002609d2002c01500360064002823d00ed001662880050066086c001876504ae1cc43d78d81000a0124a87802b02f6) (ReplayFast.packedGroup 2 0x10012000c04180188003001c000811500610006003808f000e0214000802f002e00fc3428193001600140088257001e010c1f48b330036008cb088041001a01a2008c001005e17042dd823d09d20f2412a801324b61ea43b4801100ae43340194011802a01640264007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35423 : (runProg 6 (evenMask 217) (s35423,get4 s35423 0) p35423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h70 h76 h82 h86 h88 h90 h92 h100 h102 h112 h116 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7163 u44 44),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4884,(R (R Z7848 u44 44) u122 122),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),(R Z5849 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),Z6631,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z190 u100 100),Z4048,(R (R Z7271 u82 82) u122 122),(R Z190 u100 100)⟩,⟨Z1153,(R Z5041 u76 76),Z1153,Z1153⟩,⟨Z2108,(R (R Z6083 u44 44) u70 70),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4356 u112 112),(R (R Z7534 u44 44) u88 88),(R u65 Z434 65)⟩,⟨Z1356,(R Z5218 u112 112),Z1356,Z1356⟩,⟨Z2313,(R Z6207 u82 82),Z2313,Z2313⟩,⟨(R u63 Z3268 63),(R (R Z6896 u44 44) u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4696 u112 112),(R (R Z7672 u92 92) u122 122),(R u79 Z660 79)⟩,⟨(R Z1549 u90 90),(R Z5503 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R Z6460 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,(R (R Z7052 u82 82) u122 122),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R (R Z7202 u82 82) u88 88),(R u65 Z28 65)⟩,⟨Z940,(R Z4914 u76 76),Z940,Z940⟩,⟨(R u102 Z1967 102),(R Z5956 u70 70),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2841 127),(R Z6671 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z249,(R Z4110 u76 76),(R (R Z7315 u44 44) u88 88),Z249⟩,⟨Z1192,(R Z5069 u112 112),Z1192,Z1192⟩,⟨Z2142,(R Z6122 u92 92),Z2142,Z2142⟩,⟨(R u127 Z3166 127),(R (R Z6801 u44 44) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4468,(R Z7568 u92 92),(R u26 Z473 26)⟩,⟨Z1400,Z5260,Z1400,Z1400⟩,⟨Z2354,Z6242,Z2354,Z2354⟩,⟨Z3325,(R (R Z6934 u70 70) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z703,(R Z4746 u76 76),Z7701,Z703⟩,⟨Z1630,(R Z5647 u112 112),Z1630,Z1630⟩,⟨(R u49 Z2609 49),(R (R Z6492 u92 92) u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3617,(R (R Z7090 u44 44) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R Z7221 u82 82),(R u1 Z45 1)⟩,⟨Z972,(R Z4954 u76 76),Z972,Z972⟩,⟨Z2015,Z6004,Z2015,Z2015⟩,⟨(R Z2885 u52 52),(R Z6712 u122 122),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u79 Z335 79),Z4178,(R Z7424 u92 92),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),Z5127,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2173,(R Z6151 u44 44),Z2173,Z2173⟩,⟨(R Z3224 u122 122),(R (R Z6828 u92 92) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4532,(R Z7613 u44 44),(R u15 Z531 15)⟩,⟨Z1478,(R Z5303 u112 112),Z1478,Z1478⟩,⟨(R u102 Z2391 102),Z6336,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3432,(R (R Z6980 u70 70) u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z731 15),Z4776,(R Z7759 u44 44),(R u15 Z731 15)⟩,⟨(R u36 Z1726 36),Z5733,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u124 (R u116 Z2688 116) 124),Z6548,(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,⟨Z3661,(R Z7111 u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R Z7244 u82 82),(R u65 Z128 65)⟩,⟨(R u86 Z1051 86),(R (R Z4998 u76 76) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u36 Z2048 36),(R (R Z6036 u70 70) u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2958 113),Z6741,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z375,Z4252,(R (R Z7505 u88 88) u92 92),Z375⟩,⟨(R u26 Z1300 26),(R Z5174 u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2217,(R Z6184 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3250 127),Z6863,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4638,(R Z7646 u92 92),(R Z591 u44 44)⟩,⟨(R u26 Z1507 26),Z5458,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2478,(R (R Z6399 u88 88) u122 122),Z2478,Z2478⟩,⟨Z3488,(R (R Z7029 u44 44) u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),(R Z4834 u112 112),(R Z7802 u122 122),(R u79 Z750 79)⟩,⟨Z1817,Z5820,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6598 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3710,Z7133,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R Z7172 u122 122),(R u1 Z12 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4890 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1911,(R Z5857 u112 112),Z1911,Z1911⟩,⟨(R u86 Z2797 86),Z6639,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z194,(R Z4064 u76 76),(R (R Z7277 u82 82) u122 122),Z194⟩,⟨Z1171,(R (R Z5047 u76 76) u112 112),Z1171,Z1171⟩,⟨Z2115,(R (R Z6098 u70 70) u122 122),Z2115,Z2115⟩,⟨Z3124,Z6770,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),Z4368,(R (R Z7545 u88 88) u122 122),(R u65 Z446 65)⟩,⟨Z1366,Z5236,Z1366,Z1366⟩,⟨Z2326,(R (R Z6214 u44 44) u82 82),Z2326,Z2326⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z6905 u70 70) u82 82) u92 92),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z680,(R Z4712 u112 112),(R (R Z7677 u92 92) u122 122),Z680⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5591,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6467 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3575,(R Z7067 u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,(R (R Z7206 u82 82) u88 88),(R u65 Z32 65)⟩,⟨Z950,(R Z4920 u76 76),Z950,Z950⟩,⟨(R u102 (R Z1974 u70 70) 102),(R Z5964 u82 82),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R u127 Z2850 127),(R Z6683 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4130,(R Z7334 u92 92),(R (R Z271 u22 22) u38 38)⟩,⟨Z1202,Z5090,Z1202,Z1202⟩,⟨Z2146,Z6132,Z2146,Z2146⟩,⟨Z3194,Z6811,Z3194,Z3194⟩⟩,⟨⟨Z492,Z4484,(R Z7574 u92 92),Z492⟩,⟨(R u26 Z1408 26),(R Z5264 u112 112),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2361,Z6280,Z2361,Z2361⟩,⟨Z3357,(R (R Z6955 u70 70) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z710,Z4751,(R Z7717 u122 122),Z710⟩,⟨(R Z1656 u88 88),(R Z5659 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6506,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3632,(R Z7095 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3922,(R (R Z7227 u82 82) u92 92),(R (R Z87 u70 70) u82 82)⟩,⟨Z978,(R Z4960 u76 76),Z978,Z978⟩,⟨Z2025,Z6014,Z2025,Z2025⟩,⟨(R u116 Z2897 116),(R (R Z6726 u44 44) u70 70),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u79 Z344 79),Z4204,(R (R Z7433 u92 92) u122 122),(R u79 Z344 79)⟩,⟨Z1287,Z5141,Z1287,Z1287⟩,⟨(R Z2183 u122 122),Z6162,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3229 u122 122),(R Z6834 u44 44),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4536,(R Z7629 u122 122),(R u79 Z556 79)⟩,⟨Z1490,Z5311,Z1490,Z1490⟩,⟨(R Z2397 u112 112),(R (R Z6354 u88 88) u92 92),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3437,(R Z6994 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z735 15),Z4783,(R Z7768 u122 122),(R u15 Z735 15)⟩,⟨(R Z1762 u100 100),Z5738,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2701 49),Z6562,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3668,(R Z7116 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z146,Z4008,(R Z7250 u82 82),Z146⟩,⟨(R u86 Z1058 86),(R Z5006 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u102 Z2059 102),(R (R Z6054 u70 70) u92 92),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2986 u60 60),(R Z6747 u122 122),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z379,Z4325,(R (R Z7510 u88 88) u92 92),Z379⟩,⟨(R u26 Z1304 26),Z5182,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2224,(R Z6190 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3254 127),Z6870,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4652,(R (R Z7651 u92 92) u122 122),(R u15 Z622 15)⟩,⟨Z1516,Z5463,Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6410,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,(R (R Z7039 u82 82) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z755 79),(R Z4845 u112 112),(R (R Z7811 u44 44) u122 122),(R u79 Z755 79)⟩,⟨(R u36 Z1831 36),(R Z5828 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2753,Z6604,Z2753,Z2753⟩,⟨Z3735,(R Z7144 u122 122),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R Z7182 u82 82),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4897,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1952 102),Z5867,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2808 63),(R Z6651 u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4078 u76 76),(R (R Z7283 u44 44) u82 82),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),Z5058,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2128,(R Z6104 u82 82),Z2128,Z2128⟩,⟨(R u127 Z3151 127),Z6777,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4438,(R Z7553 u88 88),(R u65 Z452 65)⟩,⟨(R Z1389 u92 92),(R Z5243 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2343,(R Z6219 u82 82),Z2343,Z2343⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z6910 u70 70) u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z690,Z4728,(R (R Z7684 u92 92) u122 122),Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5605,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6472 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3591,(R Z7082 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R (R Z7211 u82 82) u88 88),(R u1 Z37 1)⟩,⟨Z961,(R Z4926 u76 76),Z961,Z961⟩,⟨Z1978,(R Z5984 u92 92),Z1978,Z1978⟩,⟨Z2874,(R (R Z6688 u44 44) u122 122),Z2874,Z2874⟩⟩,⟨⟨(R u15 Z302 15),Z4148,(R Z7341 u92 92),(R u15 Z302 15)⟩,⟨(R u26 Z1236 26),Z5096,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2156,Z6139,Z2156,Z2156⟩,⟨Z3198,(R Z6819 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4500 u112 112),Z7590,(R (R Z508 u76 76) u90 90)⟩,⟨Z1452,Z5289,Z1452,Z1452⟩,⟨(R Z2370 u38 38),(R Z6294 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3378,(R (R Z6970 u70 70) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R Z719 u70 70),Z4763,(R Z7740 u122 122),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5690,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6532 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,Z7100,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3978,(R (R Z7231 u82 82) u92 92),(R u1 Z102 1)⟩,⟨Z987,(R Z4965 u76 76),Z987,Z987⟩,⟨Z2030,Z6024,Z2030,Z2030⟩,⟨(R u49 Z2920 49),Z6733,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z356,Z4212,(R (R Z7482 u44 44) u122 122),Z356⟩,⟨(R u26 Z1292 26),Z5145,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2187 u122 122),(R Z6166 u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3235 63),Z6842,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z573,Z4544,(R Z7636 u92 92),Z573⟩,⟨Z1495,Z5440,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3455,(R Z7002 u70 70),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z742 79),Z4805,(R Z7777 u44 44),(R u79 Z742 79)⟩,⟨Z1791,(R Z5743 u112 112),Z1791,Z1791⟩,⟨(R u49 Z2718 49),(R Z6568 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3683,Z7120,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4028,(R Z7255 u82 82),(R u36 Z159 36)⟩,⟨(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R Z5011 u76 76),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6062 u70 70),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6752 u82 82) u92 92),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z401 u70 70),Z4338,(R (R Z7521 u88 88) u122 122),(R Z401 u70 70)⟩,⟨(R u26 Z1308 26),(R Z5187 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2237,(R Z6196 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3258 127),(R (R Z6877 u44 44) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4659 u112 112),(R Z7656 u92 92),(R u79 Z645 79)⟩,⟨Z1530,(R Z5490 u112 112),Z1530,Z1530⟩,⟨(R u113 Z2526 113),Z6435,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3512,(R Z7043 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z760 15),Z4853,(R Z7823 u44 44),(R u15 Z760 15)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5838,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6614,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3746,Z7152,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R (R Z7190 u82 82) u92 92),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4904 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1958 102),(R Z5935 u44 44),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2826 63),Z6659,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4098 u76 76),(R (R Z7292 u82 82) u122 122),(R u65 Z237 65)⟩,⟨Z1188,Z5065,Z1188,Z1188⟩,⟨Z2134,Z6112,Z2134,Z2134⟩,⟨(R u127 Z3162 127),(R (R Z6794 u88 88) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z463,(R Z4454 u112 112),(R (R (R Z7560 u44 44) u88 88) u122 122),Z463⟩,⟨(R u26 Z1395 26),Z5251,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2348,(R Z6228 u82 82),Z2348,Z2348⟩,⟨Z3320,(R (R Z6915 u70 70) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z694,(R Z4738 u76 76),(R Z7692 u44 44),Z694⟩,⟨Z1624,(R Z5634 u112 112),Z1624,Z1624⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6486 u92 92),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3613,(R Z7086 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7216 u82 82),(R u1 Z41 1)⟩,⟨Z967,(R (R Z4933 u76 76) u112 112),Z967,Z967⟩,⟨Z2004,Z5996,Z2004,Z2004⟩,⟨(R Z2881 u52 52),(R Z6699 u122 122),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R (R Z7391 u44 44) u122 122),(R u15 Z320 15)⟩,⟨Z1273,Z5101,Z1273,Z1273⟩,⟨Z2166,Z6144,Z2166,Z2166⟩,⟨Z3203,(R Z6823 u92 92),Z3203,Z3203⟩⟩,⟨⟨Z512,Z4522,(R Z7600 u44 44),Z512⟩,⟨Z1469,(R Z5294 u112 112),Z1469,Z1469⟩,⟨Z2381,Z6311,Z2381,Z2381⟩,⟨Z3394,(R (R Z6975 u70 70) u92 92),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z726 15),Z4769,(R Z7753 u122 122),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5728 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2680 116),Z6539,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3651,(R Z7107 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R (R Z7236 u82 82) u92 92),(R u65 Z117 65)⟩,⟨Z1023,(R Z4988 u76 76),Z1023,Z1023⟩,⟨Z2038,(R Z6031 u70 70),Z2038,Z2038⟩,⟨(R u113 Z2952 113),Z6737,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z367,Z4236,(R (R Z7501 u88 88) u92 92),Z367⟩,⟨(R u26 Z1296 26),Z5169,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2205,(R Z6176 u82 82),Z2205,Z2205⟩,⟨(R u63 Z3244 63),Z6850,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4630,(R (R Z7642 u92 92) u122 122),(R Z587 u44 44)⟩,⟨Z1500,Z5451,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6387 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3462,(R (R Z7021 u70 70) u122 122),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z746 79),(R Z4809 u112 112),(R Z7787 u44 44),(R u79 Z746 79)⟩,⟨(R Z1812 u100 100),(R Z5749 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2732 113),(R Z6583 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3694,(R Z7127 u122 122),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z173,(R Z4036 u112 112),(R Z7261 u82 82),Z173⟩,⟨(R u86 (R (R Z1127 u70 70) u82 82) 86),(R Z5035 u76 76),(R u86 (R (R Z1127 u70 70) u82 82) 86),(R u86 (R (R Z1127 u70 70) u82 82) 86)⟩,⟨Z2089,(R Z6075 u70 70),Z2089,Z2089⟩,⟨(R u127 Z3056 127),(R Z6757 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4350,(R (R Z7526 u44 44) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1341,Z5210,Z1341,Z1341⟩,⟨(R u124 Z2271 124),(R Z6202 u82 82),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3263 127),(R (R Z6889 u70 70) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4678 u112 112),(R (R Z7662 u44 44) u92 92),(R u79 Z656 79)⟩,⟨(R u86 Z1540 86),Z5498,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2530 113),(R Z6452 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3525,(R Z7047 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z764 15),Z4858,(R Z7833 u44 44),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),(R Z5843 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2783 86),Z6624,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3759,(R Z7157 u122 122),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7165 u44 44),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z4885 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1901 102),Z5851,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u86 Z2794 86),Z6632,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4052 u76 76),(R (R Z7273 u44 44) u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z1154,(R (R Z5043 u76 76) u112 112),Z1154,Z1154⟩,⟨Z2110,(R Z6087 u70 70),Z2110,Z2110⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z6765 u88 88),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4358,(R Z7535 u88 88),(R u65 Z437 65)⟩,⟨Z1357,Z5219,Z1357,Z1357⟩,⟨Z2316,(R Z6208 u82 82),Z2316,Z2316⟩,⟨(R u63 Z3272 63),(R (R Z6900 u70 70) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,Z4698,(R (R Z7673 u44 44) u92 92),Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5505 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z6462 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R Z7054 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R (R (R Z7203 u82 82) u88 88) u92 92),(R u65 Z29 65)⟩,⟨Z941,(R Z4916 u76 76),Z941,Z941⟩,⟨(R u102 Z1971 102),Z5959,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2846 127),(R Z6672 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z258,(R Z4112 u76 76),(R Z7320 u92 92),Z258⟩,⟨Z1199,Z5070,Z1199,Z1199⟩,⟨Z2143,(R Z6124 u92 92),Z2143,Z2143⟩,⟨Z3175,(R Z6802 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z474,Z4470,(R Z7569 u92 92),Z474⟩,⟨Z1402,Z5261,Z1402,Z1402⟩,⟨Z2355,(R Z6248 u92 92),Z2355,Z2355⟩,⟨Z3326,(R (R Z6941 u44 44) u70 70),Z3326,Z3326⟩⟩,⟨⟨Z704,(R (R Z4747 u76 76) u112 112),(R Z7704 u122 122),Z704⟩,⟨Z1631,(R Z5649 u112 112),Z1631,Z1631⟩,⟨(R u49 Z2610 49),Z6494,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3618,(R Z7091 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R (R Z7222 u44 44) u82 82),(R u65 Z63 65)⟩,⟨Z973,(R Z4955 u76 76),Z973,Z973⟩,⟨Z2016,Z6007,Z2016,Z2016⟩,⟨(R u116 Z2886 116),(R Z6713 u70 70),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4180,(R Z7426 u92 92),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5135,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2175,(R Z6152 u44 44),Z2175,Z2175⟩,⟨(R Z3225 u122 122),Z6829,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4533,(R Z7617 u122 122),(R u79 Z550 79)⟩,⟨Z1480,Z5304,Z1480,Z1480⟩,⟨(R u102 Z2392 102),(R Z6346 u122 122),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3433,(R (R (R Z6981 u70 70) u92 92) u122 122),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z732 15),Z4777,(R Z7761 u44 44),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),(R Z5734 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u124 (R u116 Z2691 116) 124),(R Z6551 u44 44),(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩,⟨Z3663,(R Z7112 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4005,(R (R Z7247 u82 82) u122 122),(R u65 Z129 65)⟩,⟨(R u86 Z1052 86),(R Z5001 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u36 Z2049 36),(R (R Z6046 u70 70) u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2961 u122 122),Z6742,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z376,Z4318,(R (R Z7506 u88 88) u92 92),Z376⟩,⟨(R u26 Z1301 26),Z5175,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2218,(R (R Z6185 u82 82) u92 92),Z2218,Z2218⟩,⟨(R u127 Z3251 127),(R Z6864 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z4640,(R (R Z7647 u44 44) u92 92),Z618⟩,⟨Z1510,Z5459,Z1510,Z1510⟩,⟨(R Z2479 u44 44),(R Z6402 u92 92),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3491,(R (R (R Z7030 u44 44) u70 70) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),Z4835,(R Z7803 u44 44),(R u79 Z751 79)⟩,⟨(R u36 Z1819 36),Z5822,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2744 113),(R Z6599 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R Z7136 u122 122),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3773,(R (R Z7174 u82 82) u88 88),(R u1 Z15 1)⟩,⟨Z811,Z4891,Z811,Z811⟩,⟨Z1913,(R Z5859 u112 112),Z1913,Z1913⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6640,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4070 u76 76),(R (R Z7278 u44 44) u82 82),(R u1 Z195 1)⟩,⟨Z1174,(R Z5050 u76 76),Z1174,Z1174⟩,⟨Z2119,(R (R Z6099 u70 70) u122 122),Z2119,Z2119⟩,⟨(R u63 Z3127 63),Z6772,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4424,(R (R Z7547 u44 44) u88 88),(R u65 Z447 65)⟩,⟨Z1381,Z5239,Z1381,Z1381⟩,⟨Z2328,(R (R Z6215 u44 44) u82 82),Z2328,Z2328⟩,⟨(R u127 Z3292 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z686,(R Z4718 u112 112),(R (R Z7678 u44 44) u92 92),Z686⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5601,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R Z6468 u92 92),Z2541,Z2541⟩,⟨Z3579,(R Z7070 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z7207 u82 82) u88 88),(R u65 Z34 65)⟩,⟨Z951,(R Z4922 u76 76),Z951,Z951⟩,⟨(R u102 (R Z1975 u70 70) 102),Z5972,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u127 Z2852 127),(R Z6684 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4132,(R Z7336 u92 92),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1205 u22 22),Z5091,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2153,Z6135,Z2153,Z2153⟩,⟨Z3195,Z6814,Z3195,Z3195⟩⟩,⟨⟨Z503,Z4488,(R Z7576 u92 92),Z503⟩,⟨Z1411,Z5265,Z1411,Z1411⟩,⟨Z2364,(R Z6290 u122 122),Z2364,Z2364⟩,⟨Z3372,(R (R (R Z6958 u70 70) u88 88) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z713,Z4753,(R (R Z7726 u44 44) u122 122),Z713⟩,⟨(R (R Z1657 u88 88) u92 92),Z5660,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6507,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3635,Z7096,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3931,(R (R Z7228 u82 82) u92 92),Z88⟩,⟨Z981,(R Z4961 u76 76),Z981,Z981⟩,⟨Z2027,Z6015,Z2027,Z2027⟩,⟨(R u116 Z2902 116),(R Z6727 u70 70),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4208,Z7446,(R u79 Z346 79)⟩,⟨(R u26 Z1289 26),Z5142,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2184,Z6163,Z2184,Z2184⟩,⟨(R u63 Z3232 63),Z6835,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4538 u112 112),(R Z7632 u122 122),(R u79 Z557 79)⟩,⟨Z1491,Z5432,Z1491,Z1491⟩,⟨Z2401,(R (R Z6355 u88 88) u92 92),Z2401,Z2401⟩,⟨Z3451,(R Z6995 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z737 15),Z4800,Z7769,(R u15 Z737 15)⟩,⟨Z1765,(R Z5739 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2705 49),Z6563,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3670,(R (R Z7117 u92 92) u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z147,Z4018,(R Z7251 u82 82),Z147⟩,⟨(R u86 Z1059 86),(R Z5007 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u102 Z2060 102),(R (R Z6056 u70 70) u92 92),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3018,(R Z6748 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z386,Z4326,(R (R (R Z7511 u88 88) u92 92) u122 122),Z386⟩,⟨(R u26 Z1305 26),(R Z5183 u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2229,(R Z6192 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3255 127),(R Z6873 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4656,(R Z7652 u92 92),(R u15 Z630 15)⟩,⟨(R u26 Z1519 26),(R Z5484 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2518 49),Z6411,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,(R Z7040 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z757 79),Z4846,(R Z7818 u44 44),(R u79 Z757 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z5831,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2755,Z6607,Z2755,Z2755⟩,⟨Z3739,Z7145,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R (R Z7183 u44 44) u82 82),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4898 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1953 102),(R Z5870 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2811 63),(R Z6652 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4080 u76 76),(R (R Z7285 u44 44) u82 82),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z5060,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2130,Z6106,Z2130,Z2130⟩,⟨(R u127 Z3152 127),(R Z6781 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,Z4440,(R (R Z7556 u88 88) u122 122),Z455⟩,⟨(R Z1390 u92 92),Z5244,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,(R Z6220 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3299 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z691,(R Z4733 u76 76),(R (R Z7687 u92 92) u122 122),Z691⟩,⟨Z1606,Z5607,Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R (R Z6474 u44 44) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3593,(R (R Z7083 u88 88) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R (R Z7213 u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z964,(R Z4929 u76 76),Z964,Z964⟩,⟨Z2001,Z5990,Z2001,Z2001⟩,⟨Z2875,Z6695,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z305 15),Z4158,(R (R Z7342 u92 92) u122 122),(R u15 Z305 15)⟩,⟨(R u26 Z1241 26),Z5097,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2159 u44 44),Z6140,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3199,(R Z6820 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4502,(R Z7592 u44 44),(R (R Z509 u76 76) u90 90)⟩,⟨Z1464,Z5291,Z1464,Z1464⟩,⟨(R Z2372 u38 38),(R Z6302 u92 92),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3380,(R (R Z6971 u70 70) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R Z721 u70 70),(R Z4764 u112 112),(R Z7743 u44 44),(R Z721 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5692,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6534,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,Z7101,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R (R Z7232 u82 82) u92 92),(R u1 Z104 1)⟩,⟨(R Z995 u52 52),(R Z4980 u76 76),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u36 Z2035 36),(R Z6026 u122 122),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2921 49),(R Z6734 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z359,Z4224,(R (R Z7489 u88 88) u92 92),Z359⟩,⟨(R u26 Z1293 26),Z5147,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2188 u122 122),(R Z6167 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 Z3238 63),(R Z6843 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z579,Z4550,(R (R Z7638 u44 44) u92 92),Z579⟩,⟨Z1496,Z5443,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,(R (R Z7004 u44 44) u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),Z4806,Z7778,(R u79 Z743 79)⟩,⟨Z1808,Z5744,Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6571,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,Z7121,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4030,(R (R Z7256 u82 82) u122 122),(R u36 Z160 36)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5029 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2083,(R Z6063 u70 70),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6753 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4340,(R Z7522 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1309 26),(R Z5189 u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2238,(R Z6198 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3259 127),(R Z6880 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4660 u112 112),(R Z7658 u92 92),(R u79 Z646 79)⟩,⟨(R u86 Z1534 86),Z5491,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2527 113),Z6436,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,(R Z7044 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z761 15),Z4854,(R (R Z7826 u44 44) u122 122),(R u15 Z761 15)⟩,⟨Z1871,(R Z5839 u112 112),Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),Z6615,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3749,(R Z7153 u44 44),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7192 u82 82),(R u65 Z25 65)⟩,⟨(R Z887 u22 22),(R Z4906 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1961 102),Z5939,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2834 127),Z6660,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4100 u76 76),(R (R Z7308 u88 88) u92 92),(R u65 Z238 65)⟩,⟨Z1189,Z5066,Z1189,Z1189⟩,⟨Z2135,(R Z6114 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3163 127),(R Z6796 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4456 u112 112),(R (R Z7563 u88 88) u122 122),(R u26 Z465 26)⟩,⟨(R u26 Z1396 26),(R Z5254 u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2349,(R (R Z6230 u82 82) u122 122),Z2349,Z2349⟩,⟨Z3321,(R (R (R Z6916 u70 70) u82 82) u122 122),Z3321,Z3321⟩⟩,⟨⟨Z695,(R Z4739 u76 76),(R Z7696 u122 122),Z695⟩,⟨Z1625,Z5637,Z1625,Z1625⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6488 u92 92),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3614,(R Z7087 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R Z7217 u82 82),(R u1 Z42 1)⟩,⟨Z969,(R Z4934 u76 76),Z969,Z969⟩,⟨Z2006,Z5999,Z2006,Z2006⟩,⟨(R Z2882 u52 52),(R Z6700 u122 122),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u79 Z328 79),Z4172,(R Z7404 u88 88),(R u79 Z328 79)⟩,⟨Z1274,Z5116,Z1274,Z1274⟩,⟨Z2167,Z6146,Z2167,Z2167⟩,⟨Z3213,(R (R Z6824 u44 44) u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z518 15),Z4524,Z7601,(R u15 Z518 15)⟩,⟨Z1470,Z5295,Z1470,Z1470⟩,⟨(R u102 Z2382 102),Z6323,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3395,(R (R Z6976 u70 70) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),Z4771,(R Z7754 u44 44),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5729,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u116 Z2682 116) 124),Z6542,(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,⟨Z3652,(R Z7108 u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R (R (R Z7237 u82 82) u92 92) u122 122),(R u65 Z118 65)⟩,⟨Z1037,(R Z4990 u76 76),Z1037,Z1037⟩,⟨Z2039,(R Z6032 u70 70),Z2039,Z2039⟩,⟨(R u113 Z2953 113),Z6738,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z369,(R Z4240 u112 112),(R (R Z7502 u88 88) u92 92),Z369⟩,⟨(R u26 Z1297 26),Z5171,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2209,(R (R Z6178 u82 82) u88 88),Z2209,Z2209⟩,⟨(R u63 Z3247 63),(R Z6851 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4632,(R Z7643 u92 92),(R Z588 u44 44)⟩,⟨(R u26 Z1501 26),Z5453,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2475 u44 44),(R Z6388 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3463,(R (R Z7022 u44 44) u70 70),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),Z4810,(R (R Z7790 u44 44) u122 122),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z5751,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2733 113),Z6587,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3697,Z7130,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z179,Z4038,(R (R Z7264 u82 82) u122 122),Z179⟩,⟨(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R Z5037 u76 76),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88)⟩,⟨Z2095,(R Z6076 u70 70),Z2095,Z2095⟩,⟨(R u127 Z3057 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4353 u112 112),(R Z7527 u88 88),(R u1 Z414 1)⟩,⟨Z1343,Z5211,Z1343,Z1343⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6203 u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3264,(R Z6890 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R Z4680 u112 112),(R Z7665 u92 92),(R u79 Z657 79)⟩,⟨(R u86 Z1541 86),(R Z5499 u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2531 113),(R Z6454 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,(R (R Z7048 u44 44) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z765 15),Z4878,(R (R Z7836 u44 44) u122 122),(R u15 Z765 15)⟩,⟨(R Z1894 u38 38),Z5844,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2788 86),(R Z6626 u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3760,(R Z7158 u44 44),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,(R (R Z7166 u44 44) u122 122),(R u1 Z6 1)⟩,⟨(R u79 Z787 79),Z4886,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),(R Z5853 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6635 u44 44),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4056 u76 76),(R Z7274 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z1167,(R Z5044 u76 76),Z1167,Z1167⟩,⟨Z2112,(R Z6088 u70 70),Z2112,Z2112⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z6767 u92 92),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4360,(R (R Z7538 u88 88) u122 122),(R u65 Z440 65)⟩,⟨Z1361,Z5221,Z1361,Z1361⟩,⟨Z2318,(R Z6211 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3273 63),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,Z4708,(R Z7674 u92 92),Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5507,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6463 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3566,(R Z7056 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R (R Z7204 u82 82) u88 88),(R u65 Z30 65)⟩,⟨Z948,(R (R Z4917 u76 76) u112 112),Z948,Z948⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5962 u82 82),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u127 Z2847 127),(R Z6675 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4120 u76 76),(R Z7331 u122 122),(R Z269 u38 38)⟩,⟨Z1200,Z5072,Z1200,Z1200⟩,⟨Z2144,Z6130,Z2144,Z2144⟩,⟨Z3177,(R (R Z6805 u88 88) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u26 Z475 26),Z4472,(R Z7571 u92 92),(R u26 Z475 26)⟩,⟨(R u26 Z1405 26),Z5262,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2358,Z6267,Z2358,Z2358⟩,⟨Z3352,(R (R (R Z6947 u70 70) u88 88) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z707,(R Z4748 u76 76),(R Z7707 u44 44),Z707⟩,⟨(R (R Z1653 u88 88) u92 92),Z5656,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6495,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3619,(R Z7093 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R Z7223 u82 82),(R u65 Z65 65)⟩,⟨Z975,(R Z4958 u76 76),Z975,Z975⟩,⟨Z2022,Z6008,Z2022,Z2022⟩,⟨(R u116 Z2891 116),(R (R Z6714 u70 70) u82 82),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R (R Z7429 u44 44) u92 92),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),Z5137,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2177,Z6155,Z2177,Z2177⟩,⟨Z3227,Z6830,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z551 79),Z4534,(R Z7622 u122 122),(R u79 Z551 79)⟩,⟨Z1481,(R Z5307 u112 112),Z1481,Z1481⟩,⟨Z2393,(R Z6348 u122 122),Z2393,Z2393⟩,⟨Z3434,(R (R Z6987 u44 44) u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z733 15),(R Z4780 u112 112),(R (R Z7762 u44 44) u122 122),(R u15 Z733 15)⟩,⟨(R u102 Z1755 102),Z5735,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6555,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3665,(R (R Z7113 u44 44) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R Z7248 u82 82),(R u65 Z130 65)⟩,⟨(R u86 Z1053 86),(R Z5004 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2050,(R Z6050 u70 70),Z2050,Z2050⟩,⟨Z2971,(R Z6743 u44 44),Z2971,Z2971⟩⟩,⟨⟨Z377,Z4320,(R (R (R Z7507 u44 44) u88 88) u92 92),Z377⟩,⟨(R u26 Z1302 26),Z5177,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2219,(R (R Z6186 u82 82) u92 92),Z2219,Z2219⟩,⟨(R u127 Z3252 127),Z6865,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4646,(R Z7648 u92 92),(R u15 Z619 15)⟩,⟨(R u26 Z1512 26),(R Z5460 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2509 49),(R Z6404 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,(R (R Z7033 u70 70) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),Z4838,(R Z7808 u44 44),(R u79 Z753 79)⟩,⟨(R u36 Z1822 36),(R Z5824 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),(R Z6600 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,(R Z7140 u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R (R Z7176 u82 82) u92 92),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4894 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,(R Z5863 u112 112),Z1923,Z1923⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6647,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4072 u76 76),(R Z7281 u82 82),(R u1 Z199 1)⟩,⟨(R Z1176 u88 88),(R (R Z5051 u76 76) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,(R (R Z6100 u70 70) u122 122),Z2121,Z2121⟩,⟨(R u63 Z3128 63),Z6773,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4426,(R Z7548 u88 88),(R u65 Z449 65)⟩,⟨Z1382,Z5240,Z1382,Z1382⟩,⟨Z2338,(R (R Z6216 u44 44) u82 82),Z2338,Z2338⟩,⟨(R u127 Z3294 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z688,(R Z4720 u112 112),(R (R Z7680 u44 44) u92 92),Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5603,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6470 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3585,Z7071,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3856,(R (R Z7208 u82 82) u88 88),Z35⟩,⟨Z952,(R Z4924 u76 76),Z952,Z952⟩,⟨(R u102 (R Z1976 u70 70) 102),(R Z5974 u88 88),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨Z2855,(R (R Z6686 u44 44) u122 122),Z2855,Z2855⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4140,(R (R Z7338 u44 44) u92 92),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1208 u22 22),Z5094,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2154,Z6136,Z2154,Z2154⟩,⟨Z3196,(R Z6817 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4496,(R (R Z7577 u92 92) u122 122),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1419 u60 60),Z5267,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2367,(R Z6291 u122 122),Z2367,Z2367⟩,⟨Z3373,(R (R Z6959 u70 70) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z716,Z4757,(R Z7729 u122 122),Z716⟩,⟨Z1659,Z5662,Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6518,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,Z7097,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R (R Z7229 u82 82) u92 92),(R u1 Z91 1)⟩,⟨Z982,(R (R Z4962 u76 76) u112 112),Z982,Z982⟩,⟨Z2028,Z6016,Z2028,Z2028⟩,⟨(R Z2909 u88 88),(R Z6731 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z353,Z4209,Z7454,Z353⟩,⟨(R u26 Z1290 26),Z5143,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2185 u122 122),Z6164,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z3233 63),(R Z6838 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4540 u112 112),(R Z7633 u92 92),(R Z562 u76 76)⟩,⟨Z1492,Z5435,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6356 u88 88) u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3452,(R (R Z6996 u44 44) u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z739 15),Z4801,(R Z7771 u44 44),(R u15 Z739 15)⟩,⟨(R u36 Z1770 36),Z5740,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),(R Z6566 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,Z7118,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4020,(R (R Z7252 u44 44) u82 82),(R u36 Z157 36)⟩,⟨Z1075,(R (R Z5008 u76 76) u112 112),Z1075,Z1075⟩,⟨Z2066,(R Z6058 u70 70),Z2066,Z2066⟩,⟨(R u63 Z3037 63),(R (R Z6750 u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z397,Z4327,(R (R Z7517 u44 44) u88 88),Z397⟩,⟨(R u26 Z1306 26),Z5184,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2230,(R Z6194 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3256 127),(R Z6874 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4657 u112 112),(R Z7653 u92 92),(R u15 Z632 15)⟩,⟨(R u86 Z1528 86),Z5485,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2524 49),Z6423,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R (R Z7041 u82 82) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z758,Z4851,Z7819,Z758⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5832 u112 112),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2764,(R Z6611 u44 44),Z2764,Z2764⟩,⟨Z3742,(R Z7147 u44 44),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R Z7186 u82 82),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4900 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1955 102),Z5915,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2814 63),(R Z6655 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4092 u76 76),(R (R (R Z7286 u44 44) u82 82) u122 122),(R u65 Z232 65)⟩,⟨Z1181,Z5061,Z1181,Z1181⟩,⟨Z2131,Z6108,Z2131,Z2131⟩,⟨(R u127 Z3153 127),Z6786,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,Z4444,(R (R Z7557 u44 44) u88 88),Z459⟩,⟨(R Z1392 u92 92),Z5246,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2345,(R Z6226 u82 82),Z2345,Z2345⟩,⟨Z3317,(R (R (R Z6912 u44 44) u70 70) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z692,(R Z4734 u76 76),Z7688,Z692⟩,⟨Z1617,Z5629,Z1617,Z1617⟩,⟨(R u49 Z2550 49),(R (R Z6475 u44 44) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3595,(R Z7084 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u1 Z39 1)⟩,⟨Z965,(R Z4930 u76 76),Z965,Z965⟩,⟨Z2002,Z5991,Z2002,Z2002⟩,⟨Z2879,Z6696,Z2879,Z2879⟩⟩,⟨⟨(R u15 Z308 15),Z4160,(R Z7365 u44 44),(R u15 Z308 15)⟩,⟨(R u26 Z1242 26),(R Z5098 u112 112),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2163,Z6142,Z2163,Z2163⟩,⟨Z3200,(R Z6821 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R Z510 u90 90),Z4504,Z7593,(R Z510 u90 90)⟩,⟨Z1465,Z5292,Z1465,Z1465⟩,⟨(R u102 Z2379 102),(R Z6304 u92 92),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3392,(R (R Z6972 u70 70) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R Z722 u70 70),Z4765,(R Z7749 u44 44),(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5725,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6535,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,(R Z7102 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R (R (R Z7233 u44 44) u82 82) u92 92),(R u65 Z115 65)⟩,⟨(R u116 Z1006 116),(R Z4984 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u36 Z2036 36),(R Z6027 u122 122),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2926 49),Z6735,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z365,Z4228,(R Z7494 u88 88),Z365⟩,⟨(R u26 Z1294 26),Z5167,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2189,(R Z6168 u122 122),Z2189,Z2189⟩,⟨(R u63 Z3239 63),Z6844,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z582,Z4552,(R Z7639 u92 92),Z582⟩,⟨Z1497,Z5447,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6370 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,(R (R Z7017 u44 44) u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),Z4807,(R Z7781 u122 122),(R u79 Z744 79)⟩,⟨Z1809,Z5746,Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z6579,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3686,Z7122,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4032,(R Z7258 u82 82),(R u36 Z161 36)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R Z5032 u76 76) u112 112),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88)⟩,⟨Z2084,(R Z6067 u70 70),Z2084,Z2084⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6754 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4346,(R Z7524 u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1310 26),Z5191,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2240,(R Z6199 u82 82),Z2240,Z2240⟩,⟨(R u127 Z3260 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4662,(R (R Z7659 u92 92) u122 122),(R u79 Z647 79)⟩,⟨(R u86 Z1535 86),Z5493,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2528 113),(R Z6446 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3519,(R Z7045 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z762 15),(R Z4855 u112 112),(R Z7829 u122 122),(R u15 Z762 15)⟩,⟨Z1886,Z5840,Z1886,Z1886⟩,⟨(R (R Z2779 u22 22) u38 38),Z6616,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3756,Z7154,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R Z7194 u82 82),(R u65 Z26 65)⟩,⟨Z917,(R Z4908 u76 76),Z917,Z917⟩,⟨(R u102 Z1962 102),(R Z5954 u70 70),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2837 127),Z6667,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4106 u76 76) u112 112),(R Z7310 u88 88),(R u65 Z239 65)⟩,⟨Z1190,Z5067,Z1190,Z1190⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R u127 Z3164 127),(R Z6797 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4458,(R (R Z7566 u88 88) u122 122),(R u26 Z471 26)⟩,⟨(R u26 Z1397 26),Z5255,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2351,(R (R Z6231 u82 82) u122 122),Z2351,Z2351⟩,⟨Z3323,(R (R Z6920 u70 70) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z696,(R Z4740 u76 76),Z7698,Z696⟩,⟨Z1627,Z5640,Z1627,Z1627⟩,⟨(R u113 Z2573 113),(R (R Z6490 u92 92) u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3615,(R Z7088 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R Z7218 u82 82),(R u1 Z43 1)⟩,⟨Z970,(R Z4936 u76 76),Z970,Z970⟩,⟨Z2009,Z6000,Z2009,Z2009⟩,⟨Z2883,(R Z6710 u122 122),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z331 79),(R Z4174 u112 112),(R Z7411 u92 92),(R u79 Z331 79)⟩,⟨Z1277,Z5120,Z1277,Z1277⟩,⟨Z2169,Z6147,Z2169,Z2169⟩,⟨Z3219,(R Z6825 u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z519 15),Z4528,(R Z7604 u122 122),(R u15 Z519 15)⟩,⟨Z1471,Z5297,Z1471,Z1471⟩,⟨(R u102 Z2383 102),(R Z6332 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3397,(R (R (R Z6977 u44 44) u70 70) u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z728 15),Z4772,Z7755,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5731,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 (R u116 Z2684 116) 124),Z6543,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3654,(R Z7109 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R Z7241 u82 82),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),(R Z4991 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2040,(R (R Z6034 u70 70) u82 82),Z2040,Z2040⟩,⟨(R u113 Z2955 113),Z6739,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z372,Z4242,(R (R Z7503 u88 88) u92 92),Z372⟩,⟨(R u26 Z1298 26),Z5172,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2212 u44 44),(R (R Z6179 u82 82) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6855 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4634 u112 112),(R Z7644 u92 92),(R Z589 u44 44)⟩,⟨Z1504,Z5456,Z1504,Z1504⟩,⟨(R Z2476 u44 44),(R Z6394 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3465,(R (R Z7026 u70 70) u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z4812,(R Z7793 u122 122),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z5818,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),Z6588,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3701,Z7131,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4040,(R Z7265 u82 82),(R Z188 u76 76)⟩,⟨Z1129,(R (R Z5038 u76 76) u112 112),Z1129,Z1129⟩,⟨Z2104,(R Z6079 u70 70),Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z6760 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4354 u112 112),(R (R Z7530 u88 88) u122 122),(R u1 Z415 1)⟩,⟨Z1350,Z5214,Z1350,Z1350⟩,⟨Z2295,(R Z6204 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R Z6891 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4684,(R (R Z7666 u92 92) u122 122),(R u79 Z658 79)⟩,⟨Z1542,Z5500,Z1542,Z1542⟩,⟨(R u113 Z2532 113),(R Z6455 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3539,(R Z7049 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z766 15),(R Z4879 u112 112),(R Z7839 u122 122),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),Z5846,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6627 u122 122),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3761,Z7159,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3769,(R Z7169 u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z4888,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1906 102),Z5856,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),(R Z6636 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4062 u76 76),(R Z7276 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨Z1168,(R Z5046 u76 76),Z1168,Z1168⟩,⟨Z2113,(R Z6095 u70 70),Z2113,Z2113⟩,⟨(R u124 (R (R Z3120 u92 92) u122 122) 124),Z6769,(R u124 (R (R Z3120 u92 92) u122 122) 124),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R (R Z7541 u44 44) u88 88),(R u65 Z441 65)⟩,⟨Z1364,Z5235,Z1364,Z1364⟩,⟨Z2319,(R Z6212 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3274 63),(R (R Z6904 u70 70) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z676,(R Z4710 u112 112),(R Z7676 u92 92),Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5587,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6464 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,Z7064,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R (R Z7205 u82 82) u88 88),(R u65 Z31 65)⟩,⟨Z949,(R Z4918 u76 76),Z949,Z949⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z5963 u82 82),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u127 Z2849 127),(R Z6676 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4124,(R Z7333 u92 92),(R (R Z270 u22 22) u38 38)⟩,⟨Z1201,Z5089,Z1201,Z1201⟩,⟨Z2145,Z6131,Z2145,Z2145⟩,⟨Z3189,(R Z6806 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u26 Z478 26),Z4482,(R (R Z7573 u44 44) u92 92),(R u26 Z478 26)⟩,⟨(R u26 Z1406 26),Z5263,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2360,(R Z6276 u44 44),Z2360,Z2360⟩,⟨Z3355,(R (R (R Z6954 u44 44) u70 70) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z709,(R Z4750 u76 76),Z7708,Z709⟩,⟨(R (R Z1654 u88 88) u92 92),Z5658,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6502,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3620,(R (R Z7094 u88 88) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R (R Z7226 u82 82) u122 122),(R u65 Z70 65)⟩,⟨Z976,(R Z4959 u76 76),Z976,Z976⟩,⟨Z2024,(R Z6011 u44 44),Z2024,Z2024⟩,⟨(R u116 Z2896 116),(R (R Z6719 u70 70) u92 92),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4196,(R Z7432 u92 92),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),Z5140,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2180,Z6156,Z2180,Z2180⟩,⟨(R Z3228 u122 122),Z6832,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4535,(R (R Z7626 u44 44) u122 122),(R u79 Z555 79)⟩,⟨Z1482,(R Z5309 u112 112),Z1482,Z1482⟩,⟨(R u102 Z2394 102),(R Z6350 u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3436,(R Z6988 u70 70),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z734 15),Z4781,(R Z7765 u122 122),(R u15 Z734 15)⟩,⟨(R u102 Z1756 102),Z5737,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2700,Z6556,Z2700,Z2700⟩,⟨Z3666,(R Z7114 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z4007,(R Z7249 u82 82),Z141⟩,⟨(R u86 Z1057 86),(R Z5005 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2054 u38 38),(R Z6051 u70 70),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u26 Z2984 26),Z6744,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z378,Z4322,(R (R Z7508 u88 88) u92 92),Z378⟩,⟨(R u26 Z1303 26),(R Z5179 u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2223,(R (R Z6188 u82 82) u92 92),Z2223,Z2223⟩,⟨(R u127 Z3253 127),(R Z6868 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4648,(R Z7650 u92 92),(R u15 Z621 15)⟩,⟨(R u26 Z1513 26),Z5461,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2510 49),Z6408,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,(R Z7037 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),Z4842,(R Z7810 u44 44),(R u79 Z754 79)⟩,⟨(R u36 Z1825 36),Z5827,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2750,Z6603,Z2750,Z2750⟩,⟨Z3733,Z7141,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7181 u82 82),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4895,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1951 102),(R Z5865 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2806,(R Z6650 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),(R Z4076 u76 76),(R (R Z7282 u82 82) u122 122),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R (R Z5053 u76 76) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,(R Z6102 u82 82),Z2125,Z2125⟩,⟨(R u63 Z3140 63),(R Z6774 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4428,(R (R Z7551 u88 88) u122 122),(R u65 Z450 65)⟩,⟨(R Z1388 u92 92),Z5241,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2342,(R Z6218 u82 82),Z2342,Z2342⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z6909 u70 70) u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z689,Z4726,(R (R (R Z7681 u44 44) u92 92) u122 122),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5604 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6471 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,(R Z7081 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R (R (R Z7210 u44 44) u82 82) u88 88),(R u1 Z36 1)⟩,⟨Z960,(R Z4925 u76 76),Z960,Z960⟩,⟨Z1977,(R Z5982 u92 92),Z1977,Z1977⟩,⟨Z2859,(R (R Z6687 u44 44) u122 122),Z2859,Z2859⟩⟩,⟨⟨Z300,Z4144,(R Z7339 u92 92),Z300⟩,⟨Z1235,Z5095,Z1235,Z1235⟩,⟨Z2155,Z6138,Z2155,Z2155⟩,⟨Z3197,(R Z6818 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R Z507 u76 76),(R Z4498 u112 112),(R Z7587 u122 122),(R Z507 u76 76)⟩,⟨Z1447,(R Z5288 u112 112),Z1447,Z1447⟩,⟨(R Z2369 u38 38),(R Z6292 u122 122),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3375,(R (R Z6966 u44 44) u70 70),Z3375,Z3375⟩⟩,⟨⟨(R Z718 u70 70),Z4761,(R Z7736 u44 44),(R Z718 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5689 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6519,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,Z7098,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u76 76),(R (R Z7230 u82 82) u92 92),(R u1 Z92 1)⟩,⟨Z984,(R Z4963 u76 76),Z984,Z984⟩,⟨Z2029,Z6023,Z2029,Z2029⟩,⟨Z2912,Z6732,Z2912,Z2912⟩⟩,⟨⟨Z354,Z4211,(R Z7467 u122 122),Z354⟩,⟨(R u26 Z1291 26),(R Z5144 u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2186 u122 122),(R Z6165 u122 122),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 Z3234 63),Z6841,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z568,Z4542,(R Z7634 u92 92),Z568⟩,⟨Z1494,(R Z5439 u112 112),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6358 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3454,(R (R Z7000 u70 70) u122 122),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z741 15),Z4802,Z7776,(R u15 Z741 15)⟩,⟨(R u36 Z1771 36),Z5742,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2707 49),(R Z6567 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3682,Z7119,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z158,Z4024,(R Z7253 u82 82),Z158⟩,⟨(R u86 Z1111 86),(R Z5009 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u102 Z2072 102),(R Z6059 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3042 u60 60),(R Z6751 u82 82),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4328,(R Z7518 u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1307 26),Z5186,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2236,(R Z6195 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3257 127),(R Z6876 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4658 u112 112),(R (R Z7655 u44 44) u92 92),(R u15 Z634 15)⟩,⟨Z1529,Z5487,Z1529,Z1529⟩,⟨(R u113 Z2525 113),Z6434,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3510,(R Z7042 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z759 15),Z4852,(R Z7822 u122 122),(R u15 Z759 15)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5834 u112 112),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6612 u44 44),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3745,(R Z7151 u122 122),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R (R Z7187 u82 82) u122 122),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4902,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1956 102),Z5931,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),(R Z6656 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4096 u76 76),(R (R Z7289 u82 82) u122 122),(R u65 Z233 65)⟩,⟨Z1187,Z5062,Z1187,Z1187⟩,⟨Z2133,Z6110,Z2133,Z2133⟩,⟨(R u127 Z3154 127),(R Z6793 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4448,(R (R Z7559 u44 44) u88 88),(R u26 Z462 26)⟩,⟨Z1393,Z5247,Z1393,Z1393⟩,⟨Z2347,(R Z6227 u82 82),Z2347,Z2347⟩,⟨Z3318,(R (R Z6913 u70 70) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z693,(R Z4736 u76 76),Z7690,Z693⟩,⟨Z1623,Z5632,Z1623,Z1623⟩,⟨(R u49 Z2551 49),(R Z6479 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3596,(R Z7085 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R (R Z7215 u82 82) u92 92),(R u1 Z40 1)⟩,⟨Z966,(R Z4931 u76 76),Z966,Z966⟩,⟨Z2003,Z5995,Z2003,Z2003⟩,⟨(R Z2880 u52 52),(R Z6698 u122 122),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z309 15),Z4164,(R Z7378 u44 44),(R u15 Z309 15)⟩,⟨Z1261,Z5099,Z1261,Z1261⟩,⟨Z2164,Z6143,Z2164,Z2164⟩,⟨Z3201,(R Z6822 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4512,(R Z7596 u122 122),(R (R Z511 u76 76) u90 90)⟩,⟨Z1468,Z5293,Z1468,Z1468⟩,⟨Z2380,Z6310,Z2380,Z2380⟩,⟨Z3393,(R (R Z6973 u70 70) u92 92),Z3393,Z3393⟩⟩,⟨⟨(R Z723 u70 70),Z4767,Z7750,(R Z723 u70 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5727,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6538,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3649,(R Z7106 u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R (R Z7234 u82 82) u92 92),(R u65 Z116 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z4987 u76 76) u112 112),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u36 Z2037 36),(R Z6028 u122 122),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2932 49),(R Z6736 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,Z4232,(R (R Z7500 u88 88) u122 122),Z366⟩,⟨(R u26 Z1295 26),(R Z5168 u112 112),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2203,(R Z6170 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3241 63),(R Z6847 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z586,Z4628,(R Z7641 u92 92),Z586⟩,⟨Z1499,(R Z5450 u112 112),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6383 u44 44) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,(R Z7018 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),Z4808,(R Z7786 u122 122),(R u79 Z745 79)⟩,⟨Z1810,(R Z5747 u112 112),Z1810,Z1810⟩,⟨(R u113 Z2731 113),Z6580,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3688,Z7124,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z162,(R Z4034 u112 112),(R (R Z7260 u44 44) u82 82),Z162⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R Z5033 u76 76),(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2087,(R Z6071 u70 70),Z2087,Z2087⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6755 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4348,(R Z7525 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1311 26),Z5209,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2241,(R Z6200 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3261 127),(R (R Z6887 u70 70) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4672,(R Z7661 u92 92),(R u79 Z648 79)⟩,⟨Z1536,Z5496,Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z6448 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3524,(R Z7046 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z763 15),Z4856,(R Z7832 u122 122),(R u15 Z763 15)⟩,⟨(R Z1892 u38 38),Z5842,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2782 102),Z6623,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3758,Z7156,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R (R Z7197 u44 44) u82 82),(R u65 Z27 65)⟩,⟨Z922,(R Z4910 u76 76),Z922,Z922⟩,⟨(R u102 Z1964 102),(R Z5955 u70 70),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2840 127),Z6668,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4108 u76 76) u112 112),(R Z7313 u88 88),(R Z244 u70 70)⟩,⟨Z1191,Z5068,Z1191,Z1191⟩,⟨Z2141,Z6120,Z2141,Z2141⟩,⟨(R u127 Z3165 127),(R Z6799 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z472,Z4460,(R Z7567 u92 92),Z472⟩,⟨Z1399,Z5257,Z1399,Z1399⟩,⟨Z2352,(R (R Z6232 u82 82) u122 122),Z2352,Z2352⟩,⟨Z3324,(R (R Z6927 u44 44) u70 70),Z3324,Z3324⟩⟩,⟨⟨Z697,(R Z4744 u76 76),(R Z7700 u44 44),Z697⟩,⟨Z1629,(R Z5643 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2608 49),(R (R Z6491 u92 92) u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3616,(R Z7089 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R Z7220 u82 82),(R u1 Z44 1)⟩,⟨Z971,(R Z4953 u76 76),Z971,Z971⟩,⟨Z2013,Z6003,Z2013,Z2013⟩,⟨(R Z2884 u52 52),(R Z6711 u122 122),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4176 u112 112),(R Z7422 u122 122),(R u79 Z334 79)⟩,⟨Z1280,(R Z5123 u112 112),Z1280,Z1280⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨Z3223,(R Z6827 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z525 15),Z4530,(R Z7611 u122 122),(R u15 Z525 15)⟩,⟨Z1473,(R Z5299 u112 112),Z1473,Z1473⟩,⟨Z2384,Z6335,Z2384,Z2384⟩,⟨Z3399,(R (R Z6978 u70 70) u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z730 15),Z4773,(R Z7758 u122 122),(R u15 Z730 15)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R u116 Z2686 116),Z6547,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3656,(R Z7110 u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R (R Z7243 u44 44) u82 82),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R Z4995 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2047 36),(R (R Z6035 u70 70) u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2956 113),Z6740,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z374,Z4244,(R (R Z7504 u88 88) u92 92),Z374⟩,⟨(R u26 Z1299 26),Z5173,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2214 u44 44),(R Z6182 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6858 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4636 u112 112),(R Z7645 u92 92),(R Z590 u44 44)⟩,⟨(R u26 Z1506 26),Z5457,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2477 u44 44),(R (R Z6398 u88 88) u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3467,(R (R Z7027 u44 44) u70 70),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),Z4827,(R Z7798 u44 44),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z5819 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z6595,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,(R Z7132 u44 44),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4046,(R (R Z7267 u44 44) u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1130,(R Z5039 u76 76),Z1130,Z1130⟩,⟨Z2107,(R Z6080 u70 70),Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z6762 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4355 u112 112),(R Z7532 u88 88),(R u1 Z426 1)⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨Z2300,(R Z6206 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3267 63),(R Z6895 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4694 u112 112),(R (R Z7668 u44 44) u92 92),(R u79 Z659 79)⟩,⟨(R u86 Z1546 86),Z5502,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2533 113),(R Z6456 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3543,(R Z7051 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z767 15),Z4880,(R (R Z7845 u44 44) u122 122),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),(R Z5847 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2792 86),(R Z6628 u122 122),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3762,(R Z7162 u122 122),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35423 ok35423)
