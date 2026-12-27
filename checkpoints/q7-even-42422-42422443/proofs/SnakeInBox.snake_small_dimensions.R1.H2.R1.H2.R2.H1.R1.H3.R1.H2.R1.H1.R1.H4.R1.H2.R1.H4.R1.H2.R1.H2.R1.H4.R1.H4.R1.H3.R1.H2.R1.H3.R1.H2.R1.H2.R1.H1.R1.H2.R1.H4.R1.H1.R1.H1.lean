import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s38280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 8707664934791293583398) (lf 57349)) (node (lf 10773348921001831055364) (lf 95668451049518) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314768011) (lf 8855419025868775440412) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742795) (lf 9150666034429723279432) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490004103) (lf 3408207) (lf 120958225186866) (lf 13490004103)) (node (lf 4094009387) (lf 113262784577614) (lf 4094009387) (lf 4094009387)) (node (lf 51132995624981) (lf 119852807913512) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107241) (lf 1062972119015325738) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 3539321) (lf 120960372670546) (lf 10403094675)) (node (lf 134152365310100) (lf 774698306382430224) (lf 134152365310100) (lf 134152365310100)) (node (lf 53332555817045) (lf 9298140892434703007788) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077753) (lf 8560036922513145774088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214830101) (lf 963877533110681628) (lf 2214830101) (lf 2214830101)) (node (lf 532543) (lf 774704902110019612) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1135009369000935482) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 6789149506826970382372) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335431) (lf 3309863) (lf 11140792358) (lf 1335431)) (node (lf 100617059360903) (lf 1008913531129298998) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339913230) (lf 963864884028997672) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1941613) (lf 1008923970718318676) (lf 1941613) (lf 1941613))) (node (node (lf 909820593553129611) (lf 3490135) (lf 12348751928) (lf 909820593553129611)) (node (lf 11142328850567594852366) (lf 136352529055828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 1135043453861691432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896947) (lf 13288333382) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537312403) (lf 734172510832263184) (lf 1044943972181147718) (lf 10537312403)) (node (lf 135801968418967) (lf 963849490866372624) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369941) (lf 8855337970971087274030) (lf 8389369941) (lf 8389369941)) (node (lf 9445854497302812360888) (lf 945830694041911304) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270351) (lf 107214866432040) (lf 270351) (lf 270351)) (node (lf 581699) (lf 819740898383806492) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 963883575726948416) (lf 16443580645) (lf 16443580645)) (node (lf 2023615) (lf 8707628904894762926116) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 101166478721066) (lf 11074084997)) (node (lf 57727112224777) (lf 109964249595968) (lf 57727112224777) (lf 57727112224777)) (node (lf 16175079569) (lf 900819985864507432) (lf 16175079569) (lf 16175079569)) (node (lf 1135039063399416036) (lf 8855446079352376918102) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154255887) (lf 3490145) (lf 9003074058645175894072) (lf 3154255887)) (node (lf 131953073684624) (lf 1117015863829921888) (lf 131953073684624) (lf 131953073684624)) (node (lf 66526426882121) (lf 837764094328520748) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306159701) (lf 15571083368) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429642887) (lf 927848735286345744) (lf 14429642887) (lf 14429642887)) (node (lf 2039993) (lf 8043708236831480463376) (lf 2039993) (lf 2039993)) (node (lf 778331) (lf 100061195796534) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 990866690986934280) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826971) (lf 131954482479144) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 927827290380304412) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911015) (lf 1117012562409111616) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 1062939679261163556) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 8707755008982864412714) (lf 13355835527)) (node (lf 129204361732267) (lf 136347495432227) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 117653516058664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 9932890132) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3441009) (lf 1044956066809086012) (lf 9731956873)) (node (lf 133602945163411) (lf 9150287701274697891856) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825607806998102042) (lf 8265042159511796252716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147447) (lf 6125057697579801018376) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 774708756574732316) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998013082) (lf 774704900767809564) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17248821409) (lf 927843783054721082) (lf 17248821409) (lf 17248821409)) (node (lf 139105067245789) (lf 9932603412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1843361) (lf 963864889196724268) (lf 1843361) (lf 1843361)) (node (lf 57729259986953) (lf 927827290783072284) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820840) (lf 981894675970031688) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178761) (lf 1098968476817227812) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3522845) (lf 8560118003799113007142) (lf 90119)) (node (lf 125905692565637) (lf 1008913530592428078) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173196812426) (lf 9150593952646429409308) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255266859) (lf 1008919572671791182) (lf 8255266859) (lf 8255266859))) (node (node (lf 900799099506311300) (lf 3539279) (lf 990889780731117618) (lf 900799099506311300)) (node (lf 59927477723173) (lf 1080977173353726030) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327403610133) (lf 138546787287080) (lf 64327403610133) (lf 64327403610133)) (node (lf 1974511) (lf 14966734898) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 3416479) (lf 14764703832) (lf 14161207443)) (node (lf 31339772698647) (lf 783705505637187600) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869909) (lf 9150666019036560490540) (lf 6241869909) (lf 6241869909)) (node (lf 113643749955258445950943288) (lf 765686709349597192) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 1008913529384468508) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 7895981168451274506268) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 9298167921729048674362) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 747687704002871332) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3457321) (lf 134151559610406) (lf 1597579)) (node (lf 1035927981531652258) (lf 102265520652346) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714439) (lf 1116987273641295912) (lf 16040714439) (lf 16040714439)) (node (lf 7584194661) (lf 1008926169741606996) (lf 7584194661) (lf 7584194661))) (node (node (lf 1946296325) (lf 3342681) (lf 134152767569976) (lf 1946296325)) (node (lf 16040452267) (lf 1008923977362178134) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164759) (lf 783720898799976492) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 14966931530) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 878296495001272336) (lf 8707809069770579001418) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 1116971880478670864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105181121531399715726983196) (lf 9298086850338686091310) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153058410180968632) (lf 108860778528776) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 221199) (lf 109955995164712) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 8043600157037493141532) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 117653516222528) (lf 16443547813) (lf 16443547813)) (node (lf 2105473) (lf 828752495416639524) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 11408998442) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 13086916672) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131956429406352) (lf 1080963973643681832) (lf 131956429406352) (lf 131956429406352)) (node (lf 1135037413930598572) (lf 9298276023513268551766) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731956871) (lf 3195235) (lf 720956) (lf 9731956871)) (node (lf 1466419) (lf 702640709391581200) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 9297996777246626889772) (lf 66526963769417) (lf 66526963769417)) (node (lf 13724918087124272316500) (lf 16376127604) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416376969) (lf 981874338628845584) (lf 12416376969) (lf 12416376969)) (node (lf 33539064422427) (lf 981863889644453904) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827035) (lf 1135007169977516086) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 8560280116893024223240) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627507527822) (lf 783720904101576748) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007083520135) (lf 1008892084880932892) (lf 127007083520135) (lf 127007083520135)) (node (lf 9076870068535266164902) (lf 1135030259721961536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952545) (lf 115459727441956) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 1044928579018358826) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 138546787123235) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 138546787123240) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 12819136548) (lf 16040911023) (lf 16040911023))) (node (node (lf 1319057) (lf 3539313) (lf 13288276038) (lf 1319057)) (node (lf 16443187379) (lf 837748699420753936) (lf 16443187379) (lf 16443187379)) (node (lf 138003542139083) (lf 927836086876094508) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130791) (lf 90169080578056) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 878301993364799516) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 85766202261532) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 1080966172667019322) (lf 942183) (lf 942183)) (node (lf 141304224653533) (lf 111060607123476) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 319523) (lf 1008913530458210348) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 8855364982673246896156) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 1135017065582329928) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326217) (lf 9003074047650059616292) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 891803990382575654) (lf 77978150488493595035746308)) (node (lf 25841275035655) (lf 837769597188259894) (lf 25841275035655) (lf 25841275035655)) (node (lf 893003) (lf 9298275991627431346204) (lf 893003) (lf 893003)) (node (lf 15906726091) (lf 8043744299713359953998) (lf 15906726091) (lf 15906726091))) (node (node (lf 614411) (lf 3293523) (lf 101160975827000) (lf 614411)) (node (lf 15906218155) (lf 119859854393428) (lf 15906218155) (lf 15906218155)) (node (lf 12544308438262711230484) (lf 1117010363385823272) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 17248952557) (lf 14966784056) (lf 17248952557) (lf 17248952557))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 127558113624156) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 837748699823554576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 837765192497971246) (lf 6241869853) (lf 6241869853)) (node (lf 113643749955257345633878072) (lf 801715506368626696) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506840682645) (lf 1134996726765027356) (lf 121506840682645) (lf 121506840682645)) (node (lf 70922862567481) (lf 9150359765465805717532) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876069) (lf 927851479636181056) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 9002758795676143108132) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3244331) (lf 8707773021182350671910) (lf 1089541)) (node (lf 31338833174565) (lf 963877535123947578) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174932169) (lf 95661806960680) (lf 16174932169) (lf 16174932169)) (node (lf 8389500973) (lf 1080987063388209236) (lf 8389500973) (lf 8389500973))) (node (node (lf 237585) (lf 3490139) (lf 8560235107285029503032) (lf 237585)) (node (lf 96218744414351) (lf 1008926169741606947) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 819749694476828716) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 720959) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 878304191582781456) (lf 1044956066809086040) (lf 5838921751)) (node (lf 35737953558569) (lf 7896107262643771342864) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218653) (lf 1080959575597416494) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255332443) (lf 120955406614536) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319067) (lf 13086916648) (lf 1319067) (lf 1319067)) (node (lf 56630151028807) (lf 837755296893321244) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274535) (lf 136347495596096) (lf 7047274535) (lf 7047274535)) (node (lf 8658067521) (lf 8707691955289546227748) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 1062942977796046890) (lf 2617368583)) (node (lf 32438747488267) (lf 119857706909760) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618231379) (lf 981886979388424232) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 9298276029010826690656) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3342691) (lf 16375513148) (lf 13892706443)) (node (lf 11289920815357227327522) (lf 702640711002193936) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12691900407449987481672) (lf 963864884029161516) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16980549875) (lf 1062972121162809418) (lf 16980549875) (lf 16980549875))) (node (node (lf 12416458889) (lf 1080953530431176720) (lf 12416458889) (lf 12416458889)) (node (lf 94905178124558541550600218) (lf 1134986279256752144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 70925010313249) (lf 9298059833138968330294) (lf 70925010313249) (lf 70925010313249)) (node (lf 68727329366077) (lf 90169885884436) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509830173) (lf 94568939257900) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 7600959364060951412764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500755017) (lf 927851480038883400) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195139) (lf 129753378816036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3342663) (lf 101167015591986) (lf 40134926016521)) (node (lf 8633913991695816810658) (lf 109964249694280) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 981902380672499858) (lf 981894675969933352) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856946281) (lf 1062972118612672548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3309941) (lf 134153707094086) (lf 5570207763)) (node (lf 12416491669) (lf 79170474672144) (lf 12416491669) (lf 12416491669)) (node (lf 138003407855771) (lf 963864884029325356) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577880247) (lf 8707601867903835865096) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 89620667170844) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 963856087935942684) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 8265042167208377647162) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975708) (lf 127553281785876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368227) (lf 1135001675037114412) (lf 1368227) (lf 1368227)) (node (lf 127556839325832) (lf 1008892084881096732) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052579048063176) (lf 9150548940839411433544) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375377) (lf 7453250308979743342630) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1062940778772791334) (lf 1335429)) (node (lf 56628540203047) (lf 107214598209590) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 94562295316520) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 8855419053356566134862) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3359063) (lf 1098979471933276216) (lf 13624270987)) (node (lf 1433647) (lf 123158389325908) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 1117015860944044072) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105585) (lf 778300) (lf 2105585) (lf 2105585))) (node (node (lf 1243039678052057092) (lf 3473791) (lf 134155988795496) (lf 1243039678052057092)) (node (lf 135802102669479) (lf 9297996761853464100880) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 963865983540789294) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956283625) (lf 8560117987306438590472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 120957017759898) (lf 95668450738216) (lf 120957017759898) (lf 120957017759898)) (node (lf 96718788228421268288241696) (lf 7600842270470639566876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 1080973869248479296) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 7305676355290286866468) (lf 2056415) (lf 2056415)))) (node (node (node (lf 172037) (lf 3359023) (lf 8560280133385698639910) (lf 172037)) (node (lf 57728185999399) (lf 1080966176089964602) (lf 57728185999399) (lf 57728185999399)) (node (lf 16174932113) (lf 1008901980485435432) (lf 16174932113) (lf 16174932113)) (node (lf 139104127639725) (lf 1135039055815114836) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652997286160580612) (lf 3375457) (lf 8560280143281303289912) (lf 9887652997286160580612)) (node (lf 16174669969) (lf 1080983770423492698) (lf 16174669969) (lf 16174669969)) (node (lf 48934106603593) (lf 9150404810258172526636) (lf 48934106603593) (lf 48934106603593)) (node (lf 16309182643) (lf 14764728412) (lf 16309182643) (lf 16309182643))) (node (node (lf 1761431) (lf 107212047908880) (lf 1099005860212703320) (lf 1761431)) (node (lf 1405189058732695592) (lf 9150485859658302554128) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1135030266232520860) (lf 837769590544482358) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 891787498916200456) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826977) (lf 119859854393384) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 8855274910680699322396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 1117010363385823296) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 945846087204700196) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 11409227818) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 123151745310784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033483997203) (lf 1135009369000722472) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449731119) (lf 9127583752) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 120952453791804) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 7895909104260166680592) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 1135001672419377196) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549861) (lf 666607515668217864) (lf 16980549861) (lf 16980549861))) (node (node (lf 101165137297544) (lf 1134996725959720976) (lf 101165137297544) (lf 101165137297544)) (node (lf 138001260044443) (lf 9298122862643030704144) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695200) (lf 9150548930943806783542) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419772) (lf 8560036929110215540756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319069) (lf 927836092177694764) (lf 1319069) (lf 1319069)) (node (lf 8486466157489704943750) (lf 8265042150715703230492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 8855365006862502707272) (lf 66528037642281) (lf 66528037642281)) (node (lf 3285391) (lf 8707773020082839044132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152082650513412) (lf 3162443) (lf 108863597101106) (lf 9740205152082650513412)) (node (lf 1417261) (lf 1008916280780783688) (lf 1417261) (lf 1417261)) (node (lf 51133264076883) (lf 1135017065582231592) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657386792662171752) (lf 1062972118746890278) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570256915) (lf 3424633) (lf 127556905664586) (lf 5570256915)) (node (lf 101167016476820) (lf 1134986279256391696) (lf 101167016476820) (lf 101167016476820)) (node (lf 9224371956933029675162) (lf 1135001672419541036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9150697582724241866934) (lf 747672308961034248) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111115) (lf 900827138327379996) (lf 14698111115) (lf 14698111115)) (node (lf 11658630518499585654812) (lf 1134992876326158364) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1876131) (lf 963872580610719802) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 1044916484390453268) (lf 1056891) (lf 1056891))) (node (node (lf 55528357437477) (lf 837765192699297838) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 8043744272225569259548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465800) (lf 9298140907827865796680) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3424531) (lf 801731997163995174) (lf 3424531) (lf 3424531)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 828753594928267302) (lf 90117)) (node (lf 10773348923200854310916) (lf 107214061338670) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173398212802) (lf 9150566931048665137180) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 9298239987019668127816) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907717) (lf 3440975) (lf 127555295051826) (lf 9731907717)) (node (lf 59927477723179) (lf 963883583041880142) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 123151745450024) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194349) (lf 11945893938) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 3187075) (lf 127557442535506) (lf 12013707411)) (node (lf 134152767963284) (lf 8264916043329066860560) (lf 134152767963284) (lf 134152767963284)) (node (lf 6510321755) (lf 8855446056262632734764) (lf 6510321755) (lf 6510321755)) (node (lf 66528305946681) (lf 8707610875103090622472) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4093911069) (lf 981874339434151964) (lf 4093911069) (lf 4093911069)) (node (lf 516155) (lf 7379472334386467536924) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 9150548933142830039098) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 747687702123823140) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597575) (lf 3326247) (lf 120957419880486) (lf 1597575)) (node (lf 127005875364007) (lf 1080963977066709046) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 981879282806915112) (lf 13893198023) (lf 13893198023)) (node (lf 68727060930667) (lf 1080981565829988436) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1946296331) (lf 3178841) (lf 120958627840056) (lf 1946296331)) (node (lf 11142328850567594819598) (lf 138551552344148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 6862972516317008347180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332435) (lf 14966898758) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537312389) (lf 89619861667856) (lf 1062958370959065158) (lf 10537312389)) (node (lf 135801968320663) (lf 981863889644290064) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 9150485876150976970798) (lf 6241820701) (lf 6241820701)) (node (lf 1153058410315284664) (lf 74772696760328) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 516129) (lf 10939269160) (lf 516129) (lf 516129)) (node (lf 614467) (lf 7379517370382741323804) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1080977167783411776) (lf 15638241445) (lf 15638241445)) (node (lf 1958111) (lf 801730897652367396) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 828755795830571050) (lf 11074183301)) (node (lf 57728185999369) (lf 113260637044800) (lf 57728185999369) (lf 57728185999369)) (node (lf 131956429406408) (lf 100061195714600) (lf 131956429406408) (lf 131956429406408)) (node (lf 9298240007368016167084) (lf 9150593984532266614870) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301739535) (lf 3514795) (lf 13288128572) (lf 5301739535)) (node (lf 131953073684624) (lf 1117015865977405536) (lf 131953073684624) (lf 131953073684624)) (node (lf 53332287332425) (lf 8264979109117012951084) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727597867093) (lf 15839256684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429905047) (lf 89619862028304) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 8265069165716397735952) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 1008906378532094006) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 1044909887320686600) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237135) (lf 136350381572136) (lf 1237135) (lf 1237135)) (node (lf 113812943986823) (lf 85767544635420) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577781959) (lf 1135026961187029056) (lf 16577781959) (lf 16577781959)) (node (lf 17249050849) (lf 1098968476816998436) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 8560199070791429079082) (lf 11208417415)) (node (lf 102815948431499) (lf 136350381572160) (lf 102815948431499) (lf 102815948431499)) (node (lf 102157552558725185994768402) (lf 123151745286184) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 14966489108) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956873) (lf 3457393) (lf 1062977062656868412) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 9297861653864642740240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 8855337969871575646252) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986896951) (lf 6272631650169745866760) (lf 7986896951) (lf 7986896951))) (node (node (lf 3959660571) (lf 878296495806578716) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 783712100156768284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 102260219052090) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180253) (lf 81369766526996) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15100813457) (lf 963877534184423468) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745161) (lf 7896134290838605381660) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 1008916274136907848) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211529) (lf 8560280132286187012132) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 8707691956389057855526) (lf 155655)) (node (lf 1026915284114751620) (lf 1080959579020197934) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 9298167905236374257692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 1080977167783460942) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3162451) (lf 1044932977064869938) (lf 1138699)) (node (lf 7315234853) (lf 1135020368882270286) (lf 7315234853) (lf 7315234853)) (node (lf 64327672045589) (lf 981902372551442472) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175177961) (lf 1062972119552196658) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 3473789) (lf 15570108504) (lf 12013756563)) (node (lf 65424767508519) (lf 819734301314039824) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718605909) (lf 9298276000423524368428) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950812216) (lf 8560054936911655288840) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6241624093) (lf 1080953531236483100) (lf 6241624093) (lf 6241624093)) (node (lf 1564855) (lf 8043555121041219354652) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 9150666026733141884986) (lf 1990819) (lf 1990819)) (node (lf 2105595) (lf 8117315080136474017828) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3506473) (lf 891803991590617126) (lf 1335443)) (node (lf 1035923583015338118) (lf 107214866481210) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893165199) (lf 1135001672419213352) (lf 13893165199) (lf 13893165199)) (node (lf 8389533805) (lf 1080983764853276756) (lf 8389533805) (lf 8389533805))) (node (node (lf 3020038149) (lf 3359067) (lf 891813887195267128) (lf 3020038149)) (node (lf 11745419407) (lf 1080981571400237142) (lf 11745419407) (lf 11745419407)) (node (lf 135804116066455) (lf 8264925065921484406828) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846332147) (lf 14094426194) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 783715955024183312) (lf 1044946171204403274) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1134986279256588304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 963865983540953134) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056315) (lf 111059801817096) (lf 2056315) (lf 2056315))) (node (node (lf 778267) (lf 109964249595944) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 8264961085922410414108) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611172) (lf 119852807913536) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 8658067577) (lf 101166076067876) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 93464394432554) (lf 1543577607)) (node (lf 10920940896786378424328) (lf 117653516058659) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1080987069697294480) (lf 102258876825640) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1135039063399366828) (lf 9298167939321234718810) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11745239183) (lf 3228003) (lf 14764703804) (lf 11745239183)) (node (lf 32439284424723) (lf 6346382602065745772560) (lf 32439284424723) (lf 32439284424723)) (node (lf 103972048137830297584173128) (lf 900814488306450476) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 13724936101522781798484) (lf 16375513183) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10805747849) (lf 981891930814890000) (lf 10805747849) (lf 10805747849)) (node (lf 67624059232299) (lf 1008885487811330064) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827031) (lf 900819986669961270) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 8707908112678497615880) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 878297596391964716) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 1080949679992602652) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1117024657037197376) (lf 1908841) (lf 1908841)) (node (lf 1157563659344281824) (lf 11006574628) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1122313) (lf 3227975) (lf 1062942977796276266) (lf 1122313)) (node (lf 129205167055019) (lf 138549404860480) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953375891) (lf 927851479636181032) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040714415) (lf 11006631972) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3178869) (lf 120959567364166) (lf 1204243)) (node (lf 12013838485) (lf 79169132494864) (lf 12013838485) (lf 12013838485)) (node (lf 121510733373595) (lf 8043708252224643252268) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130775) (lf 738665111585325064) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 837759151358033948) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 900805692213231644) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 1116994970222854202) (lf 942187) (lf 942187)) (node (lf 139104664527069) (lf 115458653700116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 352291) (lf 1080958479508570156) (lf 352291) (lf 352291)) (node (lf 13490512009) (lf 9298086840443081441308) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803301) (lf 8043744296414825070664) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178765) (lf 765703200144965670) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 945847186716327974) (lf 1106053)) (node (lf 30239321546759) (lf 100066497396790) (lf 30239321546759) (lf 30239321546759)) (node (lf 893021) (lf 783720896249823272) (lf 893021) (lf 893021)) (node (lf 15906726059) (lf 8265105228598277226574) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885902347) (lf 3342675) (lf 990893079265771576) (lf 2885902347)) (node (lf 130303739125925) (lf 123151745450019) (lf 130303739125925) (lf 130303739125925)) (node (lf 1761367) (lf 1008926169741606952) (lf 1761367) (lf 1761367)) (node (lf 1974509) (lf 1044940129259290680) (lf 1974509) (lf 1974509))) (node (node (lf 1220629) (lf 3383707) (lf 129757136912476) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 837748701165731856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 837765193840148526) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554793) (lf 828737102253850632) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87971467575444) (lf 1135014318951071772) (lf 87971467575444) (lf 87971467575444)) (node (lf 70922862567457) (lf 9297933718055750565916) (lf 70922862567457) (lf 70922862567457)) (node (lf 7315726437) (lf 109956800512064) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 6789167521225479897124) (lf 2105535) (lf 2105535)))) (node (node (node (lf 73733) (lf 3260715) (lf 8560235097389424853030) (lf 73733)) (node (lf 22542605918217) (lf 981886984287633466) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181585) (lf 900815587817930792) (lf 13893181585) (lf 13893181585)) (node (lf 110016824881924623630630956) (lf 1117015860944044116) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 368657) (lf 3539291) (lf 990893079266000952) (lf 368657)) (node (lf 8781505959233624260750) (lf 1008926174237950042) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 7379517379178834346028) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880243) (lf 1564760) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237139) (lf 79169132453904) (lf 1062970465587003480) (lf 1237139)) (node (lf 66524816023607) (lf 8043681215233716191248) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499295962) (lf 1116988373153251374) (lf 138553499295962) (lf 138553499295962)) (node (lf 8255332411) (lf 127552476479496) (lf 8255332411) (lf 8255332411))) (node (node (lf 1319063) (lf 117658683621416) (lf 1319063) (lf 1319063)) (node (lf 43435608825863) (lf 7379535384781250838556) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986798631) (lf 138546787287104) (lf 7986798631) (lf 7986798631)) (node (lf 8658034801) (lf 9002839860469435924516) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 108863060230186) (lf 2617434119)) (node (lf 58827831894059) (lf 119859854393408) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757764691) (lf 1008908577555300392) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584211023) (lf 9298276037806919712880) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3178857) (lf 945864778902454332) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 7379400270195359711248) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1008900880973955116) (lf 1794139) (lf 1794139)) (node (lf 139104933028069) (lf 1062972121699680338) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 828750302433935496) (lf 1080971122617221136) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94905178124557991190806554) (lf 8043744265628499492880) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450695256) (lf 1008906378532257846) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727329235005) (lf 8560027921910960783380) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346513) (lf 107213926957100) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 900805693018800156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227497) (lf 7896134315027861192776) (lf 62129454227497) (lf 62129454227497)) (node (lf 3219847) (lf 134151425392676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061023700435124228) (lf 3424585) (lf 11945869362) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 963880284506996808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089988771729391762) (lf 1008916274136809512) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926084186217) (lf 12819152934) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422740499) (lf 3252619) (lf 115462277578826) (lf 3422740499)) (node (lf 16443187365) (lf 1008885487810969616) (lf 16443187365) (lf 16443187365)) (node (lf 138003407790235) (lf 1008900880974118956) (lf 138003407790235) (lf 138003407790235)) (node (lf 16577781975) (lf 9002749773083725561864) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 85766403784732) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311917) (lf 1008892084880736284) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 8855337977568157040698) (lf 1925349) (lf 1925349)) (node (lf 1153060609606910172) (lf 129752305074196) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1400995) (lf 1135014320024813612) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1080949679992766492) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 8265123239698251857992) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457297) (lf 765703202024013862) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 108862791794726) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 963877534855512118) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 43435743043599) (lf 900814488306286632) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 9298140911126400680014) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3408215) (lf 108863999754296) (lf 11476885643)) (node (lf 25841409253391) (lf 131952334995540) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 1135030259721961512) (lf 47834326425623) (lf 47834326425623)) (node (lf 1990771) (lf 1826876) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 134156257230956) (lf 10182981046450943836164)) (node (lf 135802102669463) (lf 900799095143661584) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 1116988373153087534) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238713) (lf 8707691939896383438856) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120956816408724) (lf 100066497314856) (lf 120956816408724) (lf 120956816408724)) (node (lf 11806492703664705601568) (lf 783712102706954268) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693605) (lf 1117002666804314176) (lf 7315693605) (lf 7315693605)) (node (lf 2056383) (lf 765702102512386084) (lf 2056383) (lf 2056383)))) (node (node (node (lf 303109) (lf 3440943) (lf 8707908129171172032550) (lf 303109)) (node (lf 57727112241161) (lf 1135009371618508858) (lf 57727112241161) (lf 57727112241161)) (node (lf 16175079625) (lf 1116988373152940072) (lf 16175079625) (lf 16175079625)) (node (lf 139104396091621) (lf 1135043453861691476) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 3408225) (lf 9003002001051137835064) (lf 1171471)) (node (lf 16174653585) (lf 1135026965952036954) (lf 16174653585) (lf 16174653585)) (node (lf 66526426882133) (lf 9297978762848117375020) (lf 66526426882133) (lf 66526426882133)) (node (lf 9224480056519836713138) (lf 14967079004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 900809545336029200) (lf 9003056064037875679324) (lf 12282159251)) (node (lf 1515703) (lf 9298059812248247402512) (lf 1515703) (lf 1515703)) (node (lf 138553297944732) (lf 8264979114614571089974) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599003) (lf 909801897425715208) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269911) (lf 123156241842216) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 9150422815860589019164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1135024762163740736) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 90165859549220) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 127554758180906) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 123158389325888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63227623530515) (lf 109955995140136) (lf 63227623530515) (lf 63227623530515)) (node (lf 16175194347) (lf 14966390792) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3285391) (lf 127550328864828) (lf 1187857)) (node (lf 16308953267) (lf 8043483056850111528976) (lf 16308953267) (lf 16308953267)) (node (lf 104575551798932480008470554) (lf 7600959372857044434988) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1135043461982863588) (lf 81372987424776) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101165808402568) (lf 1135014318145765392) (lf 101165808402568) (lf 101165808402568)) (node (lf 855786745484361882) (lf 9150593946049359642640) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12987084341976450662432) (lf 9150593966940080570422) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 114852675792889672658288700) (lf 93468420816916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813393) (lf 927848737165393964) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 8855337961075482624028) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 9150512912042392404040) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293443) (lf 990882084149723172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205152083120300038) (lf 3244363) (lf 111062620389426) (lf 9740205152083120300038)) (node (lf 33538124898341) (lf 1080973874818842696) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327403610195) (lf 113255335444520) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200723052) (lf 12819185706) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570453523) (lf 3449251) (lf 129755928952906) (lf 5570453523)) (node (lf 134152768077988) (lf 6715389541134645952528) (lf 134152768077988) (lf 134152768077988)) (node (lf 9224371956933029609626) (lf 8265105209906579554348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2039929) (lf 91268592222216) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 927831143905607708) (lf 14698373275) (lf 14698373275)) (node (lf 11658900736126696767532) (lf 6420241642551826022428) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1925351) (lf 1008908577555513402) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 8707908119275567382548) (lf 1056887) (lf 1056887))) (node (node (lf 10773096719422698307588) (lf 95668450885678) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314800843) (lf 8265105201110486532124) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449416) (lf 8855446071655795523656) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178773) (lf 97867675353126) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 101166210285606) (lf 155653)) (node (lf 11611185285) (lf 981880387217866798) (lf 11611185285) (lf 11611185285)) (node (lf 981897982089117834) (lf 9298140883638609985564) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960491) (lf 9298276015816687157320) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490004101) (lf 3457359) (lf 129754318340146) (lf 13490004101)) (node (lf 7315234859) (lf 1008919577168183374) (lf 7315234859) (lf 7315234859)) (node (lf 64327672078421) (lf 131948912214056) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194345) (lf 12819251250) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161191059) (lf 3219847) (lf 129756465823826) (lf 14161191059)) (node (lf 1499191) (lf 9150359758868735950864) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 9150593961442522431532) (lf 68725987057755) (lf 68725987057755)) (node (lf 66527500640313) (lf 9002758780282980319240) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4093878293) (lf 981891931620196380) (lf 4093878293) (lf 4093878293)) (node (lf 516151) (lf 7600833263271384809500) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 8855446063959214129210) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 91270471270436) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1204363) (lf 3375401) (lf 127554489745446) (lf 1204363)) (node (lf 127005338427527) (lf 1080971125167358006) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040714443) (lf 1008900880973791272) (lf 16040714443) (lf 16040714443)) (node (lf 7584194667) (lf 1117010363385823316) (lf 7584194667) (lf 7584194667))) (node (node (lf 139275) (lf 3277145) (lf 127555697705016) (lf 139275)) (node (lf 11745452199) (lf 981902379597906006) (lf 11745452199) (lf 11745452199)) (node (lf 135804116164807) (lf 783720897457799212) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332403) (lf 13557555274) (lf 8255332403) (lf 8255332403))) (node (node (lf 1286293) (lf 107212047712272) (lf 945866978328461386) (lf 1286293)) (node (lf 7010591510958326464662) (lf 1008885487811166224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 927837186387722286) (lf 68725718556701) (lf 68725718556701)) (node (lf 1121531563521933496) (lf 1044909887320457224) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 778273) (lf 13086752808) (lf 778273) (lf 778273)) (node (lf 680003) (lf 819740899725983772) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1117005965339246656) (lf 16443613413) (lf 16443613413)) (node (lf 1958079) (lf 97867541135396) (lf 1958079) (lf 1958079)))) (node (node (node (lf 90169886703749) (lf 3277107) (lf 8560118005998136262698) (lf 90169886703749)) (node (lf 10920940896786378440740) (lf 113262784528448) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 123159128375440) (lf 963870381587218472) (lf 123159128375440) (lf 123159128375440)) (node (lf 1080994218402152620) (lf 9298167937122211463254) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5301985295) (lf 3539297) (lf 13556596796) (lf 5301985295)) (node (lf 16107552912) (lf 1135030264486920288) (lf 16107552912) (lf 16107552912)) (node (lf 66526963769429) (lf 8855274919476792344620) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676557187077582389332) (lf 15838576735) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10134659209) (lf 107212048072720) (lf 10134659209) (lf 10134659209)) (node (lf 33539064487979) (lf 9298086833846011674640) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1080963973643763766) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 1062924286098604040) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564823) (lf 136352529055784) (lf 1564823) (lf 1564823)) (node (lf 127008023060679) (lf 963856087936139292) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1080987063388209216) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 108862657576996) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8707773023381373927466) (lf 13355901063)) (node (lf 129205167038635) (lf 136347495456832) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 131948912050216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 860288694903832612) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187983) (lf 3482023) (lf 1099005860212703292) (lf 1187983)) (node (lf 12416606373) (lf 774698303698042896) (lf 12416606373) (lf 12416606373)) (node (lf 138003542139091) (lf 9150485875051465343020) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986667575) (lf 6789140484234552836104) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 783715955829489692) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026797) (lf 819740897712603164) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 963872580610555962) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 1044916484390223892) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1335331) (lf 981879287706239020) (lf 1335331) (lf 1335331)) (node (lf 1477229061188665352) (lf 8043708243428550230044) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 108807751456828358694338600) (lf 1080973869248577608) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227913) (lf 8707908128071660404772) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 9002839861568947552294) (lf 155659)) (node (lf 1368103) (lf 1116988376039227438) (lf 1368103) (lf 1368103)) (node (lf 7315628107) (lf 9150666010240467468316) (lf 7315628107) (lf 7315628107)) (node (lf 16040960235) (lf 1117005965339295822) (lf 16040960235) (lf 16040960235))) (node (node (lf 221195) (lf 3195219) (lf 9003074055346641010738) (lf 221195)) (node (lf 7315365933) (lf 117658683621460) (lf 7315365933) (lf 7315365933)) (node (lf 12544200349672429731860) (lf 1008923970718318632) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16175177961) (lf 12819300408) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161240211) (lf 3506557) (lf 15838576728) (lf 14161240211)) (node (lf 65424633258023) (lf 8264961079325340647440) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 6863008546213539004462) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643491687329514818043960) (lf 8707628889501600137224) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663781805736280084) (lf 1080971123422527516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 8264916049926136627228) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 9298239979323086733370) (lf 1597603) (lf 1597603)) (node (lf 2105591) (lf 8560036937906308562980) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3162411) (lf 8117459196424061763622) (lf 1597587)) (node (lf 1035927981061849222) (lf 927843788759089210) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 819750793317302312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 1117012562409111636) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 139269) (lf 3391835) (lf 8117459206319666413624) (lf 139269)) (node (lf 16040452263) (lf 1117010368419266646) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951430) (lf 9150368781461153497132) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662547) (lf 14093639762) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691175955) (lf 878301992559493136) (lf 990907372917162066) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 7600959357463881646096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 981880382318870574) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615707) (lf 115457848393736) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 113262784528424) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 9150404801462079504412) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 123151745450048) (lf 1892455) (lf 1892455)) (node (lf 8658067569) (lf 828752497295687716) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 990885382684377130) (lf 2617319431)) (node (lf 1400875) (lf 117658683621440) (lf 1400875) (lf 1400875)) (node (lf 131956429357200) (lf 900822184887795752) (lf 131956429357200) (lf 131956429357200)) (node (lf 1957999) (lf 9298276025712291807322) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3260771) (lf 15570108476) (lf 13892722831)) (node (lf 63225878470707) (lf 6715317483540607893520) (lf 63225878470707) (lf 63225878470707)) (node (lf 12691792317210438565960) (lf 927836086473326636) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104933028083) (lf 16376389748) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416458901) (lf 1008895936393117712) (lf 12416458901) (lf 12416458901)) (node (lf 67623924949035) (lf 1080943082922999824) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 8855337975369133785142) (lf 1827023) (lf 1827023)) (node (lf 70926889558077) (lf 9003056017858387312648) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 2214830097) (lf 819749701120606252) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 1116978477548437532) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642343) (lf 1135039055815114816) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 120957285662756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541129293831) (lf 3260743) (lf 8707908131370195288106) (lf 22541129293831)) (node (lf 129204361715851) (lf 138551552344128) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605092909203) (lf 109956800512040) (lf 133605092909203) (lf 133605092909203)) (node (lf 8855513644349823500462) (lf 14966620196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 3195253) (lf 127556637229126) (lf 1543675923)) (node (lf 16443138213) (lf 900799095143464976) (lf 16443138213) (lf 16443138213)) (node (lf 138003542139035) (lf 8265069181109560524844) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130743) (lf 8117306057544056471560) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 878304192388087836) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860077) (lf 927827290380107804) (lf 68723570860077) (lf 68723570860077)) (node (lf 942115) (lf 1135009369000771642) (lf 942115) (lf 942115)) (node (lf 9445872513900345131228) (lf 9932832788) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 417827) (lf 1080971124496269356) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 963856087936303132) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 8265105225299742343240) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 93469628776486) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 91265371176998) (lf 1138821)) (node (lf 56628540153895) (lf 107214598045750) (lf 56628540153895) (lf 56628540153895)) (node (lf 182526178721866) (lf 819749693805658152) (lf 182526178721866) (lf 182526178721866)) (node (lf 16040943819) (lf 9150548944137946316878) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3391829) (lf 1044936275599523896) (lf 5033517067)) (node (lf 15906218149) (lf 123156241842260) (lf 15906218149) (lf 15906218149)) (node (lf 48934106587207) (lf 1080983764853276712) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248952553) (lf 1062972119954849848) (lf 17248952553) (lf 17248952553))) (node (node (lf 1243008891726479364) (lf 3408255) (lf 134155183489116) (lf 1243008891726479364)) (node (lf 101717107957927) (lf 8264979093723850162192) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 900815587818078254) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554745) (lf 101164197019656) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990879889489084564) (lf 94568939094056) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806208975238779568160) (lf 6862972507520915324956) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 963880277192015936) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 765702100633337892) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 8707809049979369701414) (lf 1409359877)) (node (lf 57727112241189) (lf 1008908582051905594) (lf 57727112241189) (lf 57727112241189)) (node (lf 16175079631) (lf 95663149137960) (lf 16175079631) (lf 16175079631)) (node (lf 139104396091627) (lf 1135030259721961556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 237573) (lf 3342685) (lf 1044936275599753272) (lf 237573)) (node (lf 11745468561) (lf 1008926176385433690) (lf 11745468561) (lf 11745468561)) (node (lf 9076798001593970114710) (lf 819749695819005996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315731) (lf 778328) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237127) (lf 89619861864464) (lf 1098999263142838360) (lf 1237127)) (node (lf 66524279136297) (lf 8265042144118633463824) (lf 66524279136297) (lf 66524279136297)) (node (lf 123160135155868) (lf 1135002771931168814) (lf 123160135155868) (lf 123160135155868)) (node (lf 8255135803) (lf 129751499767816) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319055) (lf 117660831105064) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 837755298235498524) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1008923970718318656) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 11006345252) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 111062083518506) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 123151745286179) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834460741651) (lf 1080966172666970152) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584210991) (lf 1564767) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3211625) (lf 108857557303356) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 7600761199080276983824) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978123) (lf 1080958476085624876) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980582645) (lf 1099008066416705644) (lf 16980582645) (lf 16980582645))) (node (node (lf 87970997764232) (lf 1116982327450206224) (lf 87970997764232) (lf 87970997764232)) (node (lf 102816351084699) (lf 8265105194513416765456) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517664) (lf 1116992771199762486) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68726792364093) (lf 91269397528596) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509830161) (lf 900814494413422636) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 7896107269240841109532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 8043708267617806041160) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227907) (lf 891802892078989348) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205138888510980100) (lf 3490121) (lf 1044932977064640562) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 981894683016511560) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089990970752647314) (lf 1080973869248479272) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13577380161132323242088) (lf 11140849702) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570224147) (lf 3375481) (lf 13556711498) (lf 5570224147)) (node (lf 16443187349) (lf 1080943082922639376) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956933029675210) (lf 1080958476085788716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781943) (lf 6272640657369000624136) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 107212853215260) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 1080949679992406044) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 9150485882748046737466) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 134150351650836) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1466531) (lf 819750800632234030) (lf 1466531) (lf 1466531)) (node (lf 6107553867) (lf 1116978477548601372) (lf 6107553867) (lf 6107553867)) (node (lf 1080992019110461640) (lf 8855419050058031251528) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490065) (lf 8560054953404329705510) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 111061815083046) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 981884785264377910) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339946054) (lf 927836086473162792) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15772246187) (lf 9298239990318203011150) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3424599) (lf 111063023042616) (lf 13624369291)) (node (lf 61026049810471) (lf 131954482479188) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151174) (lf 1117024657037197352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679251) (lf 129757338239036) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 13086752803) (lf 8707773038774536716358) (lf 10537312403)) (node (lf 100617327796375) (lf 927820693310537744) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 1135002771931004974) (lf 6510321693) (lf 6510321693)) (node (lf 141303956185273) (lf 9002839845076273135624) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120957017759892) (lf 107214597963816) (lf 120957017759892) (lf 120957017759892)) (node (lf 11806492703664705568800) (lf 9150368772665060474908) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 1135017065582231616) (lf 7852564517) (lf 7852564517)) (node (lf 2023663) (lf 8117333094534983532580) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 97867943788586) (lf 2483200005)) (node (lf 31338833158153) (lf 1135014320964337722) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101141137) (lf 837769590141796392) (lf 15101141137) (lf 15101141137)) (node (lf 139104396091565) (lf 8265123247394833252438) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140973579) (lf 3440993) (lf 8707908139066776682552) (lf 1140973579)) (node (lf 11678351504) (lf 1080987066810892384) (lf 11678351504) (lf 11678351504)) (node (lf 53332287348809) (lf 837764092986343468) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 15570821224) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 900827137522073616) (lf 9003074085033454960744) (lf 14429642899)) (node (lf 16711622839) (lf 927820693713305616) (lf 16711622839) (lf 16711622839)) (node (lf 138553499295900) (lf 9297996782744185028662) (lf 138553499295900) (lf 138553499295900)) (node (lf 16980598971) (lf 8560199052099731406856) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269903) (lf 123158389325864) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 9297996768450533867548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 1008926169741606976) (lf 15638257831) (lf 15638257831)) (node (lf 8657838145) (lf 990882084149493796) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 129753781469226) (lf 13355786375)) (node (lf 102816082665643) (lf 131952334995520) (lf 102816082665643) (lf 102816082665643)) (node (lf 63227757748243) (lf 113254932676648) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194343) (lf 1062972116733624328) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731785) (lf 3375473) (lf 129749620555836) (lf 2214731785)) (node (lf 12550824083) (lf 8264843985735028801552) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 900814489111822380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023543) (lf 666607517547266056) (lf 2023543) (lf 2023543))) (node (node (lf 101165808386184) (lf 89620666974236) (lf 101165808386184) (lf 101165808386184)) (node (lf 1126004372998078634) (lf 9150666003643397701648) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17248821469) (lf 9298276005921082507318) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792889672121417788) (lf 97866467393556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15100813469) (lf 94568939421740) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745223) (lf 9150485866255372320796) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 9298086864632337252424) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326211) (lf 1044925280483475492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152083120300036) (lf 3391821) (lf 115460666966066) (lf 9740205152083120300036)) (node (lf 3020251173) (lf 1117002671837872200) (lf 3020251173) (lf 3020251173)) (node (lf 48933972369429) (lf 1117005965339246632) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723048) (lf 11409285162) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 82814444134824463330082835) (lf 3473785) (lf 134153975529546) (lf 82814444134824463330082835)) (node (lf 134152768077972) (lf 774698305040252944) (lf 134152768077972) (lf 134152768077972)) (node (lf 9224371956382669815962) (lf 9150548925446248644652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528440295513) (lf 747672310840082440) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8043618171440365453450) (lf 927848736091652124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227884572) (lf 6715389547731715719196) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990887) (lf 1080966172667183162) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 6272640672762163413028) (lf 1056879) (lf 1056879))) (node (node (lf 10773348923201055662114) (lf 107214061174830) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 120410416439435) (lf 9150548916650155622428) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 9150593976835685220424) (lf 1925227) (lf 1925227)) (node (lf 3195157) (lf 7453286337776762372134) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 828753596807315494) (lf 286725)) (node (lf 15369347237) (lf 1008901984982138926) (lf 15369347237) (lf 15369347237)) (node (lf 1053955576127045770) (lf 8855446047466539712540) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266891) (lf 981897974504915022) (lf 8255266891) (lf 8255266891))) (node (node (lf 13490069641) (lf 3490127) (lf 134152364916786) (lf 13490069641)) (node (lf 4094009381) (lf 1008919579315667022) (lf 4094009381) (lf 4094009381)) (node (lf 51133264076821) (lf 136347495596072) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194345) (lf 11946156082) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 3391869) (lf 134154512400466) (lf 12013723795)) (node (lf 31339772796967) (lf 783705504295010320) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 9298167914032467279916) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950943320) (lf 93467615510536) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6241361941) (lf 1008895937198424092) (lf 6241361941) (lf 6241361941)) (node (lf 516143) (lf 774704903452196892) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 9150593969139103825978) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 7453232293481722200100) (lf 974959) (lf 974959)))) (node (node (node (lf 1335435) (lf 3424553) (lf 129753513033766) (lf 1335435)) (node (lf 819750800901554310) (lf 1135007172595253302) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893197967) (lf 1080958476085461032) (lf 13893197967) (lf 13893197967)) (node (lf 68727060930661) (lf 1135024762163740756) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 237579) (lf 3293529) (lf 129754720993336) (lf 237579)) (node (lf 11745452175) (lf 1008923975214694486) (lf 11745452175) (lf 11745452175)) (node (lf 118211661586583) (lf 7379481350381815316524) (lf 118211661586583) (lf 118211661586583)) (node (lf 7718199347) (lf 13556768842) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220741) (lf 774708755769425936) (lf 8117513259410799607882) (lf 1220741)) (node (lf 9076653869361651925158) (lf 1080943082922835984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 9150512897748741242926) (lf 8389369885) (lf 8389369885)) (node (lf 1153058410315186360) (lf 1062924286098374664) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 221207) (lf 109962102112296) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 7896026204447548293148) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1135020364117164096) (lf 15906676901) (lf 15906676901)) (node (lf 9445859000902036996286) (lf 7453286336677250744356) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3309875) (lf 8707691958588081111082) (lf 1105927)) (node (lf 10920940888539839889416) (lf 10939433024) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 131955221397648) (lf 1008906378532012072) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135039063399415980) (lf 9150666042126304673878) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9731956875) (lf 3162467) (lf 14093533244) (lf 9731956875)) (node (lf 16107536528) (lf 1135043458626453624) (lf 16107536528) (lf 16107536528)) (node (lf 66526426865737) (lf 9150422824656682041388) (lf 66526426865737) (lf 66526426865737)) (node (lf 13724936103172250681444) (lf 15839518828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12416376981) (lf 963877532305375248) (lf 12416376981) (lf 12416376981)) (node (lf 67624059232307) (lf 963849490866536464) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843423) (lf 1116992771199598646) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 1098953083654438920) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826967) (lf 138549404860456) (lf 1826967) (lf 1826967)) (node (lf 118210990497927) (lf 981870486714056732) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 1117015860944044096) (lf 15503777959) (lf 15503777959)) (node (lf 17249018081) (lf 111061680865316) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 990885382684606506) (lf 13356032135)) (node (lf 129204227498123) (lf 136352529055808) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438020455122562727954) (lf 136347495432232) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 122606552842276) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187977) (lf 3506545) (lf 111063962566726) (lf 1187977)) (node (lf 12416606357) (lf 819734300642836496) (lf 12416606357) (lf 12416606357)) (node (lf 121510733439131) (lf 9298059827641410191404) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130803) (lf 738665109706276872) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959644179) (lf 819744752848519196) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026781) (lf 837755296490520604) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 1008908577555349562) (lf 942181) (lf 942181)) (node (lf 141304224719069) (lf 108861583835156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 303139) (lf 1008900885470511148) (lf 303139) (lf 303139)) (node (lf 1477237858288345096) (lf 8265069172313467502620) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 136905372803303) (lf 1117002666804412488) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293449) (lf 9003056033251550101540) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3522847) (lf 11140562982) (lf 286739)) (node (lf 30239724216359) (lf 1135002774548742190) (lf 30239724216359) (lf 30239724216359)) (node (lf 761931) (lf 9298239962830412316700) (lf 761931) (lf 761931)) (node (lf 16846266603) (lf 1135020364117213262) (lf 16846266603) (lf 16846266603))) (node (node (lf 352267) (lf 3277139) (lf 12348522552) (lf 352267)) (node (lf 11611234469) (lf 117660831105108) (lf 11611234469) (lf 11611234469)) (node (lf 102762974726248130400632852) (lf 1080981565829988392) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952557) (lf 12348809272) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161436819) (lf 3539325) (lf 16375513176) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 9150404794865009737744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 819750795330633774) (lf 8389369947) (lf 8389369947)) (node (lf 113643749955258445145505848) (lf 97865662087176) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230805) (lf 1116982328255512604) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222010401) (lf 8855211860285916020764) (lf 35738222010401) (lf 35738222010401)) (node (lf 8929278100447367282850) (lf 9298276008120105762874) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105583) (lf 8707610890496253411364) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 909818390100131878) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 107214866645050) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190345) (lf 837765192095219752) (lf 15101190345) (lf 15101190345)) (node (lf 7584194605) (lf 1135026961187029076) (lf 7584194605) (lf 7584194605))) (node (node (lf 3020136465) (lf 3473755) (lf 8117513249515194957880) (lf 3020136465)) (node (lf 16040452239) (lf 1135024766928781398) (lf 16040452239) (lf 16040452239)) (node (lf 999917328870719638) (lf 6863008545114027376684) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662515) (lf 14966997074) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659603) (lf 837759150552727568) (lf 9003002015344788996178) (lf 5838659603)) (node (lf 1515577) (lf 900799095949033488) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 1008901980485746734) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 9127526408) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614215221262) (lf 10939433000) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 9297978754052024352796) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 131948912214080) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 8560118002699601379364) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 1044928579018129450) (lf 4764803079)) (node (lf 32438747504683) (lf 117660831105088) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 102260219002920) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 9150666047623862812768) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3309923) (lf 15838576700) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 6862891436130552741904) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12691900407449987498056) (lf 94563637657644) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712114419) (lf 1062972120894373958) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416360585) (lf 1008913528579162128) (lf 12416360585) (lf 12416360585)) (node (lf 94905178124558541550665754) (lf 1116971880478834704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 9150485880549023481910) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 738671706776043540) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4362346525) (lf 837764099630121004) (lf 4362346525) (lf 4362346525)) (node (lf 127008023044231) (lf 1134992876326354972) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129454243881) (lf 1135043453861691456) (lf 62129454243881) (lf 62129454243881)) (node (lf 3187075) (lf 127554355527716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133315338247) (lf 3293511) (lf 9003074050948594499626) (lf 40133315338247)) (node (lf 6862972516324592599178) (lf 927851487487967304) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1089990970954113218) (lf 963880277192015912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974385) (lf 1044940127917113380) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3277173) (lf 129755660517446) (lf 3422724115)) (node (lf 16443138197) (lf 927820693310341136) (lf 16443138197) (lf 16443138197)) (node (lf 120410684874907) (lf 9150512896649229615148) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 8560027915313891016712) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 85766202220572) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 85767544438812) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 7896107285733515526202) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975724) (lf 120956211920916) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1351843) (lf 1116987276527599660) (lf 1351843) (lf 1351843)) (node (lf 15638012041) (lf 981870486714220572) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803273) (lf 8855401035659521736776) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293453) (lf 7305676356389798494246) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1044926379994873894) (lf 1204357)) (node (lf 30239724199943) (lf 927848737836482614) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 837764092583575592) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 8265123242996786741326) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3424597) (lf 1062950674377441336) (lf 11476787339)) (node (lf 129753983303844) (lf 123151745450051) (lf 129753983303844) (lf 129753983303844)) (node (lf 48934106488855) (lf 1080987063388209192) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974505) (lf 1564732) (lf 1974505) (lf 1974505))) (node (node (lf 10182981046450943836164) (lf 3441023) (lf 129757942218856) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 9150422809263519252496) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 95663149285422) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775456441) (lf 828737104132898824) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990879889489084564) (lf 107213926793256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601592) (lf 783712101364776988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258149) (lf 1008916274136809536) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 93469494558756) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 1044926379995103270) (lf 2483101701)) (node (lf 31338833174537) (lf 1008913531397734458) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101190289) (lf 963865983540641832) (lf 15101190289) (lf 15101190289)) (node (lf 132507057873069) (lf 1117024657037197396) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 368669) (lf 3318163) (lf 1062950674377670712) (lf 368669)) (node (lf 16174669997) (lf 1080983768276009050) (lf 16174669997) (lf 16174669997)) (node (lf 53332287348821) (lf 8264961094718503436332) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315699) (lf 1826904) (lf 16846315699) (lf 16846315699))) (node (node (lf 1499287) (lf 79169334018064) (lf 1062977062656868440) (lf 1499287)) (node (lf 66524816023593) (lf 8855337954478412857360) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232520860) (lf 9150548926545760272430) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599027) (lf 134149546344456) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564833) (lf 119857706909736) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 8264979100320919928860) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040927463) (lf 1080981565829988416) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 891802890870947876) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 115460130095146) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 123156241842240) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 63228026200147) (lf 1116994970222805032) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449960495) (lf 12818907144) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892968591) (lf 3309929) (lf 1044950569250865212) (lf 13892968591)) (node (lf 12550856883) (lf 702640712344371216) (lf 12550856883) (lf 12550856883)) (node (lf 51133398212635) (lf 1116987273641459756) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114405) (lf 6051198663690790535176) (lf 16712114405) (lf 16712114405))) (node (node (lf 101165808402580) (lf 1116999919636250640) (lf 101165808402580) (lf 101165808402580)) (node (lf 138001260109995) (lf 9150548910053085855760) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 8265105215404137693238) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658419804) (lf 747678907909849108) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6510092321) (lf 900827139401121836) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 8043681221830785957916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 8265069196502723313736) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260675) (lf 8707755005684329529380) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605864921497911300) (lf 3539273) (lf 1062947375842558002) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 1008916278633300040) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1117002666804314152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 14966636582) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422773267) (lf 3408249) (lf 120959835799626) (lf 3422773267)) (node (lf 16443023509) (lf 1116971880478474256) (lf 16443023509) (lf 16443023509)) (node (lf 8191345281055680184474) (lf 1116987273641623596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577650871) (lf 6789149491433807593480) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 900809546141335580) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 1116978477548240924) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 9298059835337991585850) (lf 1876163) (lf 1876163)) (node (lf 1153060609204256988) (lf 990873288056700948) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1351717) (lf 837765199141748782) (lf 1351717) (lf 1351717)) (node (lf 50033081278475) (lf 1134992876326518812) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117020816129425608) (lf 9150566955237920948296) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522833) (lf 8707628905994274553894) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 115459861659686) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1008906383028650038) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339945998) (lf 94563637493800) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224444023324234301610) (lf 981902372551442516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3473751) (lf 115461069619256) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 136350381572180) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103366625961301253300994070) (lf 1135039055815114792) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679219) (lf 13289119814) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220755) (lf 113262784528419) (lf 990900775847395398) (lf 1220755)) (node (lf 135801968418983) (lf 79170474868752) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 900815588623450158) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284712) (lf 9127297032) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270359) (lf 102265520603176) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 6863008536317934354460) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 113255335444544) (lf 15906709733) (lf 15906709733)) (node (lf 2023647) (lf 8560054952304818077732) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 828755793951522858) (lf 10000343173)) (node (lf 57728185999397) (lf 109962102112320) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174882961) (lf 100059853537320) (lf 16174882961) (lf 16174882961)) (node (lf 139104127590573) (lf 9150566962934502342742) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140973575) (lf 3473761) (lf 9003056044246666379320) (lf 1140973575)) (node (lf 16107552940) (lf 1080987068958376032) (lf 16107552940) (lf 16107552940)) (node (lf 66526963769431) (lf 7379535393577343860780) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867123) (lf 15570108511) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159239) (lf 927831143100301328) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 7896134284241535614992) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 900819985864589366) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 8707773004689676255240) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564827) (lf 131952334995496) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 900805692213428252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1080983764853276736) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 1044925280483246116) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 134151828045866) (lf 11208351879)) (node (lf 96218878664843) (lf 131954482479168) (lf 96218878664843) (lf 96218878664843)) (node (lf 63228026183699) (lf 5637668904) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194319) (lf 12819005460) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784712) (lf 3408241) (lf 134148203937852) (lf 1224996691971784712)) (node (lf 16308986035) (lf 8855139796094808195088) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357895706) (lf 7896107278036934131756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 8559955857719852957704) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 107212853018652) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 9298239956233342550032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101304993) (lf 900822184887844922) (lf 15101304993) (lf 15101304993)) (node (lf 139105067245805) (lf 101165002326036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319057) (lf 107213927120940) (lf 1319057) (lf 1319057)) (node (lf 48933166964745) (lf 9298059818845317169180) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487820872) (lf 963880277192114248) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 1062939679261392932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907719) (lf 3359055) (lf 11946098738) (lf 9731907719)) (node (lf 59926403964965) (lf 1135017070347386952) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045651) (lf 117653516222504) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200706664) (lf 14966669354) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10134659219) (lf 3506553) (lf 14093582418) (lf 10134659219)) (node (lf 1098979476094877844) (lf 7379472327789397770256) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1810525) (lf 9298122878036193493036) (lf 1810525) (lf 1810525)) (node (lf 66528306077785) (lf 8117315064743311228936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 107212853379100) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 6862963500321660567580) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1116994970223018042) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 6567788577942053109796) (lf 1056863) (lf 1056863))) (node (node (lf 88255274378863047984037892) (lf 900815593925050414) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509461643) (lf 8265123215508996046876) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449976939) (lf 9298167929425630068808) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 8560090982201348735014) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p38280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82a94ec1cf06ce4a6e0b1818ca533120c880529782f2031c0e4489b8f6a150c9488451115622b448989091172226c371819f09414a562cf85f6a5270744462818d10132194404526983ae49a2948c1690e6a114426e528f8e7a0d72946cfc91ea212047e6528b898a12ec6da455b8a7e156a80ac4c5097632327abcf57030a405276ecf23030a3b72944c65d0cb6163a943c38b026e0c92942c8bd11f323ec47c52838a7e074428c8556a5034a046d74edf9e4a061476f52819b6e11446df527f8b7a17ca93ec2a504e149ee2d38295041549e67ba910f08fa441a239c6b908e5331e6638bcd17760d945c8527782da064a93ac7c10c7a1dba939c54b0de60f1425952718a961fcc92786f3096549be0f0815688e7043c239526d8a461454604526b9b720d9c6c152698a7e1ef42ab91c90735499e0b2845109b5490e1d4861d0b1d331e9218cd706ce331a932c57f004608b2931c54703c21f0c2b1435f87120d7a930c1b10376054a92fc1e10ac54976301808f0ade0964468883790ae20da92dc1d90376065a92cc10508e9495e925924ea4ab3f2423c8fcaa4a70b8c017826924a305dc1b0524f80b608b2926c5490a9611ba925c5c50b821e9a924c25d06b90b4e0f682d2a48f11f4797524583b2054a921c36b06e235aa920cbf51afe0d9c6d8523f87560414239523d8e7a0d7a91dc3ab08e548e62d7804f246f179491ac07911af235c3f3c8b70fcd451e3d0879f228d48ce09b832a90cf07c42de82289073219c41c523181820a8a2d9c5b30d420c342b7821f0fbe23421b0c38906c148be1c4873d06c148b60b78198a457187404f8274a45314c4226522783d6023c12a52258cd219942c751a183d64682911c3f108520f62910d10b07c243a290fc7950f161c9a90ec1390961486e2079112a43306c40dd8154a2b30e2435586af06b9232e0f5809504b523060d881bb02b520c68c58118900322dc400480390ae200a40fc57b0afa1d22402c7bd06ce073c0b48383117222ec46089131212230c427880510c247040c6913f0592044c19782fc8fe7171c8ac479b8b3e16f48f142258f361e5c11282b28dc713142ab412d83aa1ee429f8655070e03041a188b9117e244c472880b107224443f988e3242e0a8c06f867b0cfa09342d8804d011e00cc301859304b620d441888b711e61f6c465881f002215bc10f812d0dc606bc3c4815f0e560d8290bc655070e030415052158f5a1cb4315850f0eba484e33d89071212237a908c7b10731483e29f87b90ab148360f5869f068a0b444218256a417166c30181eb011e469c12c9209905a2042903c8410ff548168f187bf0f4d480e1d3854d0a960f62900c7170e3a1e9a8ffc489023147f6159809901ae101a8fdc09504b121064818840a3f347e411e82371f0947e680282331f5547de8fb859d0b36446a8fbcfd10b323f4a0aec58f0d9a19020acc159036605728fac10f08ed0c461c28310a3870e048e151f3874e018406b83d8845707c403382ad045547c618a915885c300bc8b082e1065147be0b8816d080947b642c91eb922620e28f4c9091009479e09c815aa3cb219c43f51e38e721cdc2c751e18c2a19b28efc1f1045545660f89158a3bb18642038403004e1cfc2c751db8b421c6c2f951d98e7614bc3b951d782ca137a8eac6550cf9474e32a820f054547462978774a39f1efc3d387370c32163a8e6c59f0c2219128e5c53f03ae470c2ac91c990c2471e46188c0a38b0e1419891c383ae0e728e0c73502d20d3a0cec3890e8a196c3d3419b833606c40ce51bf8b2e08028dec5b500aa0ef28ddc1df02b546e611981ff236f01dc482c8130fc724143f151b58512080a8d9c04f00f146c63498446a35f036c16047298e7a1e9a392c7290f1a1c928d6c24103fd46ae1419090a353079c14581fca34f079c01d828b040546960f3827b0405468e0ec815691b323cc46c51a1811e096a8cfc7510d9546760738446a3371bdc0a18328a333039c0445197803a0054044487990f2240c4085195829605140e45193890603c408d51918b3a080a8c7c6f7028612c28c6c3a50d3a03c4233518b902e1ffe46d87fea3131c4c38c87a6a30f212448988f4a30b1cec27c517f875245fa8c1c5bd062e018c1165181829a051c0e4517f8c3a027c203517d8e8a0d728b9c58f0cda1aac3d340ff820203fc0e4481da2e620723bbc54d0cd610b23bac7750f161dda8bdc8d30bc9208e09b833b02a51f7e3ef8822a2f32084437c8b710dd45de3c4867d1222219e48988dc8f9f1f3c433517590ce45ce48188d2905b240c4164007800e000c3018258911f04e40e447d98fb2223a46ac5af07751f4e3e988d4908b1f6442248698fa621a28b8c5a3041545be2d185a7222d45b634b85f4841707bc105516b92062072421c84322d323cc41851678b6217928b2c8bf22c723943f9464b827a050401746478c9615cc3235161827e04ec017515f826a04cc017515d8e7605c427c515b8182037a8acc06704590e6e1c0839aa2af025c1538276968f2d3c5a584bf168d4556851840f2139454e0ec813702b545460b681710811453e84e8411214d45361d4914ba18a104486751498f261e448a3c18f032207220ffc1e703fd45163c9878b04c60d828a1c7930f22450602f806303913b5e019803900763b5a89fc1d70731) (ReplayFast.packedGroup 6 0x1d7498184de90132024487531d851641aa98dc16909bd4c660da81c302a94c5e02d91dea59f4b3c2ac53158b7a477a989c7b107354c460b884faa61f06a4986c653083d4c2e03880dea613171c1eb530782ca144c982c72d09bd4c0e43a890ca603030c32980df048219f297fc1a904fa0d4233fc79d096519e633f877d0cf14bf60e792fb8f760e6a97cc7f510c14bde3de839aa5231ef494852f58186107a94bc0c3252d4bce8b180dea5e316842fb52ef91c619f2976c86311d14bae96e855aa5d349e404452e78176037a972c1650e5a4b8e22884dca5c3194c33e52df8ab24b768e388e6a5b721fc3f852d98cb20a8a96bc5bd249d4b5606f92530cf94b4e39684dca5a3070c0ad52cf8eba4b2647788baa58f4b3494bd16501bd4a461cd8861238e156293ec837101949e602b8059039149c63ed880aa4cf16ec92ec59f0be5495e0d788cea4a71fdc4745249878212ca91cc72d120548ce06180dea463238c33d412d871204b290dc1f524a5473e1d491cea42307ac92e48058a0e2012170c38b05c105762d2815ca41707c496451ff83e249c244dc6df113547f61c592328b6707a42d951fb87c248e28eec1f124ad475e1d491fca37300dc8dc51cba54e49e28e2c54124cd46fe01a91fe8dc71ed437151a58b3a467a8c8c3812395456e1c492c6a27f152494b491b8a824a4248cc4112435245e0f8927c922b0e1c9184913871a49223cdc1f10f3524461c0921092130a2c90549078c1647ea481c54123ad23561d088d491f700f48c848f38b3a4692472c1e7237d230e3de91c4916f0ea48ee42cf83da0b3a0fdc1e703f50e761c0839c85430e1c150425783d6095a12dc1eb04b509660f5825887f30e8c1fc48b183a6456a2acc53f0ab10ede1d083b6877b0e841de4313870a0c4a10fc1e9043d086e0f4821a843b07a410e42a3870e0a8a187c385061d0a7e1c3829e8403079c10041fd83ce07f212ac1eb04a9080e0f3820285ab07b416a42d183da0b42432c381227d0e661c08398872f0e041cb439587020e52232c3a508c90ee61d083b887770e841dd43bf87420efa230c3a508c1118e1d2846289b7150426d44df8a82137a20fc545083d13662a084d88ff321943fc486390ca218a41fc865107d1fde43287f6835f230c0d748079186201a443c8c3110d21d646188b08feb230c3fa4857918621d2008c8570021206e42b881a8fd3215c3f447db916e1f6a453c8b7114d1fbe45b87ee912322dc44848e391ca238a442c8e5110920a6472882881fb23ec07e489791f6225a44ec8fb113921ce47d887291df242448348ad921222b244ac909112921f6484887c90a3242442848c9922623223eec9130fb922ae48988aa9133244c44c487f922621fa427c913109d2126489884891b7236c47748a591b6229242ac8db10a9213646d884c90f723cc43d47ed91e61fb2407c903101d1f3648187cc9117240c445478992321e22468c9150f11233e48d8788919b245c3c448c992221e222b7c8cd0add231e464856e901f231c2b7480d91a215ba405c8cf0add06be40681ae8ff3203c0d747dd901606ba07ec7f901f900463ee80108fb71f6c00847d78fae00423eac7d500211f463e880108f9b1f3400851b583ce16648da435387060d4a1a7c383069d0d461c1835089c3150427044dd8a82137224ec543093912862a184a0893f150c24f44a38a86128a20ec545083910862a2842088cf0e9423345578a7e155a2a9c53f0aa5155629f8554a58707cc96152bb8a924aea955c1d725554a3e1c4928ea30b15248c2525f8a8e497a927c1f1249d48762a5921ca48707cc921523d871248f292cc3ab24b147c62e391f0a59b075490751c38f7a470a465c60b119508960698224a3df0ea48f751f58d7247d28d3c59b234d47061c191c0a37b0e848de517d871245f28aec52f22b90ace1c682b2885b1534216426f83e609ba139c1f304e509c60f9827089eb152427a440b8752102a202c3a90809100e1d48402864f0e2c193432b87160caa196c38b065911be1d5846e86c70e241b1435d87120d721adc38906b508b60f8822c845307c4114422f83e208ba13ac1f304e9455e0f9915688ef0eac23b4471875611c2113c1f1044d0f5e1d383d6896b152c25a44b38a9612ca258c54b09610c961c5832486530e2c19442e383ea0b8a13bc1f304ed0f661d383d887ab0e9c1ea43d1874e0f421e9c3a707a5101e1d4840688130ea42044475875611d2256c54b095912be2a584ae8ac7151c2b144fd8a9213f227cc54909f113de2a484f689f7152427d51518752454295bc3a7256d499619f92aca49b0eac926522b83e648aa2c6c58d24c9463e2a5918ea3370e2c8cd518383e2460a965c0ef05a6481c08d52c98fe608b42de83f08457171c11552a5a54a40a2413c8fb104d49c609c927102a9228646188a0909723ec42552c784ba0d6a962c16f03254b0e153809704e54b0640088f0a57f07840ad52bd8c6a18ec2c752bb82f2461295cc05b00ce0fc295bc0670b8e0f6295ac1f50e7a1cdc17152b381a6033c01752b1803615dc10552af8afe008c8ef52ad87161bb409b8328a55714fc3de8556a28b05dc8a252a7a54e11ec2448f6aa5530d9c95152a7a1fe120c7b64473875611ca952d02109123d52951c51924d14a8609c9272a53f07bc020924f0ae2)) (q (ReplayFast.packedGroup 6 0x74203547d84c605dc1ad456781f60b54a3e82028007000c2b381fd102220b4420947e80070b440018845102e07eaa40c4e324b151fe16882cf0ad6003412d547d90822042a3dc0ef022951e600682d4a8ef20644008114a8eb218c4805473973e083c5b354718f6e1c2c4808863073951be3db839c9947328c1078c1699930dd4664546d89c61012a35c5730b061b6aa34c32f05f5519e1b78d62a8cb1f343fd5463a2d60872a2dc57d0aea17daa2cc483233f1a748cf42198432094c4075441857617d2a1fc5af0bc550e6356923a9d3f0d1473d4e739ce6506474f54318b0609da9bcc08f012239eca1c8ea49d3f39cc9bc93e11cae0e241c6838b045215ec113801d04ee16b4023944128b650c413c8ebd28b208bc74f8e8d1d0a39ec1d083e105e20bcc0f68e5f1d923a5c077869f068a518c16a8ea5287e211a405c86f1015518e305927d1195516e75e93e11cae090c1178e9f28b2516c01991faa8b70cbc0e281b70e02516c764543187160e34a18838b071a089ca30c0130415517e1c4838b071a5056138941504dd5166a2c8ebca8bb0a4c99e545b85ee054aa2cd3e1038a06dc2ca8ec905ee0bcc0a95379a6f2515e75e85971cd151562bd8640a8a716b411454518606513417d5379a6f239caa27c5a50db6160c320544d87120e2ca25c10305c551261988d54a88f16943b586daa88b138c23754438f9a1fac05c5379845e0e3474f8ebd1cd216bc9f08e57009e0f8412080370402206440987e70fa601dc9bc85e28bc34d442f0543f90de50fc203544187120e2c1c68227003e0b8c2be8228a87f105c1dd5425809e5092a1ec04f28771f8403c543987120e34a1bc61d013e09daa1ad42503fd50ce3f38078a86315c4114542fa6a2178aa16c603101d50ae2bd8406a85303bca0492c1237d50262ca9408a84f1f6443653538b2e4d4c4725425920a01e2a11c367252150863de85032321507e48281fea83b21a43e854098d3e5022a0dc495076d08be1c5838d0b8e019c117541987160e3443354178bde1c7aa0ac57b003a08baa09c697088550460928534a81f108c8bf540d8b5e0edaa05c05d07ad36061b383751b01502637f84890d91501e35686daa80b043c35c82e2a8071844320400591b218ca001c003000a096c42182d4a80316a410553ff84e209bc9fec573002a082a9fdc125198d4cf61c4838d26794fe61a2860323414fde3f68814a7eb0f842d7804f0779462e01e8119231608029f9c6a701f611929f8c2030d92236c40b53ef900204629f6c69f0d914fae07382bca7d31a5c15f537981b64de29f3c69705894f963569258a7c707140db8154a7c30e2c1c693df80b6089a9eec6550cf54f6e1c1872f11914f6623684b4a24f0eac5228a4f14a6292422883f50a12449a9abc6b726ad1d76397875ca7af078409c85630f1a12ca9eac6df09821c1a9cac7cd0ff604629adc5cb272a0fc244fc0c526b5226609c8154910b030c44f8899110a22e4210877d27854f4e03c890504014f460bd874709f14b263d792c8a79f1f1c39140c7818e032401753cd82da05ac041807f005d4be697c839ca797058c397834ea7931ebc2828558a78f07742b153c58f7a4f0e0ea855aa7831b940988312a77f147c64453bd8ca619ea89ec6e10625430686090bd0e0644f2860c6ff0e0a43029ddc5d7192d34069dd8d010a0e2e4a9ddc5050a3e2e2a650c5d719414b862ec92e0a773050c25a53b78e5a4b3a9dac16b032543de48c90f6a767043408481c8a76310b422153af87de17e29d6c51b0a3a14545fb53ab871205bc0e4539782de0d829b4c131272d2146428885aa5ef075c97b531b8e6a4c6a9a1c16f247948b629881dd245948c6293862b0f5a07449a19231259d17ee46493688bf317e42b885faa6c307343dc851926c14ea60b79374a74f09741b053a5809a087a9d1c79709f14e860e89342825b4d04096539f910a22fa9cec14309654e6e09c84b2a593155c964875a9a4f030c0608d26a59f1ebc967539987560ea427b53978dca0c423fcc7f911114e5603580dea46322fc3c19230a72704e4924485386a2137c43a8852a723200441a538f84b601343ed8834a71b1d149c5c26506c14d661c49358a71300fc93c802ea70f170c1eb429fa3d60a7a9c2c13702ad4e0e0bd835ea703238c33c537f83b206629bec8ad11754dee4038860a6f319bc16246b38d661be29bbc5a30bed4dd612e922ea6e719548e988390cf54dc60b5816d005d4dbe356923ea6db072418e82b2a6d722b4440536991ba19ea9b3c16f245d4d963c687950ee54d8e13b8296a6c34d04966535f8dde1e9a9aec3f526b7196420f53598e820d7c9abc6b30f4d4d5632c82a0a6a717949a8c7d310254d3e43091c70ab54d3630d8276a6971d141b053498f2a12c29a3c73b0a561dca9a2c6210ee54c4e1ba9312a687147c3d78558a68322fc4719163117247ac060865523aa245411d80dea67f0dd4995533d8c2609c2447c54b111d4cee3d8933987361d7499bc8ef10b50476091811d005d4a460eb9290a5d74bac33d53238f764c8a99ad1650ab54cce39a83f509bd4cc6130861ea65f4584195532d818a1082995c1cf0a3e4a42994c74709f94c9e25e83af0dca04c42515325826e0ca297ac65325e94c8e97e9321a5da19ea98fc62b0f5a149c0b2872d07ea) (q (ReplayFast.packedGroup 6 0xe64aadd4750e1d556637086e2aa97325caa58c64aaaf04dc8dd5555904221bc8de5553862e08b2aa8cfcb1dd20f7c7e2554f83ae552a9e0c85d10964f02aa6cc1d2a9a306aa9fc7b32a7d55361d78c20a5570f848774865a5564724432554b8f7a4d3c4325549a76611daaa3c4c929e353c42ad55458dc21c3aaa1c2e703250fb61f6805d29595506032921aaa7f1b84a9ec6750e1e54ee47c88e0aa730fd46115537917e238c33a553588223f1aa32d465023554ce0ed8192aa63309c3188c9eaa5f01741ea552d98d20ddc5b4542f81de50baa95cc2b16c20dd460c5529a3be547e00e827280e700dc03945678d4e159a418c03b10614846142921085c3162417054598dde547a9bec50126f91b8e3d586e2a7c31664a2c53b78a0a4eda44dc4bf113547769f091dca3af0e348eb55158b6e5452769c5971da51ca61c48728a32700e48c953f985064fe29aec0c526b94cce0b49332a5cb143497251c58a1a47128e9c38723a5548e14295229cbb00dc72e53a584764e929ecc6ef27b14f2e1b793caa627073c989552783c2479a483c1eb120d23ee0f388fa90cb1ef44325525808245c28aec54922b9548e047860304b154862718408aa3f162c2c4864b005e0f1c259539d8dee4e72a8ec5b70b721e9a371c4c50dc5546e12e94b8aa3315649cf8420aa2f01941e955158c1a167c2c755138b7e0f52a88c7a50f3a152c0a084b3283f01840e4421d8b620872749ce73046a08c474940738466507c0395141a4964504116550d8a9a03340e4440da196103486254ff8cc6163a8c8c7bd232153f631687ad0cf553b60618653084153ae04e84eb081153a63df871ea9cb194ca6b54cd8682055a9fdc47d09124fec766537d896e246c9be8554a97707549e4542f8d3e0b4a9f9c49527e550b663f84bf19054fee9268eaea7a752ec5f8520383ce23ec9048906a37350bc10051ada8ee080a76ac33b249d3b4e12082009d9f45ac3f04e9d8fd221c274dc04d27a53a561ee8eb69d0318ac3624e7f83d6164ca1647998f3253147318ec11d8e164c3cc94e50a921534a668eb71d0239fca808eaf03d60a1430183a5118e48444348299080a100c00e857b24063a8c1ee8495237a477c73b46238c46177a740d4cd1d023aba745c04d23713a06353869d1d120bbc7664e67850e53e248bc17f0a691e66a7e94e9122e399c3cc84111d5139e61a294ae9ce316c4026823b04391e663cc8ed09cbb165c8d6479981220e8ca668ed31d821e6417882e71ce23a2c0f3803b29f203ec40887cd1cf2053c72e4e798a961534027804d1d9e4adc73c4799a99a3b4c76081c70f3e3a543cc82f705de3a7473883291d16079c2cb803b29f203ec353856710221f341a28841008e3a04169830729fe39e23ccc7990f22151c2a4876f024a14da733c91729d23b043cc879103821e7c13c8e671d3a0a1c73882f705e23b5474a87210e020bac1af93fa9ccf0a34145891729d253f473387990f22151c2a482f729d9245ea74891729d63a6a48bd4fd29d2245ca758e6caa170c1c73b54eb808649ea48bd4cd0a8e1524a758ec10b2e079ca8587910f3e3aa475795011d120e8c07d86a729f22044420880f05aa17f430583431cfe0a4448b8e77046a5432a85cec123ea0bbca858295052239b40f3859729f220447548ecd1d5e540473f83a30d3a182c407550baa160bac736550baa163b02a86c71f2a19543e0eb87bd073a4724955550d8a9630842a38c25185212fc75b550baa1608fc1738e90aa173aa42a48c230a9a0fd460e55098f9a117c40754e9a9d253f2a83c1930a6d54165ee85071bf91fe63fc841eaa07030c0ea9335a66a037aa80c54b0a9a16c42d78e77256e3a8aa7fc2a5044d135ea668eae89ab135c26a9256a9fb3aec2078ea89d3739b41438e9aa9f74b7433d54f98b2e53de01d8202a9eb23e446654f380aa16d41dd54f1a50a1c3aa77c57304e953b63b78532a9d71dac29954e98a8e06e40e085492995539e2c18476a9cb15242a6840b813e187420554e38936126420d841924ad47d62a5854923e9538696086caa6ab03149aa54df83a253542ac54dd838e06e40aa54db8f76194c0e994d9a9a20e72a6bc7b9259a535696e867ca9a71eec1cb54d1a5de217a99bd3370eb5533ea0f807ca99b152c2a494c8a49b1ab492654cb832614d2a64c10508e147d61d591f4a98f010493d54c58a921534a61c6110805530602e83d2a97f1f0c29893c6a97b021c16354bb97ee14145f754b98e8e05ec1b053398f621cb499c530980ce4c22371c53f0a2e1b0c37192850e1552de3e287268e531f04394520781de1a7c08c920705a952d638282390bc952ce9d9923aa963015410e4f0d84fa3c32a57c2d51086524aa56c5bb07a9509ea138460a9570a1c1015193830a464aa54c73b09e9529e3098644a94b1a4c32254a38c22101aa50c6c50c56177aa4fc6ff0bbd5276139857b23bd4d4630e840881f34d440ff408d874a03e404687cca93714cc0b8853ca93305c427e549783b2064aa4ac5af07c2013c1dd53ef81e24fbaa2cd459030a23c44009192a927180c14291a0a74b16c49d254918b5e0f842f2548fa84e118aa46c62b1bc920c641891a6a917224c4018118a91304e425754878f2a1e34a42c6d90edd520e04e809f06c14ee637b93b8a8ff15cc2b8842307aa) (ReplayFast.packedGroup 6 0x1dbca42969ead431e5c3c78772ad3f1b44a7f569d8866575ab3ec7b929a953463dd94d125f947866b3836b19a52ede8f396332bae056c0ac8135024e488cb2d85b723c12ea65db8ba906e20d9cb4e9190976f2edc0eb91912cfa0ccc5be569d866632bab4dc1272cb532feb4d837106ce32fab4dcb8306ca2ecab49c7970a6a230427e48d197961ecc468567d8f725a4a828c28b1f7d3f06828827d1f812346326967d172e2ec45e388d117895a663d287a32d2f4ecc23856958dbe5572662ccc5171e0d945dc56938c5e4baab48c5d70cf957163ce85bf2b8a5882b47cdcb0c5e335aaf8c7970f3a57c2b46c7bb0739361660383671b095a2e36a82fa861f1b8418756898f7619eab43d58725bb4b7433c5685a69e470ab41c1f529fd5a0666a80b7179559fe3dc92eaacfb25c4a7f8bc0a39314745e5512d8ee20bd40cd4ac183ae2ace3de855b23924bda553c58b08de2b045538a95130e2acc25d850d08a244b2b3dcba9176f2edc1b28b8cacf31eec33b56778f1e1e7436a8720aceb1b5439156738f7619dcb38d2ed25f533161b8836719892ea61b8836719852e965d28501175159be0be81c8abb34a3caec923cacdb0e9c1f8566bacd60da41ba8bb6acd736241b38c0aacd309749cb53038a1e4c0ab33c72d02ca144c26e5665aafe0b8ab31c6691b1e1b44b24566190fa22ea6c7c7970f1e1dbca4286d124492eee6c7836906ea2eea6c7cc1106ce363ab2fcacf165559763c785630a565962b2dc1bb038602848af56598c2a109420156258f4a1e8c30b82772c4a025c0e453338d86131428b92c8923343dc48c841321f54c0e3d8836926664c0c3ae565780aa087a567cacf15a20dbc58856558c561d72b29c5bf0cd959463688300a7071e5c3c786d10ee24e0c29a56378f6e58da717c5270a22148c7174acf86d20dd4567564f8c1a1902b26c505178d592e0eb855aac931834b23c63f0b1d59164778756a9e31ed436f84bf29e1590e08784748edb14ac3b65245824a4912b20c125060558fe37083332ab955ee02a957aac7b1ebca8c563b83aa558a8b9c61722e50f361e68068ac7304840c956378f563722aa1c16f2a860d7a16dc6d105b60beaabfc7a50f46041cabf55e38f2e1e3caf1562581365892b1ac03d1ed958ce2c085870cd958c65e48d6706de3722b17c369176558b631593b6ac571ed43db8dc491a30e1c468555d8f6e5572064c0c900d158a6027804d2055300628e85031801589e86683e31e3d589630b8276ac47141c28c8de0ac4316fc1e8561f83c6158ab09c5712c2558766e68bcb06de35a2b0ccbcf0a0e370a7eacfd51dd60f847ee5617a1b63eecae68f2291a31b7c4685601ac32585cb0084bf14e55866b0c8ac2ac031324b0b55ffabfe580426084bb1b25488e911961b8b7e0fc2b0ccaad097a29f2b0bcaa9098229e2b0ac4c9097e3652b09c5730cd9575e2bf95d6ac231854203560f8f6e583637088d0ac17004c00a80d8ac1301841ea55858dbe0ebcac284a2ac0f326425e8c90ac0b026c0e45603a5ba561ab00cd9b097236c2affcdb91b2a131c6d455fda73657f472384bd1c0157f626484bf1bdd579e8af95e7005d470616491c0abf71c0489a55f9803a0f52afbc12b065957d6a9d870cabe7185c13855f18da21aeaaf7c9d713aa163aaf6c88710c14e7e1d7939f0ab557ae2db85f4a73f4e7c99655e980420f52af3c11f02a556ee19d95ba88d311a435d55e5a97214d2488c1cf06ea2444a3a95c8abc714c43b955e18afa160c33648d18a8a4ccc39a88d0abbf0eac1d393b913c55776234915ca7070b7c9c155db86520c9c09f91deabb305dc13948098a4a2022aebc5850cd957560f881f5064d574e3cb878f0edd234645688d0aba316dc2f955cf8c1a1912ae6c037236e3972a7fc66729fd572e16f835eab931eac361870aab8f0bcc3b755c5896212b40a083d4ab8707d41d586b90b1d27a64f389e90b1d570616d8328ab7f0cccaa255bd826e0cfc8dd55bb85b64c92adcc73502d21372adbd5b71a0a12f467e55b78992130467d477b8ef6130425c8cf68ef733c42638cfc8e23175c2ee8c268e1b1c443bd870cab6b131c6d655b382e211d2ad6c7af2b5956c6361875aab5f074456855ad8a36154aac9c4b32b2612b2ad5d3332b534dac9ae55a78e5a0594404c75b10120632ad2c37517190f9e2ee83e6a62314bc98855a38f6a156aad0c0b11705567e16b919aab3b050c196559b82621282accc78f0f3a1c7a949d2930ab154fe2eb953eab2f5554a5855958f5e145c2ab48658a3e0dd4432553d8f6654f2ac9c13d08e9564616b923cab1f06ec196558d89f613d40ba923aaa6f175c0eb9536ab171ee42ad55898a1236f2ac3c7b90aa532ee5be8375197556160d68420a4434884797558387c23f12a9bc4c90f7254dc2ad55818a3633e2a67c037299d55fe08581c8aafb3d2c2088f3caaf716d41df557982f605cc23a5577806e39741f0804f236d55d60a1832aa8c7518c4084815898e1b0c3884005800a2052a58c5b5296155ce4248312aae30dd4488556f87ea40ba42dc8ad10b555b69d98474aad73cd4ab4d0ef07be4432ab3c03d03fd52163cb878f2909351619a8d44989331941998c48aacb018c11655638f6a551aab0c17b06c5557e03391deaaa7018caa9481d8b6239c440e85e2aabb)))) (q (q (ReplayFast.packedGroup 6 0x5ad47a491f91dea3ba27a4cf4923fa18bcb67cc1918520ccc60a56b5a36e5ad477094852ba15ad63cb878f2d3613fc3b94ef58462242477a4f1b8cee3c6caa5c1ef2562363c15f4ff78b46574278dcf1b1f1b0aa415f4f1b9a0619dcb5882bf1f1a3bc4781c997132a363a778cf031f625ad47784f039e365ad41188f029e373c6c119900a9f1b340c33b82bf0cd20a64b5883db01b63c34af996b51f1a3e3c019804d00ee1f848b5954b29620fa47eb4f8dabe65ad41ed8ff707d246dc7c686d90be53fde1ed8ff6ad6b08f411b8f8eabe73ec413e90469a0719dcaf986770f2e1e3cb7686772b8e5bc4b75843d2d4213fc197879d2d6a5bccb6796b11a055a3e7a18efd046a3baa681cd03057e0a64b6e8eef0bb25a3c8c88d04ad9f19dcae396eb2de25ac415f82992d9d5bce77196b12c855bc6b75843d0cee5bbeb5084ff065e5a6eb77969aadd30a2cb7456ef8c5e31948c88c96add75bac33b95c70f2e1e3cb7696c2add719dcb7595f3855257cab75c6770f2e1e3cb7596ed8b6e476c3b756eb8cee0cbcb5084ff2b8e5ac421e83db01b65a6c7868ff79fa25b9413e8ff6ab8f1e5c3c795c6abe71e5c3c795f2add30a141468f94adbb2424b6e56cf9fea24247e7823b1f09590e1428ff4abe7185caf996432bb15b0e33b96b11e314c7698e82851f355a6e60c919118493b8e142828b1dc559ee835827d1fbd552e7f28e711f1d3c6678c903b1fca08cc7a54f199e323bc411a8f029e33090478c46778f1e183433b954b03c65974b0f95cf086e1dac2b885770af2169c336830305525a6c8dd56538852110aa88cf13200608ec84a46778f3a19dcb6696b50f1e552c0f1961f2b9e10dcb3d852b0ae215d4a8895932ca65ab691095510ef60a1cb135653aa96573c33b84370ae2183433682a92d6259eca5f96cd0c421e5c32696ad2ca632fab56d6d92d9d552e33b954aa25b1e5c3c7912cad0316fc214866cacf718342d38644a3c359ec8f0566585d20bd490c923caca74a3c1b082e72431585eb1390c8aaff318c5b983711849552e15f866b0885550662d8c1b06e22daaa9fd12f25f553a65b28b772a7e2dd2945cdc7066a350a7d3cc63188e0ccc64c4eff83ae3bfa7a4d1fd2d853bfe0e88b68998b3bfcaa54ba98bba176c71b46778f2e1e3c21e84332b9e15d42bb86d92c26167c2d380cb01d25ac415487710cee0bec7a483f10f3a0cacaba96528cef1e5c3c795cf0db21dc4219961305525ac4074879d0b3e53a406582990b4e15e42bb8591087a0f6c30686210f4a1e8c197954105ce03fc947833b028e049c0e494eb024a13fc06d87a50c9a1e7429a84e7227e12c40178047175255fc66396170cee3f8c66285d91e6519de7d390090cee33040e7928aac2f5b0480a919118bd55feb6c8f1f04023ed25d4d57f198e5a043d98ba90cf6580c8f0557fadb23ffcb0b55418f2e573c36c84332c2603a42cf83f10196169c2bb8575008a0c04abf81550676550233bccc50f66176433b88e711d2471c43185592d1a334ab29c065244544be9769688a06711f4243912e99ab122476d4cc5998a3352660cccf170e0d9c6604fff9f7609f48254fa79fea40247ff8033011e02e43f5882d120e489c1a28fa69fff00ecb5682411ffe40ccaf2c3450acd4aee95d94a29dff3bfcb3f8b729e9359949b395e49dff59fc9918c629ddb3bfc77682351e9152ce3d287a32965403611e823320193e4611b8f909f1b3e342ce827d20bd3f8e7f182811dc540261408ff49fdf01549384fe384fa5b727c5cfe304763e2a7c6c2012d5a013c13e8fee9e333e3c11d8fe49e030cdc19a8cb09def0fc421996529dcb0c0c18a8300920b00dc03a890504053b867c68ef71dde3b8411c8ee49def3bdc11f82311e013bde77b8f189f1b40241218237047a3e32804d0091f0208ec7d75009848208cc80456e7938a267419989a4adcb165c2cd9116adc717048ef4ef7846a3bdab70c5b1046a4d4ab37c7a50f46007c032966ead5b08ccb565681998a5a02b6fcfcf1f0a08ec77456dd9e1608d477a56db8d3a1b2ab6cd6d91e4a3b9c11a8ef8adb35b647df823b1f055b661198241202d5b5e36a85f6adab13042638a8eada70bd40aa56d1ac1a5b3e62d8c7526462daab66c5b72d97167c2fa56c99376268ca9b89bead8f12ec6f64073809a01ca803cf171f5a08cc80356c58f2e1e3c3b794850da24a22954d2a918995b0e6248c9cad83318c5b9836718a526be4d789bb138613144d789bb13462574954899e9a0733548c88d02ad7f36648c88dfaac0f581c26084c919195af663b901518d9583663a862f183531c663b8c3318b631ac6268c4118e21edc1c3960cad7700ac0fa928f02f95ae680390b504763c5ab5bcc47193254fc64b56b58daa53a2946d10b251a090411a8efcad6731dc63684c518e554461e895132b8a5aa42739510ad630ab415f4ff59fea08ec1208f7c9feb3e7c1198ff4ad5f083c812506d84fa41b2786cf0d1de13fde7d08ff72d5b0134100531d84fe4c728dbc78f0f3a59d2100c037236e080254fcfd120ba09ec8674a95a2be056a546ca9f152a12fc54656aba21a446c23d9104ad53544cae2801f08e9590e174876e8d731ae4b2156a7807a3b6a8f0d1e117915a96820827f1f555a8e36c85aa997f32fc5df8ccb06d6357ab4fc7970f1e) (q (ReplayFast.packedGroup 6 0x356e3de8c669a27016cb714c718a2214747144c57813a13bc0be41a381ce068a628c28705023e5a621c18517392ede6898d1706ce2e6a5d9d00f1f6a08d48664baba23208d48144b9d9ea23d5411a8f7091a3169c10541a38d12068a2e0d31d2cf509feb218f1883471e3c326879d04fe068c0f182b5086e584caf096332bae23442e0843d2cba587c8db94bf2bd613fc29596a92b2647f40ac91bb024e457cb2d8263051e3b845db49a78666310a2e0c5c12c9242aa468c27f0346078c15a84372bc2584c3cb878f0c9a1e74197843d06820cecaf58f8b2cba587c66284ff0a565aa49cd8b9d0c421dbcae382f52cca2edcb6c88d11756269caff8367176617742ed8d8a976731442ec8d7491a35784b5496132bae19344688bb3244232745fa84b917f92ece1c08ba317a22f745eb960f17652ede63892212c4e57fc5db836718ae131c6274bb7993a2dda5cecbb7173a356c91095ff1802376472384b91c6d376626384c11c45356e6288c012bfe34fc6cd86e11a431764a9e4c519c0235346ec8d211bde37946fa820f097655ba5cecc51244257fc64e8bad173a30341c087bb1e0606849b94c9d898e13045f64c5197462f4c5ee8bdb17aa1b842ec84bb2a792ede5db8c51244257fc0e78f03193a13046474c5198b631d4600c1cf1e052ede5b58b7716e21304a748b6a97573b744d3823b1ead269eb6c8edf030a3d4c1198f5891a323445e647a382ca058c62841a384fe1e5c3c789a7056a068ca42876f0daa57443d181590f3a0bdc1778ee1264a44ba553d28b151b0cc419b8d5a8f4709fc0d187970f1e1dbc3b986d103be0ad4ae382f5052e3314b32921911320394a1b94b309fa14d22a8c17b0a69068e13f82b5134e1e943cb87a30f1e18340d1855108665a7433695e12c66545414a924b1dc115460d1827f0c7e0ad44d396cd052a110c77092af22e5068e13f863f0c42077c15a89a70f3a0cbc1a0833b2ba23e2c2a8829505225b64b29844301ca4e6c21281a309fe33145468aa71756365c6da84c11b8d2eae3268535297230040e78ba597e22f642638c08954f19343ce91912bfa3614b0a81d117992a3613f89a703be0ad4310863f06820cecae88f8b0aa20a54b29844301ca1e749cd8425034613fc197864d24425afc81c8bab1b2d068e3cb878f0c9a1dc48968eed0da20bd4a59958d03465804a7f8a8d154e131493641a39dda488494681a31bc5154613f863f0682574477a41a3976e06840d1855103ae07448e48ba526e62e5a5d5cf030f7619ec0e788e118122eac47c85d92b7d40e63dc94fb2b0d3e2e15a912e9ddb3bb47c58241046640e2855c7970f1e1dbc3689485056a5b8c8978063215545ce335879d03e25b8c89794ff00c65702897c5c1045142ae3d287a30f1e1e74aea8329065653fc17685c122e60a5a7c6d0031e2608cc7d44f4997560d9c69d4f1b8c1649f44834d858f724b7c33d4c019e0636125dbd67f1801269e4d387970f1e2edc3b795c71b1f0bdc0ac4bb7934e0a5413f49af987a0d9c5b249a784fe036c3cb878f0f3a26bc4d394850ede1dcc14b86d509fe185c15a95d1176e05641779681264a4e6c6c78f491def316c63b83331881363eb4d96071b1d2ede13f89a7290a1e5c3c7876f0daa574415a82970c2e3bda4d3c9af04fe1934310860d0c7e2edcb6696771e36110c33384251f1a1b442c789a72d92270a7c6c7970f1e0becb2087712b865a4a5dbc9af086609fc0ef8291056a2eda781d12f2d19363e85a8fad1e2e080485549af84fe1e5c3c7832f1e0626bc3b9829709fe07cc6c7969f08853d26b0392209b1f26948c889bc935f0d0413f8f030886594c148863f065e0cec4d78cc5824a363a4d7c64d0c423c6c4d7928f27065a0a4d7c64d1e361e5c3c78cc509fe1dc436889af29fd3c6e4d589c513822694a9b89bc998b19343ce969b198a4e6cb034cc5998a3bfcb5b4f0384fe1e5c3c78f030b6e476c3b7860d056a10cc3364f0384fe1e5c3c78f03290a1dbc14b86d103e6185c15a969d2c36163a781c27f1deb0ad4306968107e1363e90c9532998b3314b60967f2a1e319233bcb6f06ce313a13fc6772a9609fa681c5b70b4617d213fcd0304fe46dc2fc8d8f057e19dc781827f2cee3e34b58879d1dea3d24b524ef59a065b0c32686772bc63c6c7c68f0d2cf60f8c88b4d8f84fe340c2fc96b11dc109fe33b87970f1e59bc68185f92a7219dcb50827f2d620afc7c680e901ca0a6433286690cd65b0caf1852b1b1e5b44b518ef52aa15b46b6e89091fe9590eb218ee29b1f340c2fc86772de627544eb8d8ead870afc3358d0308855836665919119c109fe68185f92a7219dcb5082bf1f1a03a433596ef0a565974b06827f184e30a46118c1d0bae0fd487c427f9dc64c741f1905b04fe3f3ab4dcc5b232231caa9cc6770f2e1e3ca9c966f8daa1dbaa9cc6771a0617e4b6182bf1f1a03a407286650cd219acb5084432bc65974295966f1e1a3cfca9c8c1cacdf193478d85f92ad25a8c77ad5c51dea570c9474f1baa825b4277ad513003a59ba100c59707c2013c1004d038f3a340c78d8ef52d625a6c8db8ff71e925bac79982391df55bae121823720495a6e68196b10cee3bd4b5084ff1e3610f48db969b1fee5ad678a90a50476401277acf1b1a0619dc3ce843d236e5ac415f8f8d0532) (ReplayFast.packedGroup 6 0x495a616cd111d0a39cc5ca8e8d060e0e241c59395187a30fc6868c14972b344474282f11cbe03bc1798ec90d3e2e5474b89f9036e06fc0c98185185a0d1473d945d185f5d047614c2d9ce60e241c59472972b34447428295051e3a7c76194af1cf527e661689f905ca3a124fcc38d13f2395c9f58c2d1d2e0bc472f8389036e06fc1c68e9f172927e661682f11cbe03bc73981e907120e3402680352e8627e4617823b1d7a4de43ed883527d209e414792271cf55d0e739838d1d3e0afc34b8ebd047630c46098d0d86ca3a5a616ce7307160e347468d0d1a223a141838e9f185a4e5673982370472395ca928ebc9d3f0a3c74f8e969a2339cc1c4838b280a0bb41758eab26f23b2472f83a501e2120c01c8d111cae531c76197431d2d34460f4804d27293436746838907160e346868d11066230baba1c3890716501417682eb1d563b249f08e5eae830e2491584111d492e560c9818517295c261c4838b280a0bbca268eab1d921a6c23d9708ae7f44347b9847d220955ce19d9372aa8f13243da85dd066a083caa2954711ea067cab9571fac8e1dba169c6d52e3d087e2d8830704721794469916b1082087c00582d2ae7b010c8b84fef83d23fbab9dc59f0d1a190a233c4830d3a119aa31d46303fd4b2628f81d12591065e0b881dd0a5a065ab9cc38d0cd21e9ab9bc1db03315c960bc9724ae6b0264203573382725cc60ec8154ae5f0bb41af572d8b4a1902488c33312215cae0bd874706bd49263759248ae5351d438457278b421b6ab88c3a90b4a5c42a46d48d1bd15c960ba802eae473ad4242847b1d72138c756572186820562b8fc7bf06821c8a9bdd37b07315a0eb41858eae3b18ac99d571bab761e9ab8cc1bd09f95c5e39d84fca65305ec99457158e7e1d0c2c757138c563b12b88c6110b1d5c3e34187a6812b15142a080950c160fe2b86c57b0c895c2e375871eae131c0c9f8570789c6009423a57058a82150c34e8460ae072294436540d8a8a150ca065701820a00ba0b3c04f0771024e416809304b6059c3e656ff8d4e0b4ab7ec4e708ea11c4377939aadf701fc8dd4077806601dab7bc8112ded5be643887cf10365bde4698e5d0c5e50fab7ac7c724bd20f6062883c9e3707ac78d56f38082016c04456f187161bb43d35351813e4d4279ec0671e7956862f585e70b1d560e3758720a0a7414c82d83e11e0d482605995a09dd33ba4ac18fce9e7b171c1ea4eef9dde3cf4785859d0076241c9048202addf1bcc25956ed8af615cc2fb53f18b3a4fc2b75c6b50d621e9ab71c6ef0f4e1ad425a56dd8b7a08b2355c6ab0d521e9a985c72d0a161d5a094c1d326150486090812925655b5e0e9836507354b6606292d8ad0b1ef40eb9684ada31ba4373858eac8f18e4b2356cd8a5a497a95ec7c5257a1b9c3668720a5f3074c97c56c9826e07843769265067e055c17793cead8f074c06187bb0ca64b52b61c3410bf15afe19f91fcad7b13fc8c856b78bde52da97cd2f901bd5a7e2f4969ead631ee49e156a987fa10b2b4fc5ed23c55a761f595d6ad271ecc9e188bd117e23e447187072d231e1c33e5683804e1022b3ed195279a161c8a8407d894e01941eb407b8dd612ca000c07d000201eab3dcccb066e3392ae3d5c718d959de1e896212cdf170c3d3566daa3a17c2b32d219032956162609584aca71f1c2b1564983e20acab1bd22b056558ce0e9953eabeb175cafa9612ac6301841e9562b83a60e6ab0dc125033520e632a867b10720a8ab09c7b32d2120f632c889f107a0a8aac2c6530f66175c33e88e111ce22744439584abd31604af4560f89722a82b03c6532a7d275e329932093ab27544eb802eac031abc17155fd8ae215ec3214f9f9f3e0a0c7df55e3837a065aaebc05d0111571e64385d71909556eaad839c818f06d40de95332c7204a406355c18c32100a9a7c7b703ae470c264934eab7717ac2f391e2ab1b4d5444f883d910e20f2990c7bb26420e5aac3c59f0af6183c90085f2a9bf1ee4a6f557587ea194c3d6862b0a1e1cb433a88e710ea221c26f956f8352107aaafc0f101de41f25b3c36916cd552e212917ea0db0e9c836553d989a2dac1b38c5a9ac32f046b0836f1b4d54ee5b48c6906de312a607c369181d54e6b359630aa6f1ee43d78dccaa27176c33c5509990e12e464854fb83be04949e68192a9d354ec38353e180724f8244dc501113549461319250a9c718848fb54b38f6a58daa42c7b32c554f6637895c0a65b19649964ed3806e3b4a8d4c59b23514e0e37895baa6231cec98853738dee55d29b6c5c72abd4c7609e93d889ab150426a52df874a5422945c54529c51fe62a287f8a24f0ea48935223870e4dca7c5c38d26d93d66b3692228b6f1e5c3c785b722e64a2c3b74df19eb23e2c6fe84b71be13556aff8a8d06620cdc2618d54a51b19ac32f82bea5171b64b6b4ef7acfa562a6a7cef71a9e0cd419b8d3ea4fb581cb5e4d4f9a9e0cc46cd51c98852544a8b9c6812d9944b6896823f04723e22896cfdd046240da855d02104623f2a836c5bf0b1d40e625384769f835ba47e04f8b9eb21314b634f599bc6379c25f8dde996b32d41078ca89eaf0924413885c9eab2aac55c845115393bd630a84029dbf41b47f24edd868a481a71bc05d2a25388e0a481c89beb587c221466d8b6e19b26c5c3c12739))) (q (ReplayFast.packedGroup 6 0x420483f855f0aba000c744841120f6138c27484eb0a5a41f42b68423084e4fa22b6ce89000641f483f92f120f2015424a9425038612bc2b68f0f00660f7c8de8bd510e202c43f48074a84b41fc83e8e8900064bc49f4d079236712540e480031d1246540a38f0f20e200cc1ef8237237a3a7674e91b2a5e35474b3b94ad2c1205040e44def9ff6000c74484132102104483d8def09a6138c274907d25e21b148c490870d3a41fc23d9413082e108c83c85b500aa1254a1383bea5e31a1421284429bdf07a42099081082241ec9a88533207a180c6f792f10d2a1d9c2219087082e108c2cc90790b6a01549f4907d290217c62be85750be14fa683c83a10d3a4fa2978cdef082241ec9a8903d0c06104c84085332cb207a40018e890c4641f41d292f10f4e1d84ae09087082e108c2cc869d20f216d402a93e9a0fe231c24a8869077d4bc631087950b724bc43b74def8826420429986210f7e37bc3ca87130edd37be208907b0826420474480032cb214cc3df862320fa0e949a8903d0c06023c142853502fe07a41d487a70c321d84ae08409210e108c21380270b321a7483c93e90b6a113440780db2cfa1fac78780330171188eb75948088cb420c0018e8908264204208907b03e216f4232907d09c65204b2c85752dd61ac434a855d0be2473c2994465882241ec20990811d12000c84186231bde1192956c4e92b813a06275818f0a6937be2de916d28ae11ec83f46c58d2e17e2232c44f0b7a45b4787846528ad188e2de86230d8a15cca7546c580b600fc98b808901964652311c14f25ae4ab42fb456d81ce1a5c2234465a0fa1a742cc907f082241ec2b985a328fe3e9483c8495009e0f7c2b6846511d608cc11e8ffb20e2460c34b84af0bf237bc37d8e808adb1f3c44583b908c2105c269840288cb00eca1291a8801f12542d783a10dfe11ec34e8465001e002c1de886d0f9e21a446d88d3118e188c362456980260054a1583d488cb1a742d78599092a1bfc232888d11161f4c47594a0822f03c41d28039009e0f7c24a94770ada15a41de887110061fa40088117014601d2a3bc0f10072013c24a84651126200c3f48117016201d2a39c6ad28bb138c23a54578b42421aa26c6ed2d7d4fde28c9190a7d70b5c93252fd86ce4bf29f4c7bf0d0a5c6a9cad62724414de61209576a6bf03ac23a533d8b3e4b763458640a4af160c23a52278a964d7a8c9d35705c542c62ba86409d930aac8ef4ec389560f6275ec59d29553ace01f97009d571ecc42e885f11f2238cb48870e9d4b06ec1af48958aae124444a88ba9d3f1e041a74e978e82572a746c7ad2ca93a1611482270af6547a73dd2dd259939a60dd81929cbf1a4c3234e57a3ca4d7272ac0d72dd655b269cc26f012e5812688c73b0ee5343619b91c2995f1b543924ca38dda1c9a617c655185b1ee4a6a96b0972b11448584a9f81f65bfa4fcc6110811233e2c385790c9121160f981ef052d1fbe35c93e505f51d3631693388c13165c85246058076080c9fb80b886ff167c32083798af615cc2f9430d8afe15dc2f9430b8b0215e42f943098b0e15e432042d98b0a15dc32042d1824a54ca167c1f32c9109ee8c787f284ab4e749b6937284330e343e486610f4d085e376832881e70b64192408da6e2064a006d6e9153d000e74b80f707120e3410c80f704f203cc7348e7307120e2c00183451d0a5014755803b001a3b2417482ef1d1a397c118818501e251dc0fd400d81ee03cc00183451d0a39a401d838b07125014755827911e6206440091931cbe0b9c74697091d65000e0798e6907120e2c0018e85280a3aac01d800d05ce0ba413d8e5f1d9220644009192801b0e2c1c480031d0a501475583a501e639a401d937901ee09e473981e91caa0dfc746823103f6204440c8817105a1fbc42a825504b60a7414d8609001a085c18583090fb6023407582e30d5e3b241678183035e233c1c8874d06f50b3e1be80b906f21d340e99256801b03cc7348e731d1a08c41c4838b1879000e07b827901e639a4739800d059e3a34118830703fa159400142cf801a03cc734803b04f703dc13c80f31cd239cc1c681fb040623cc119859b28ae3b2472b8ec30d1a1c6c2fc80870589003607b82791ce620444168841059e09ec2b582d505a20034107825484f7204413d82cf905a03dc13c91a084f720444208e730ad61814304860305a20c341c48c4b1d8639541bf827b0d26315213dc7bb0bf5086673d943705223a942088ec281ef03dc10c8e851d2e09ec1a28e7b267a30ba10cc27b01e639a473981e907120e2c1c694051d5600ec1d282cf1cbe0b9ca2682ef1d1a3a5c34d85831d9208c4138859d03f639ec408881711b621144fc8219194927e61b483330d8d21161c58cb106ce04945be42cf87160b3c60a838b0712501475580f101e639a4739838d10890b3e1c58389280a3aac07880f31cd239cc1c682cf108b08d415f8eb31d7a1a3423e88311d850b3e1c58389280a3aac1d280f31cd239cc01d937901e207a41c681fb10221f3410b8c1284f709ec7398389071a03dc651427b87160e2465780f79d2e03cc734828904f63b0c99e8e7a81e7344474289f91caa39cc1c4837f07162e547468307185a0a541478e9f1d2e3b0c73d8d3927f20e3c1c8829d053620cc42282cf05a203dc07986a50d42) (q (ReplayFast.packedGroup 6 0xcc03580ed07b6000c74484132102104483d866f0d2e1a2421886992106164c31190790c663fec95b920b0dee463c3d384e32b8118ce2d8804d047648d42f146238d2e03b4035845f875a0fc21dfc465292903b62099081082241ec0768593077e027c81e81eb050a180c338907f08be157c311907907420f740748445089a105c33787d11e1e5254438886b0f9e21a440d88d911a6231c72e86330bc6177c7d286bf0486421c466c2f320e11f4622f80e9232e0efa37ed20915fd188e2af842301d2111222fc41120f60efc04c809d003a000c74484132102072422f90790846472433983d5095615ec20184e90f4e157434c844288bf188c7fd86fd1e1e104483d83bf20fe0094076841321020eb43e886ff210e51cc83e849508bd1f4611d80330b2647ea311d07f01da1bf478783e3082241ec1df809d0132000c74481c9004a164c2099081041a188c83c87331f4a1f44121907105e6554c843857d001e517483e47d18dfa3c3c208907b0c4641e4027907f01da0f8c01987d1286620d23e8c0ed082241ec1df809f207a41fc37e8f0f0c4641e402783a1041a0f8c019809d0132000c74481c90ce2180c0f58025003a022c2c9846508ce5094a4a8c6b044e15f4438886907fa050c23b801128ee231a399c59304825be4b7b9495105a119237ec41120f60efc04e80031d12005407392e88ce7108ca8b46718b6216bc7fd862320f10efe07688fb1ff60efc787823b009a00cc208907b082642048bc903d0b62164c7418e8720fe0f8c3e888d50bc6179433986710e0a1bf403c87e1105a45aca4993a526d2212c46689a90e6639fa46ac3bf1e1e03b483f83e311f63fec11d804d006648d23e8c3bf1e1e03b483f83e311f63fec11d804d006616c42c987d1210e1bfc91b47d1877e3c3c076907f07c623ec7fd823b082241ec209908122f240f414287d108be108c22284430576306a3e8c0031d12104c840841120f6157c3e884e323664ecca3947d1882642042ae907f077e3c3c208907b01da23ec7fd891700063a2422f947f084659dcae28405244e1e9c29586eb0db5117e1f1823b006641e474e93f4877f03b447d8ffb0b62164c2099081082241ec07383bf080a101c223844509c615ec2b985830cde14ac83f907d2a5e41e402a83dd092a003c1de90870f9e1b6c46986fb0bbd0efe073841120f6104c84080ed11f63fec8bc903d011e16c40f48417084641e402a83bf234e2354208907b0826420427581bb20fa23ec7fd907900aa0e840769179207a180c04785b103d2164c43488c720fe12bc1ee84951bd62cc422f80ad0fa10efe1d084e32a42160c92c8f5d00720efc438935f00210efe1df849308dd469e47d8ffb082241ec211907900aa109c20b8413210203b48bc903d011e07a41d080031d1246547ae80392abe1f4443488d591aa0f7483f5179922e164c30e917f281e53aca90841720f237bc83e829922863c3c83f83dd001e12548439597046a3e94020828f2801450ea4a91791ce123ee208907b0c4641e410684132102245c07680031d1223ec2bd924b29d6101c2ae8699082e109c22680db01d2039c0e491431e1e0f840279495291e21c441a87e908ce01dc1138243062e41c247dc0ed082241ec3119079041a23ec41a882d1022523c78780e72de6469c7d2548f90de16bc1d0859308264204208907b0066013ca4a93f5082e20f48bf8405207a138c0f5808f242241f422e87da91f70834208907b0826420448b846723be08a498b8047003e3c3c23288fb207a1874a758dee91f7104483d862320f203b4a4a8871103621a401983e10b5e0e840f88593082642040f58285011e180c72e87d1118e3e9434d88fb284e11d4a3bd07d2772117422f8deaa84f1a6c1d484e307f641f42c7869d0b52421a47dc40509c641f49dc845d1ba51196208907b082e20f48bf846488cf0a641528465aa4640f2076c4132102104483d908308ca3d740768ffb0b7a1a5c2fa85730b46515c7d2828b11f62044416888b284a1024a9084d32abe119c83e5425882241ec00e809f23be40f414c9522922f186427484088c47108c79e456d8bd65b42076c41120f603b4213862301ca111a076c4651eba104c840841120f615b483c85b500aa03b420b8917207a187404f93512a42134caaf907d20fe125423e948f077d37be1af9436922f420c34b8413210211947ae80390ada41e40768417011e104483d8425041a09341598def050a245a6f7c0550b6a0e840f487d110d20eeca128def1e1d245e212955f09c6245ca12c0e70589245eaaf80eb00063a2448b844d0aba504eb758474922f3c3c20b80550b6a00e406d8437122e02e43f587cf077637be1ef907e81db15b483c80550b6a0e840f484651eba00e4741841120f645fc81e8285011e180c83f8623088e036c0738f0f07be01d43f087e5105a1f3c04987cd0fda548c1dd80ed01720a6c14e81810ff1188e34b90828adb420c0018e8908264204208907b084652b400e8065080a13ac0e4855f28251196841841120f611947fd8def0ada46cc3119079084652b400e8404a367026421384048c47104c8408def082241ec7fd856d0c460274a7584050af615cc21a85f48c47104c840855f00063a2483f841120f615742b696590c4646cc83e53e9808600fc7d28f0f25e308cc8d4456d8826) (ReplayFast.packedGroup 6 0x4ecc0e4813908e1024e07e85df01da000c74484132102104483d806b012641f427191b327660fc42118405080602742c190390391024e01980fd210603b41ed84132102104483d844f074a045c843809320f2013c06e8ffb0e663e9417b8f5d2abe03d481e81eb011e1f54008916910e20efa07ac61d013e0a94a7589171bdd037607e9083012641e42099081082241ec06e903d0c3a027c8bf94eb122e105c6f782992285037607e9083047607a4076809320f200cc1ed808f04f650f402783a50f9e1f3422e93f48127045c84383a5089e00cc07e908301da0f6c741841120f6503c211903d030207ac142808f0c063fec11d804d04f650ec41680930f9a548caaf80f508b60a7414d8f5d05ee3e9463d95cd01ba1fe213dc04d047616c41d280331cfe50ea08bc3a5089e03f4841859301da0f6c208907b0d3a045c83c940f084641fc81e86ff03023fec2d8823b1cfe45ea0c0c27b256d045e03580fd08be03b207ec0ed07b6104c840841120f60fbc1f48f0f20fe41e402780fd0c3a027c8bf93512a42105c269907d092a0ee443687d908c203b41f78f0f20fe0fa483c841120f6104c84080fd0c3a027ca90907d022e3d748bf841707b6013c24a83b910e2206c21889172a96421c33882f71ff64bc47d2411788fa045a07ec4132102104483d903d0d2e03f406d8181092e138cb2c91b30c470acc162449781da0fa483c903d03023fec2da80fd01b61a5c04781eb07420fbc787804f006641fc1ed862120fa12541de8871106e1fa40089523118e557c14c90711eba0b041788296830303f406d8697011e07ac07683e920f20e841f78f0f009e00cc83f85df00063a242099081082241ec0c08835106621bc44887e70fb6236c0758497055a188c26984e309d241f4338849508c31a7423d84608c4716f434b83e920f20fbc787804f20fe0f6c311920b2aca00742028409082e160c1bc83b900f6125423b907c8c473a240018697092e0ab415585bd03e20fa483c83ef1e1e013c1ed83a90c46460c191907100f208f47d285a30be6473c37d863320e61c74b41869b0d9e421c2cc87510d8d1c7630c83ff0f4e15742244633880a10bc299462383920274a75891706f2480410b44978b7a219c8ef801d00c6017c48b81c909d653acb2c83792de21c7410b418181fa036c34b88cc81fb180c047828503d603b41f4907907420fbc787804f006641fc1ed8e8308264204208907b0c661f843f2882d0f9e024c3e687ed2a46524c07580b905320d0c0bf80fd1ff611942de88670c460ee49ce95db092a1bc4417907c81fb53cc8de829b053a227c24b84950ff2220c0c080fc8c47177c0018e8908264204208907b0b7a460ca12862323bd18ce07683e920f20fbc787804f00660f6c03a462380be0724275817c8bbf104483d80e9082642042af85df0c663fec033907900b63c3c3118449084a007448b80ed07e219c446a87df0ea241ca46ac5df0c663fec02d806701d241e47878623105a233623382c4905f138c23b47df882241ec20990810bbe007448b86331ff6019c83c805b1e1e188c074855f0892109433885990d7a16f4019802100063a2440888eb20e63af47d285a324fe1bec90082fd0d8e1a6c34e942724b241f2338c0031d12421ca2b918924fd18ce07484132102157c07683db082241ec338907907d60fa42118f0f2106112401985930cde18ca338c20d0bbe007407484132102157c0da81b301da0f6c208907b075a01a41f7907f210619c443887df0d7e109421882c5058e0a6415994b1051e08d47d246bf8892101433784e30d7e41f2338d1bd29e6125420b946d20f9177e07686711e1e0fac83c85df1ff601541f790830b5e164c83f83db105e105c1dd87cf11a652d446a482f8bbe3fec07686711e1e0fbc84183eb20f241fc07484132102157c1ed80031d12104483d84490cde1a2434c86bf20fa138cb75970708091afe2c9800f092a421c8de87cf11a650fc11a8239119a3e922efc0e901da000c74484132102104483d85df058a477c21886990af6492c27484028bbf19c478780ed07d641e41f790830b5e164c1d0907f01d2104c840855f07b6104483d8299054a119c81e8835105e484443787d30d361afc20b84490cde177c38288d582a241c235fc5af076e124c24a944520f919c607484132102157c07683db082241ec3388449082e108c83c804f0d7e005400b88d51ff60b14233883510de0ee4249907f092a41f427194e72a412356208907b01d2104c840855f0892108c83c8425082e01ac0da80ed07b60834a79887110364fa402288d50fa30acc14782c68d7f104483d80e9082642042af86710892108c83c8425082e06d407683db0d7e53cc43887df0fa2235607482c4918f08dc03c47d1841a0a6415991432962420c1198fa5051e45c235fc41120f603a420990810abe19c4224842320f2013c20b80ed07b63fec35f8227045a119c2d6883510de0eea35fc41120f603a420990810abe19c4224842320f23fec02781b30d7e0b140f8841120f6108c83c804f0742109420b803301da0f6c1d480031d120a94233903d106a07ac047886f0fb652541dc80eb210600bc1fe907f092a41f423b85752dd61ac493f871d06511afe208907b01d2104c840855f0892108c83c841701da0f6c24983b910e20b1441b84668ce3))))) (q (q (q (ReplayFast.packedGroup 6 0x509ea6a8552a84b0e34155955303911d5678c8eed0eaa5b629f7c16f05c54fa61d483ab29514f1e9e385250a3e2a629e3c97f0a2e26229b5d30d26d6240a9d5c0b112714e9687383af2912293a8a1d14312711e263c48939056e4d7e05989d2a6670ea4993c693123142068408a40a423130c5245127895e293a3c4c7891349115629690be825f04bc22a84a08f131e24893921114be29b416c92f18c563cd2908ca5f224e29b43d68789127243dc5228653074e0ea41d58071148248441f885cb061a18acaba867d0f8e5bd452988df2d9a13fc99488ef12ea28ac91bc36f0eb9484687b8448a24f43dc1d483ab224e294c39d84f50a561122893c78914be24e487b8a45074e449c0388a41246e296c1f885cb2422539291bc93924c6450e2989142a24f134c52f90f7148a030c1d3923714b60fd498688890fee037c0e689750a624f5c893478994be24e487b8a450186008c00d806b01121e24536917914a648dc52d94bf12ea07341fa80df25b64c3291bd17914a6075406f9163117e4b34908c501149145e61d49311228702c44ba478994be43dc52286530a8a0e9c1d483ab0f5a45e4529932914560e0c397921122861e2453386dd0dbe4e6c52752118f5a48428bcca5f21ee29143d686530e5a45e48a1921191c618ac33d517994be299c2ec9574a2871eb403590f7148a194c2a283ab2286087c8bc8a4f067e28541c286e50f1143de33590f6a2f31eb41d5821f149e150c03583a90ca645e452d854707de1b3490f87270c565bc436e93bd142a2374471838527b61e24904ca2b0e5a4ca452951798186075406f9163117e4b34a5d93a109fe294c85f8974a2870ea41d5878b0f1e1f1c3df90f714b629b452281d50186037c8b188bf259a52ec27f84f514a522161d79327097a221287bc3a70752035c2165081a286420487b9178a3f70e9c1d4865f0859473e1d383ab2911469e1d5821ea2f70eac26184c709722b0c10f8aa8a1ef1a4c8bd83a921ed45ee85f85150a122ad28bcd1432102262426191698a2a44228a1c3a7228645a49eb8980a2d310ec4bc83a7075210d44be83af21d6103c87351438f924f1a85fc1712731421e1f090eaa103586c4bf503d87522462463c5850752231a3bbc0d70eed40e616b82169fc309047dd4e9d8c563612741c1d9275539fea9a8fd09bdf5acc6c68c99098e320a6c6c4c90986321a648c3692665303e26484c31b612ee6ada8dc695cf169432249a98ed21d8c3d348fb8dae1c9246cc4232945235621a952e91a721945b548cd8b861bdca0548c78c8a246241ac6e12a8d20be0e8850725251fe6281851d0a2a2fba3f6c5c30dd6502a3f4c51b0a2a32223f2c60d0c1e1e9a3efc0c50cb254623edc37115c51f563df87268f9b5874399c73317720dd46c6473386ce303a38ec10f231d1c5635684748da7025c04c861e8d9b1e743c787268d8f5b947e885931f9d1afe36686d30b1d19c67ee87011fc118ce0da81568bbf43247b0848921a1033e1c680cf013a072224bc4c5096e3242236d09f08f642a2233cf75090a3dba232c5c30dd60f62231c56b05a911867b884892231117e37f9028827b0e9c1e2813d096211b42c7445d9f5e1bfc7d9445b8d5a5c421dfcaeb06662b9a1dec47d27dd0ede1a2947904b509ee3b5972c843f04e437584b083d7097415941e983a2141c2ac41818a3a361208bc6c3217d03f60ea95a281eb04dcab240ed8d3e087a06ec6f72b39024e27186b8801f03b41ed80031d12104483d80fd2106024c78783eb20fe41e42d780dd20fa125407a800f022e02640c083bd076e002c20b840309a607a4449846308fa46547ae41e981da0f6c0498f0f07d641e407e90830b5e41fc06e907d092a06041db81e9106e11920c0c1e91ff603d42ef80031d12104483d8117013207240498f0f24f221c441b818083d303d42ef80031d12104483d81170132072407680931e1e0fac83c907f01ba41f424a83db03d1045e00780f501da024c78783eb20f241fc06e907d092a03f484185af0bbe0f6c0018e89082241ec2038417084e0edc0e487cf11a607ac08b8ffa83d703b41ed80931e1e0fac83c80fd210616bc83f80dd20fa1254208907b001e101c20b83b710e220dc07a85df00063a2421381c924f206062338137044d003e07a80ed07b6024c787907f01fa420c1f5907901ba41f424a85af0bbe104483d83a900063a242bd85870c3a40f40c084d30802003c7fd93170532548c41a886f11220ef4005846308fa3d749c482ab01fd003e208907b030210041fd86190c2a160c2b980ed07b6024c787907f01fa420c2c983eb20f2037483e800f210e12542d780031d12104c84091bd0f9e039c46986bf296a157429590710f4e1c5436d4181882241ec2bd80030bbe024c7878e8901ea03b41f5907920fe037483e849507b646cc0e481811ff607a68de9175022d060609b924e822f024c78780fd210603b41f590790b5e41fc2c983db296a052483840f581da0f6c0498f0f20fe03f4841859307d641e406e907d001e421c24a85af08264204208907b0c4213ac04e94eb26a210142bd903d082e10c421983b710e21f3c41b88d32a460a6498b8ffb296a41c416082f3052d03762ef80031d12104c840841120f6138c8d993b301ba495ca7540dd882241ec20990811d12000c2ef84e32366) (ReplayFast.packedGroup 6 0x218c8e1832f25ee0c344e088c3144a1bb4992915305a60b5c39944b5874e0fc42e58697049a115c25a84d308660ad454380a7061a4abc4de8a09018a1eec8ea88dd23d6474ca268a2089a7134c3dd80a689a712d4053894f074e0fc434b85cb07560c3416289bd21ee2a1c32996c729b619f41978331047a239c47481591442201c4318113024a1bb49328a9913120b4c17582d724aa4c4c94e8d88896b1ee425a964b014d12d61d383f10b9622fc47186790752124620890f4891b1ee424696b088af27b42c485770b0a15fc322849121ee115c4ed87bb0ca619f447391c7110e592c4f4843d125244340618411261912462bb85850c8a27b42c4857f0752272c32a8491087a27a448c87b909fe509a248c9cb0aee161432289ed0b1215fc1d4892912324434617862b13d227cc29880b112c509361d383f1049a09e42bb8697118d123632994d4876716d4b2b424d84f20e9c1f8801b22e21a5c81885c100521614139845709fe0ea4126843d221a18bca9a8abf051249a2126c279058d03363ca876e814f029c52d848d12ea07441269211096a0ecc536845713fa0e9c1d4851d0aaa22e443f84d314a64d7452280cd0921134e053824d09a60f6c25a83b314da0e9c1d4890b037a068c21682bb0885134e2468975016e274a246c3b314da12d42468a45019a0e9c1d48491834610b2246c3a9076629b49888a53096a076c0538a5b049a48441ed845713fa00a42c2841709a628ac39e936702de1234221827326ba49d45248883112e1242269c45713fa0ea41d98a6d2622134c529449b8a0656aa246c16f2e6d093625a8a410866029c52d853f096a0ecc536845713fa0e1c1d58a450cb203141268a5322ba4fa4485897509fe29240af81b103a218b42aa88bd1172225c43f87dd0842473c527849b02622854043882302261232316c3b314da242c0dd8a49014e296c1d383ab096e449a126c0a7148a296c1d98a6d08ae27f428183f526ba56ac440887f145622b445c862d12ea4d9c126958c8c5b240c3bc81e8814f12d431683b314da0ec452984b508ae27f4220843714be29141fa935d110221f449c89750a22029c310841492730ecc53683b114a6115c4fe922d1456134e26995aa8c5b10f452044d38a12292225ac457058a0ecc53689392666134c3168a4523f610c40de81b50386290448584b51491242e1d483ab2e2d12d61d98a6d14b6484427f81d50aaa22f444b8491074e0eac52985350326242c0898795091a12d42288a4e92170ecc536927526bd124627f83a907561af43b0849109fa044ca65462d9272134c52d81d5266613fc1d98a6d0f82115c4fe862d0c7a242c529935d2b5621fc51588b90e7a15643b787b50daa299a485c3b322f229b2316d35f1271134e99983b3228629b21d9c4d30c4240f41d9862d12ea1d2c29981d91349190e310903c89a7242c52f862d12ea115c4fe84d3217e294c74688b910fe4d7452284312101134e1d9874b0c86134c2994e8d8766296c28d87af2b5a156490881d5148210fc49c46438766296c28d890b14be1ebc31689750c860ea41d58a53265252640b88a2b0f2a1e2c5248e8d0ab24b3c45d836d11de274c3ab86bd0d86299c316897508ae525c014858504ee1a4c34b829705e21c82746c1cb134b18b44ba891d82e22436092819292171d2c33782d912150ece316897508aa294c4868435148a0fd421d83b2921b1d2c52f82d90c56242e524862d12ea0eac3c4c1252e7d190e1d483ab0e5e4822316c74b0c5a1a4c16c462d8c5a4eac3c486430872297a3c4ca5b03a21ebc293845713fa0ea41d58a450ab222e445d887f11de4d7444f8a53265228ac20892368c8718b452d81d10f5e149c0bf874b07520eac315920f117623bc91b8a2b265214e4889462d87520eac316836f14564ca43218a45016210dc49c464394a6149c22b89fd07ea56a491c462d8c5a297c22093aa8c5b02c449c862d086e2912316c45713fa02c449c862b0caa1eb429383a907564c7c529932914563a34486890b110e238c9968675087a29041ee910c88af43dc3168457148a25d4536864314be194c3d68789123a28ac293862b24263a3248ec4570c5a29b43218a5f07560ea49948a5312ea1e2487b931f14891e263c4862d08ae29b44ba8377056a274a321c2b90f11115e87b8a450f12190c1d88a5307ea10f41d9ca45074e0ea41d593a514810ec629593e8814f24741cf83a707520eac81e852b1492294c1fa90e721f643cc1d983b10c4a18a422b8459016a029c93846438c5a25d487b8a450f12296c0e8864313a614744d2843f14be194c3178d84934b43dc3c482b90885190e15a87888c5b1e2415a878905721e244e98f3f14da297c87b8a450aee161432181db07520eac4d292b120ca4ca40b78a53288a18b42bf83a907ea55d47688fd9047e0a94a1295f2a0cb274c5368a5f0f5a194c515836d29fa485446f8a5311de42fc27f875c9e7f1e241d4931114a6274c87b8a450572297c4d292b120623cfc152862f07ea3f6413e9064a06315dc2c286449e7f0ea49888a5301ce18bc1fa90311fb208cc79f5445a562269452f89d30aee16142bf83ab14da190c31680e71e323bc48ed96ab149150f631596aaa7df4fbc0c952d58186194c2ec92d4a8770c641165433874e0eac2a1854529122a0a3aec62d0eb9)) (q (ReplayFast.packedGroup 6 0xe9c5508a99152212f453880a703ae1ef420e85ef07e210fc218806b0ab2251494b8a80925b030c979441d814e1ef40eb84bd14e22a7490788b9117e21fc45588e3125a24c4540930f083924c605381d7153a483c45f9163074e43dc2198a03128a1954060935b29ad24b61fa8a8121ee280c20893dc923f262425b897e868f0ea41d58347297e0ec44bf8985097211444bc842f120625f21a3c3a907560d1c4c98aa308aa12e455d8a7f08a210bc545890387ea43ca1a3c4db07520eac1a3853b2652029c1b4896c868f136c1d483ab08aa077448f89251206110421a8929097211441a390f29253029c1b48a2f12170494962490388aa247c49283a705b2240c48590f7086e24a44a28a9d14e2280c3d6862b2ad24f740539253116124a616c83ab09721e2453d4925952212e453a491f88aa0eac21d842f05b2240c4858a9115721e26315878892170eac1fa8a8115121144315910492070ea41d5887d0c563d54879487d874e0ea41d59129092a447212dc25b10fa12ec2608a711206096c43e84bb1159240e12d887d118f12fc441c4bb153121f612d91cf10fa2aa42628a8e90fb5b54539882f887a18b6058894684b7473c417825b155a2a3c31684d389a6029a316c3ab0c5a431c8398f6108f60bbc86844d386ea0dc455789e30daa02c41a089470e4a10f4481425b905e136c053837509a6029c1b8837510fa096c4ef8aa30daa1c9446383db1106240e2bb857f2881231e53888ad887a220e058894484b70dd41b3817f07520eac12d8881947a4ca429d425b8f8e0d9c2bb85850daa093439287950ede1a2c322888107520eac05a88831f9243cc75e8811105a0a4412d905691070eac8834881874e11ec24a90f090fb2a8425c885194fa10f4058895689a7214417384d290a30eac1a08ac71542472c3b582e9001e5cfa417d1cf105e208426d484395324a44053482182fe0ea41d58843014e0d9c4108a2e908705fc1d483ab096e029c1b38821146d20be0bf84ff07520eac5478aa9014e1a8c1b38a3110434ca429a46a3814e1ef431686a3154a1e8e0b2882e8d4707441d483ab265228c40b192928c5b0eac23e90c689bf43cc24a90e689b70e9c1d590c7092a430a20ec4df09b61e0c24a841c8c030fd491c45ffa65228ba2c6c1cf02ca06322aac72d0f621d6a12dc09104fa182c12d44d3874e0eac83e849520f112d642893ca893307043d3449185163eea229c693058d0ed63768326873f03ec1c8c34505aa210c465430d8b3244320fdc16f06b500a601492b107520a54016412b87520eac54893e9273242fc27a8aa303621e2c2b193c6805300a41ed812b01ce04ac011801b011100b6248910c80533f2c0fd85850052166c2cb859d221a442c887868d2e761b541864029875643fc1d490f5074e43a41cf80292042163495782a52bbe0a6487b905913b60ed478d845313bd00a6014802d0046006c4ea812b132e08d41f7910a83f73f2c0fd8391102253dc7e5812b0aee15fc2cd8597221a442c346841987de17d21c8c3a921ea0e447e5857f105a10642cd85970b3a4434885910f05221a3482c91db012209648508299255e42aa20cc3a921ea0e447e581e7075643fc1d390e9073e10649579021215616d4850880f0d3a1a9c88782e920fd10664168299120e41641488349882244320fdc3a921ea0e4405381e7075643fc1d390e91d623ad4095806b073e07ec87b82b7056a26b44e089250832106c3dd91cf03a65b1c06f89b50b5e165c3f8849903fa232440886a3101d07ee95790210692428486484b520b2134c40881fb03fa58d42ce82f5221d134e1d490f5074e43a42c4802d105a45ac46583b306860d1418282e320fd12d61d390e9255e40842da8055075243d41c881e7075643fc0148585052209dc88693290b3646a401d809113724b7c40843918c02182c886829120b10d261a4838f81ce04aa1a4c3a721d24abc81085b513560b148e789b506921bec2f7910b00764d4a1a4c0a721920e441c7832f255e40841d590ff075243d41d390e91d6200a42c289c52dce0ccc25183b3134209dc410905910de0d2c1a4928b29e50d1e537844507ea115453a412b825615dc2bf83a7068e45b491044a385ae0c9c19287951d49115e3468644868f04ac011857f1e5e26ac22b90a1047a090c11b8fcb2216408495883470459115e4d585770afe0cec1a0858d0bee408411d910a868f15dc2bf85f50bee0adc957944c86271e543c58722849b1efcb3a412b814e155425a843d085e0e9c1f885cb0d2e093422b91cf06260cbc95f8159118204ac09b8347124a074ca1987bb07020ea41d582c5135a26d44ce865301861b9433e917711ce049439581af12be4e9c27e87a2868f04dc1978159066224b409280b112d10c4e25a842f2866473c2aa87bb070210f41d383f10b961a5c126845707b618b418682c509a60c4c4a08947125a194c372867d22ee2384474872b1096218c9b494d305920d1c489893086271eec1cf81d329b65a3448f8a83142e217442f81310dca227442588e30946128418983110cfa19e4a7982150d4e17fc314880a8c5b26b4a6d89248aab0e9c1f8869713820e9c1f886970b96093422b84b5014e0c342698a25066216341a083a9229e0a5480344d3826e0cfc95f44b5814e0e9c1f88697096a2afc3de964b118a) (q (ReplayFast.packedGroup 6 0xa9415f495fa02a50b24adcdff17b2144c6f94957919a47f22f2c5b10b2e08d42f249538dd217224a7c1b52bc5252e25c802c928f14d448c494580361d043a295a08b6b0e842da80fb1fdd250623d910088f3121423c9106927b143429285191c9524e60e881cf039a2c92498c1f503e61d1c1b1492983de07cc15e88b18d260a5a432c4fd09ee1cec29e45858036070c06880d502b63acc0ab43a999062dbc62f886519110e3e3dd94d88053167c320401b803600a413c838f0cde22c21c7c3a90b0a0e3c4a943a980360ea4349802c924b14548c8491fa04a0f8480d48c78f8a505a2bfc6e50afd22c61c782c6915b195472b968891071dac324488181864cd243ed32d25b622c2428cee31e19210e8b288b0891f1144247482f8dda0caa410c6532c25128622884a1034e4b4a3c4c7b50aa51a9e39e92748d471b84199870a8b0b006c2c24643a236104487e45898e5e075c6484585816600a21cdc367073515fe228959a871f006c1c74577a2ea5242283c337269d13d62ee83352c75136e0e1842c89a74cdc98943ab85ae0be21d3c659273d0d1e199934e85b3221c43a83f52ade4c12095c36f2535029eb2288ba8037473c00d812b2dea029c1a382d915890d1e053801b02565bd454c858513120d1c1d593e9156a1144286910085b3006c09596f5014e16144c48347118e136a095c3470b0a006c1d483ab09a604ac0f0856324c610f421d842f0f160b6427a86a28257029c4418346814f0d1c25b84bf15420d1c25b858512fe0d1c25b854f003604ac46380a706ce0e9c3df8a2f0daa1cf43b843a792620d1a095c12b0a0e0e9c0e88347097a12dc2a78a71126215fcb168a9c874f0d1c25b801b074e0eac4d88341049a1bb40538a19066242bc24a90ac82570d1c25b854f003604ac4214347951e16144c0801b0b1215dc1d483ab068e2aa40f08563014e594c3d4878b0f86073c55684f5155e1b6c55283750a4a1b0c81995a6868f16144c0801b075614648808585130214643218347003611ec88a82f705de24e4865464380360eac316cf6f08fa44022ffc2331e59161600d961a8aff006c21f894503aa190c9db44df88f23daa269c4d314fa12ec53844d38982583a1cfc6a7073d11560ec841d8326096e0dd81568037006c12d841d239e0d1a20ec4b7097e2a821a3ca8f098a2ab212dc01b0a9e469c12d887d151e45ec539425b814e006c2a7825b09fe0d1c09282eb24ca107425b897f1042210a20ed1a7151e26d44c08a1b06624fda1a3c0a7234e006c27f83ab068e2a3c8e586d5155e4a441ba8369130228c41d8c1d925890d1eb908341014e006c2a784ff096e0fbc948872510421b54494402387de1c9200dc3b10046006c1a3895f09b610743b588ad0aee15fc53884c11542029c1b889df068218f42fa8724883b05fc1d483ab154614ec1b785fe868f20bc011401b8046124c1a38023097612e4428802304b6029c0bf801b09b6231c1b3845509a649ec20e44d38ed6257a22ac3a907562202011d1cf151e137c53984c7155a008c4c0862d239e134a011ca730046006c1d383a908aa1e24552843508822a0c1fa90e707be022479544dfa39e2a3c21e843b128e1e24058898087630ec48e78aa887630ec44af441d8f7e1dbc3ca82d28763096c00d927a84b70eac12d83b112be107426f8a9909762b0c2c2876b2396136c4108125131116161d483ab05b214f429985ef29320d0490f44df883a0ec426f441d84b612fc25b895f076213fc2bb858507562494320893d083a247a49ec25b09b60ec4410492584b61a4c4af441da2ba1072441c8831585137e26f8a78918f0dd4053487d897a12dc53844dfa2f62a621d8c3b104b6231c21d82d912bd0ec612d88c7087a0ec4217887d129625041fa84de918f096c4ad825b118e253c4b1892505b2255a492c3b1124a0fd44b484b9127a10dc5374969928a10dc540496389be096a4afc95712b7104426fc3a707520eac26f4957874e0eac882849521dd253e220893d09722512463c25b10fb02c4417c493068d1a8e41786a312f920be417894b12a6256c1fa862b10f920be41783f510fa02c44c6862b132520be058898484b7473c12d46a38162250212dc3a907562a3c3518aa904b6260422a8aa50f1210d454183f521e611f40928f688f1352fc55783ab15560b643c4425b8d462aa4547825b059220bc53984c7155a24e4316c8c7088218b2463c5770b0a18b421b8a83229a255c32083f507622a92351ca8f04b60b2427f84c5155a231c4c086a31273029c1ba8aaf0daa0d0417d48c7951e1314556825b059204941a082f884b7473c12d88c7130224e4557894f014e0da44818a30929f029c4ab8939155e13fc4a78455154a1cb41fa8a83086e10d44a38aab03a65c724abc3a92189253e0ec89392936243249cca8f024a52fc55484c5155a0eac36a91ca92632b1425b8aa29207076448548c7a39e096c1a383a90756136c4638931096e14cc5629329120628da498c8c704b6473c1a384db1253247c55181d91251240e1b480a6918f096c8e78347118e0ea412d91cf068e247c98884ff083a45ec25b8a79156a11440538903157e24c41fa8a870866253c20881d307524c4455a83f5150e43dc504865507563c0c19791050ed65902498c3a9075643ca481c3a9075610c44818a86883b) (ReplayFast.packedGroup 6 0x26e61cc875d03ea07bc15b869713a224ec36a82fb0602053c4ea40fd82620e6449581ef03e207cc4f189b913d227cc49a8a4314c607543da80fd117e238c4fa82b713a2402444049f5a5c229724f9c9b913d2278c09881ef03e2075c3de855b118a218c89691c293d30e643ae80bb1256268c4cf844906ca0adc4ca49b993c604c40fa81f11372268c4e1954f065e0ccc943899a93c715e42c0899c937304c41cc892b03de07c44f18ee1065e553c49a8a4314c61ed407e88bf11c64b8452e82b71371278e09880bb073224ac0f781f100d644b4aa789351486298c0ea89df290a22024eac1ef03e207cc8048fe2937b0cec486c1f503e24a1a352c1f503de07c4197833105f24a1c51182b7024a26f2098c399026202ec49581f103e6112433082b7056626f426ac1bd036a2432098c53f01760e6449581f10d4a27540ea8a431346030c4f1844b14ba1ee432989f313d201ac1f592d52466298c3f89163289a27b443f88bf1426293498692cd070a04c437283f309fe1f7446484d502be1cac27d8a5093e70c2c1f489ed149a12dc52349ed827201ea4f4c6a5134607bc0f896d893c71a944efc1f307320adc4e889db8d2607bc7e049d5926a1a9605d83991256275422446a181be07d40f781f103e6194ca7693bd261a4c0433e83a10b96164c2e7823b1fea3dfc78d86a10d4a23224ead2910d260e6427f892b004e161c203891893a71314aca49cb81864be24e4c98706ce28d24e2d00b217a08d47d849c1acf24bb4a6949bd8eba26d44e8897106d628a24dac9b512c20d9c4e749b586ca0dc44b54955818626024a8c1d32d1925267778f4c927f4e0447e493b93a229ac1b68a28923f0cdc2ec838e8ebb07d40f9835b06ba06f43cb82ce81770e6449580270b0e07c40f98407123e1d7415b8661056602ec0da81c3127e25444938923136a02dc4908949087625544918587004e101c01081ef0af216040f980192bd224ec04485f71dd2177413e906292930fd44a4852d264d254649f8951137302cc4e8495192a202cc4ca495192a226d421d858b0af2161c2c080b313de57bc0388980936b161c01384070042006421d95e90112162c0f785790b0e07c42c081f30d261a5c78c807b2c8610444f095ef075e439a4a8c02100320cbc21d808902b524fe49f80b313b11d7648f892b03ea15e42c381f103e61d743108641251e52fc4da89511242262c4b8895d03a6194c781832f066e0cc44c783b512cd25460588951126a24bc3298367264526d649f80b112f526b63298c0093130cc44c4475d908a1d724d5c1c30565264e0e996068ebb247c3ae94bf1287250c05880b312c1250e49380b712411d763ae8951016627aa3aec993125607d40f980b3127e256432987ad29fa239c46f887511de26ac49081fb128624bc290836d0eb926ae3d685270c020ddc3ae8949126224ba4c9c9931256249c4ec89f101861eb49de88e711d2221c431930d07ea279449889cf13a226661b4962a923f161c4958027080e0ae406582b5123e0b3a4c9c62f0c5627c248fc5870af2191401081ef0b0207cc21e80e7239217d448f800d1329247e0f78e7f0b1615e42c381f10b0207cc78c964313d657bc2ed957d0466247a4c6c2b7088d259631082969257035c33582ce89a70fd49b542c38d260b0a1ccc4d3073215562bc85872949134e26981ef03e60e647e089c889a70e644e489fb06ca0dcc4fb8993141d0e662aa896513f624ac507837509a6281c1cc802103de07c400c82bb1332211434696d908760222495c399121f07bc0f9858c89a70e640f781f309a6283c2c6c63d052d134e4fd855512ca073c0fa81f306ea147c26989f706ba1cac99d8621108915561cc858d140e155427f8587004e10d420393268b1b155427f83990a36140c5078a050f8218f46884555935a27dc269c39913f60aec49581d3073227ec42286210c7a283c1b4872f26750e660fa81ef09a60e642aa8964873316344c989f709a627ec50587bb03ea07bc0e7836706020bec089832f07322184403929d09fe163426989fb136214445038a050f861d6639d87708b1b283c4fd875912ca0dd40e784d303ea07bc487957110c2201c1808113131a27dc4988a050a2616324c6c9fb131a4a72487c4d303ea07bca34475989a607d40f78555824a0c02269c9fb1356283c269837506d225944d689f689a7282c4d58a0f0d7a27ec3dd84d312ca26b44fb862b0e5e1d64487886329a607d40f7832f1341134e4d58a0f0d7a27ec2698a05136a1552269c9fb141626ac50786bd0f7624c44fb872f131a134a4dac90f10c64c4a2aac5130aa926b60fa81f303f526ae4d68965141626ac4fd81f503de07cc94789f713320b1497e829710be188447189b1140e10f4a8989fe9363147494849ad858a282c4d581ef03e216040f9829713321dacb9b80e72db2476c46049ab8d7a27ec3dd81f503de07cc94789f706ce259436a8a0d024a0be4197833b13ea266437085d90e12240443191c3140e14c40cd49a583ea15e42c0907520ee1a342f949a1824a0be24cec6970be5265e74f8310926305ec498499383ea07cc947498d8a4a28024c4ca1125fa259a4c2c665056526063db92f892eb17644ba484390864f124bfc7b52a8925f600d94fa92f319acb08497583ae25b6329838e92d308ec1208f8892c7)))) (q (q (ReplayFast.packedGroup 6 0x1234270434d858606040f981ef0eba0a5c07e80272d7624c41a6848d83de07c4073818b1dd90d360c081e301fa151c0fa81ef0ed60bec180814701ca000c0e442c383020b0c2208566858702c405b8926853f1f0c9a3429d81760a6e14c82c4835f248c4da4181830206bc14d8a568303123414e82c3035e0a7c0fa81f301fa4a3c05d838703de272429f834d0f7a0a5c310818112d6262c1a586550bf61b7437082d3131d060605d8367030228e2246c8cf035d0a7614e8a1306762434509429d891a07cc07e82c303ea4a3c1b389bd14210a6e07e829b0c4218f414e43b5a5ee47b4151434d83ae07444b842c3835e07cc05d81ef0586295c4c3834d129a0aec55e83518caa0a5c3109322869b0b0c0588986858706bc07e80bb053207bc0f982c30b1a0b12161c1af01760aec14d8621053a075c948851d13161954a9f429d817625c452e81d103010a6e42281af858606bc0fa81f301fa4a3c4da89d0835f0b0c4f3896103a207d40f980fd251e273c0b1829f076a07d40f980fd251e273c0f78fa3069a02ec0f88f8305360a741a889cd13a214fc05d838703ea07c43de92f710c221640d788cb11910d461a880ba876b0b0c4f3896103a21a9405d83b503ea07c406e89e113a2265411882350cae27bc25f9694876b27341a8c20f13290b0e14f80bb049e07d40f980fd251e02dc4b5429f817607bc0f982c3053e25c452b81d1119e297432a851d07690a7e16181f301fa07bc2c6829f06a20d9c4ae82c303de07cc4c58965017619544c381d71e060cc4246c9bd12cd0d460f9904885870b0c0fa81f301fa4a3c05d829913a2279c15e82bf136a1ef4350885923d624aa0c0c65503010a7e16181f503e603f494789cf146a07d40f980fd251e25ac45981f503e603f49478a2901760aec51c899f0caa074428e920f29be464445c8239053d0b0e05b82c3130e02ec1a8839984f2144a1a8c27903ea07cc07e928f017625c44da92f710b247ac9aa835085870b0c05b8970859f07bc0f982871f410b0e13c81f503e603f494780bb053207bc4da82c31f8107ee14c82bc81fb03f40fd827903de07cc1674351887225ea0fdc35101fa09e40fa81f306e60ddc49d81fb12e10d4607e81f503e629ac1a8836506e20e6451d435181fa02ec13c81ef0b0e07cc4e38351041e289c2468a3b049e3e5411a904f2e763f021a8c0fd03de07c40f98f8304fa3faa1a7c85f11c607bc0f989652d11094e1a7825306a124c60f781f109c122ce0f781f311660a5a270c0e72db103f605d829909c203f4491c2c5119f07bc0f988b081fb0aec07e475d8af2160421e944089c3138405d8299057a110415f44e189c202ec14c875d13a227c44ca89cf13ce1ec41b492f710b247ac2b382bd119e4b6449148cfa3d602ec467892ba6aa248e21c89d8919f07d40f880bb041e27344f3853f053a4f6c36e81370659232e36e95f68ebb07bc2bc858703e60a5c3ae88b381760a64440c69305891d7615d86408d4307d40f8839725ee0cbc35089ba8caf02ec0f8820f289a27322b3c0bb0a270a6415f44e189c207cc4f881ef052e13840fa81f306b605bc4c889f10af2161c32082bb01622562270c01b03ea07cc1ad816f0a261d742468881119e02ec4988961041e057c1ae872b0686162c0f785790b0e160414b96830176260c0fa81f103e6248c495803b11963fc47fe808f2342159432b85670c0a138448a883f1165232e0f881f311963fb2495c1ef03e207cc7be88cb1f0d248e41688110af2161c0f8892329f24b74812492383de07c47c248cf83e6144c0f7837513a20a5c2bc85870c8202c415d89349103284c1ba89668ebb268c1ba895c8a2702ec28986a5041e1d744ca451383ea07cc1ad816f06ba1cac246893103de284c4e68a1d0a26259a3aec1f503e60d6c0b7835d0e5624c40f789a3136e2574289c1cf0a26259499d46a583e2403a2d9c1cf267512360fa81f103e60d741ad87952b1d0ed64b28d84873307ec4c8425384a616ca167c8cf1f8103f60f785790b0e07cc3208296817702ec07e8a57017603f41cc82cf0572253405983b4859f0ed416780bb073224ac07e8a8503ea07c455e865313761234990832f0d430cc49438a1e891b03f405d862f15790ed61c082cf01760e6449580fd150a15144f382b5129a030c0e982b7157a1eec97d886110b2217c3fa888711c61a844dd42cf81fa02ec1cc892b0eba28d452b836513ce0ad415b844881fb0e6407e80cb056a0b3c1da875d091a068c49d448d891a0d941b981a3147512364e78369034627c21dac39901fa032c167864d056a0ae41da89eb13a2075c94884132a7d0ed607e839903e60ad415c81ef0af2161c322800c826318bca9f40fd81fa27a407e892303aa04c455989a281fb04c407e83b50b961a5c5608131073224ac49a8a43091a29721dac13101fa07bc0f883b51dc20cbcaa7893503aa0e644958a4313be29743dc96b10ca6220445f896925dd0ed609880fd073224ac0f781f100d644b4aa789351486075444089df0f7229721c1c2371f1103f61cc875d01fa04c41c187bd2c96231443183b50cde1a948e143b583ea07bc0f891c311860cbc1da8a2305f204944c4438387321d7407e81310a7e24ac49a8a43145207540618383137229743dc96b10ca622e445f92eb10fe458c471828d0d41) (q (ReplayFast.packedGroup 6 0x16f40f885a10e324624355861b08ed10662de84188d7f16fcb37401b80361afa490c01b2c8d243e00d96628adb006c2b6490d80363aca46ec01b2e3d233e00d97149197006cb92408d80360232459c01b26e1031e00d80c6908b006cb4f4839803656ea40ac01b25791fae00d96d08243006c090479b80364cba3aec01b15291a9600d96c48d43006cb2d46578036579a325c01b29fd180600d95148b1f006c9e6411d803604722c6c01b2449161e00d93888acf006c94445558036486a289c01b0f3513d600d920482bb006c0ae44e18036478a24dc01b22c1126600d915e891b006c325402f803600ba23bc01b0b1d115e2eb93d4881b217442c884b109e265a1d3c69f27e10e66208901c870f15e42c0916c86a339cc73782391cc90d362f7834b8dd652da196c1bf09310b863d88998859f0cdc4ba42c3890a250214ec50f0c010a6e37084f48253030c09440fb8b1603ea128c33d2071093e3de964a8433170c761421180763af2100c1352df507ee020820a8277151c10c40f3827603ca0f2c7bd2a6d06be00d829901764aca0d0cd551be1060625e83a681fb1eac40a40fb8de20b8205cc52318e100ae1208200804f05acb1c40218f6e56fa00cc1f3003206bc4ed802a803302e44ca802b004e10e40d7802103de07c400c869708620224b6c40b981fa243c0154027805603f40f781f30b1a03f40c08587004e101c988802b03f602ec4ec89e50936279c0ee85310d260b0a015c29d03f6060407e80bb070e07d40f781f103e6093c2b3832d052e4c44310802b134626fc4cd89b70caa1eec06e834d0a821cd44d9829b138500ae07e8181053a0cb4988824f059e036c0fd81af02fe02ec2c581f5005607bc0f881f301f63fac7fc8f8304a200ec05c87eb1082068406e8477153e404a0d0c29d0ace03ec0f781f3052e188412780bb1426288c3dd883903420d2a07dc1af03de3ed405d82110ace060414e81ef03e60a5c31080fd065a4c4412782cf01b607ec0d7817f0b1607d401581e503e208c411a835101ba0d3423b830b134a435c82783a501f6094401d944286a302ec5098a230caa27021a6c1f12899093e05d8299057e02ec0d781f1049e083c807424f83de07cc14b8621035e02ec4d189bf0caa093c99042cf873202ea14dc6df0bf507ee167829b03f602ea167c1f503e603f4947829b125e06bc05d81ef052e188431e8a390caa58cc514429b817607d40f980fd251e0a6c51c8a29035e06040138587059e28d42988437080e28b4988840d115a28ca167c0bb03ea07cc07e928f053628e451486550302076c0d7858703ae4a44a9f84ff0c420b0a14dc1f503e603f494781af0302009c2c38441087228d42038a29262228cc2819290835f006c14d81f503e603f494782cf139e0d441a285870af20d343378645030206bc0ed858b0b020b0c297968307274174208905486a30a6c2c38579069a19bc32281f5069f003c84242cf869a19bc14d85790b0e19143178281059d0d361a6834f137e06bc0c081f503e603f494780270b0e110421c84072622267c05d836514ae290c24d8a50869f0d3414d81af030207d40f980fd251e02ec0138587139e27ac220843913ce27642039311093626da1a6c29b030206bc0ed80fd0b0e1554161834f0a620d321a7c29b03e607bc62889ea869b006c0f7858b0b0215e42c380fd030206bc0ed829b0aaa0b0c29796831cfe039c0f88697050e3b844e889e713ba0cbc49242c38332454448c429b835e060407e82bb05860a6c196931101ce0d2c52e8ab7049e0d34a108abc869b0aec07e8181065a4c4455b81ef03e214c43ae8eed0a122a6a1a5c18101ce03f4196931103de07cc14b8621017607c432a834d049e0d2c298875d087a3bb451f840f0bb643e21a6c0bb0caa18841278f0286973c0c52b8a510a063612196c01b01fa06042c585790b0e16048a896830a5e5cda14dc0bb035e0aec1a58a5d0caa0b0c12781a103de07cc14b862103ea07c414d87b92446284c06e8137289a0cb45268a630dba12fc690429b83020a6c07e434b8176075c1a6865506950d360c081af057603f4a5f8abc86970e4c0d082c3030203f40f781f3052e18840fa928f0176488ca5f81a101765a2446e91eb05420e4c0eb81a5070e07d40f88a35143e0d2c09b832d0dba17ea161c181035e03f40f781f3052e188415d80bb137e268c32a824f1e06075ca5f89ba853752fc52b424f865e06040fa81ef134106be14e80bb053224a20c0c0bb05320604162824f053607d40f980fd251e25c446789b483030a6c4b88181049e06bc0fa81f301fa4a3c3ae89b4849f06bc0c0824f0eba093c467824f108a02ec14d898b0caa24840d785cb0c4225c40e99672849f0a6c4b081af03de15e42c381f308ae3f020d7c29b035e093c0f781f101ce5b644ae424f849e233c4a1424f853624840d781f503e603f4947896b0176262c32a897103a64bec42c91eb242e093c1a78960835f0a6c4b88181035e07d40f980fd251e0a6c0f781f1136a0aec4c5895d01ce3b8405d81f1087a0cec4bb89670bb65aba0d7c1f503e603f4947829b01760a640d78970853702ec1a6829b119e0b0a1a6c34d05860aec0f980bb03de12344d18351137d12361a680fd03ea07cc947899f06ce268a1a6c2c3030203f43ae848d0a560d32246c1ef03e2) (ReplayFast.packedGroup 6 0x428483f910b01da4082562cfc507ba3f3a561c3c50b9101e67678078957f10c495b4abd8a02145c6e145778e0215da234c8cf08d12aee4f58ab9933e48ea55bce331c76147c5fa4ab59822145c6044ab38912121c88a4aaf8d7e0f52556cf711db60f847b346f18dea1bc423b44fb919e232c27d4aab84ea160c1714aa98c321e9a0a9c1b5038628ac0a94aa58032138453f4aa393ee0bf2255c06509552a8604b80d895132a2455090e50e06436a550c7010e0a437a54fd0cd07ba430a54ed4e102352a6e88b92ab1e692a666f1962317a52a563e2898715231fac3904a8f816e02cc5694a8b815e2efa544d099212a1bfc84840ed8e0216540764a8794fe1e543ea4a85a2fe00b253cc5c528751f6e3ed8a789507083473989a1063e1f9423b4a8190ca14d253fc6d514fb1efc3b74a7b8f2a1e2c3904a6d94f629b45df4a7b86e60dc45ef47db86e61f6a53ccad106ee2caa53ad52d06e20dcc5bc4a7385ba00ba441c5a5110529c60ec888e89eb1fac27a4a6f8eca1aaa536c3771b3929ae0a881490391299eaf0860089bb52dc39285a50fd5127e45981c8893b040c01741a7917a22e444e88ab093a127c3c081a709b9298e24c91a294bf232c27c4a3da73628f252ec0a1005d296e9e89436891b12342574a57ae06132a529c7a10f261c8a528c09d0132272251fca3f051609f48304a4f8d0e57aa278c4f1065929361ac827494933d5c1ce4a47919e13ea522c35904ed290e39d817c928b0e244a287a6948328e40e44a3f9fae0a147cc4a3dab6e339466f84bf19c128ee28f850517ad28e60bb8a3782e600ba51ad539197e132466344ab89564e1a519c09d081128c61b28ac0945f0e2c09b81c8945b52e435c4a2b823e049c0d74a2983be032c0e4474387f61d0cb8c842c944f0cec9224a2591960722511c7c30a56158a510d6d302b5287e25284e509ce1e9c0dc91c88f3f14943cf4a1d98920cdc6a24a1b83c204e40ab4a198b1a285e0d782b2942b0a944a6406380c6017c0e44a138b2a459a508d287141f4dcc2394a0d80825002505c7b3066a17649b491870e1128267b78f6b08fe3dd2503c09b03912816397836f2591280e20384050c3213e2500c6eb0e4d25961f584b2837306e44b249238372248a35fc1b90d7d26260dc8988832b06e40ca498b8372262a067c1b9019d1f960dc87e493ff06e4a0949fd83723a0a4d4c1b9135127ee0dc8d3893ef06e48c949f583725ce24f9c1b92d2d27c60dc96e293df06e4b3649eb83725baa355c1b90d5527a60dc967693cb06e497449df8372561a4e7c1b92de127260dc9194938706e48a049bf83725472394c1b90e5126860dc9356933f06e49d945878372161a495c1b91f1523b60dc9358912306e493c486f8372492a423c1b923b920f60dc920089eb06e427a4831837246220cec1b903391eae0dc918081ff06e407f47a783721e9a0e4c1b90391125e24b8c868f3f1eacad84799839e0d9c9bd929c8f23076492d81568d9306e4b7595488cb30cdc262950e8c0b1fac391454d837225941ea454b8f8e5c2a2a4c6972d85151e077811889af083c41e43ed866e36d20dcc1b91d6d0c1e0c282870c0907062be85750be906e60dc84d71d9a26844f2806b133e1e442a3854b0f3e15340e08ec10e3e165437f89c30d9238cc7068df111da021c3e98b471392030c49541c18372135c4f283ef03820fb41a085470a96196418343ed8372135c76687910a8e152c3cf8e910e461c0c183ce33038f12f471241c18f22151c2a5879f13be1c8c6f841b9a49a3abc4f281c70a8e152c3cf854d1d6e06e4731879907da3a8c24a82ef029e273c1948e891d22211c96b886f112239dc9f989bf060e130c6ab41b9933e3aec0898547037207042a4883113d23b1a418ceb727f6493475780f10226071c0dc815710620bcc73649e98ed6541a4f3c8130fa650fa4f2c99f1d76151c2a4941129b9278e152829693c315d42f944d79d9a4fec23d84d71cc5277e2a3854b068237c24eec03704663a6a4edc3371775270e1ed89c293b300dc026823300f127560128274892f125c64c49d1a57208b24e7ce91038e1e7c1948e8925ae542c54f49cd8b7a17d24e4d501293d271e346925c93873a542a5854d1d6e3a8c1f194c11cb52706a828df6937f12548de49bb8bae176c5bb498f931e2f7a4dcc337289126de34b927e936b2fc44d9cbed097e2fd232cc5470a9637c426483b589823882062c0c50cb20ed24d2c4bf1c75268e2c185750c89267e2078ea9298a267a4d0c69d0d3e3abc8fa8e88933f104c763499b898a4a0a4ccc51b2321265e335854d071a3952333c79d0f1e199c3318995930e1c8a4c8c3370bb227021a8ce9306a1263eb178bbe93171a44b8749898136054471149878dae1b3c23b46cb8d3e16643a886030d9623ac4168841076d15de9fa82430aed260ea5c82e292f7146c94849758dd61c8a4b8c7b90cf925ae060892a92cf12640aa496580ca507a4aec5ed0bd211da4acc17b0e8e4f44239835e832b161c0ca494d813e1874139494383b249840c94941886a10dc16341318ca604c249dc0d5005d24d619d9384926305c4297937e925f0764734492b83aa4b1a405d22b056e50da1ddc80b077524a6064802e92031cec3b7483f907e240216cc50f0ca60b62493c51b1d390eceaaa83b29247))) (q (ReplayFast.packedGroup 6 0x33cc67e8d05097633ea67ecf7f096e33f2679ccf71efa33ca7dbc127023e00ba749c2b90576037421c843f0882039c34b8fb68ad34db4b6c8e930ad23a927dbc33f1f47585c062cccb194e32cc67080c519b53e868f692d89f3f077c15d80dd0882309425f84c91842306c04391e69f3b130c60f4f998576037415c8f9918253e6e2208c249f33083496c843918393c067808cd7066232e27cad1f91e293c5e7d690b504823c5a7c5ccad25b233ba002c0050405205611e82311df91f5640a86e90fa93e1e106822910df39cc4374f7f898a3df625f8cf09ed7337467b84c919e53d5e75481549eab1454ac04f4d98f231cc28f8b6a9e7f400c11a909489f70f141e384fa9e4f0a047ce4f19a77e2dba24dc1bb0142126a786c2d706b53ba618084732395262e7d4827d207d1a4631d86350d221a343f58a910ebe262a771d04d04fa3ef22c7cfff05020a1c7cd41998b4a3b0a041c8cb146501fe00c807f0106163c0468199029e05148a3872691cb4fbc18045e18bc2239276fc2d718e13b4628c851716f13b367668ecf8a3a14545b74ecd992614445b94ec7a3ce49f2761c6ab0db5037634980dc9d8335641988db893e327c4b7784768de71bcc2e44ac38de62b0a75ed0051f5608d48524ebb847208fc7c24eb79fda08d482d40c5841e0312759c01900361dba758cb7716ca0ccc5b4495b92b628ecb118bde9d5f14046024ea980ca3a8e09c83d89d3f125c2e0431783760c5c74f4df794da05bc6fb4e9f83be34e2746c28b051a3eda5dec5710afa1b6a5d8c4ed0a6d0db624c802f01fe055a1b5c36b177a2ec41b68bce9d13013c02690109b1f43741438fde93f7470c18dd47512fd05de62d8ac118e5037634b80dd063605da469cc5b2d0a31ca1a8c33d14f60bb4932431b8f8a1bb419e872682ef03741a081770d2e039c06e8d8f0e490686121823d1f3e3b7a0bbc1a10d2e039c15c817701ba1f14220843f0b820d04393921f0dd63a24138cc6f18da12dc63941a181d21a5c07382b9087245fc0bb80dd0f8a110421f827906821c9c1a886eb18e631bc01684b718d905de06e843f0872039c34b87c506821c9c90f87a10dd627a474640dd887e10e415c86970d121a640bb81a104f203a407280e701ba09c4411827905e20bdc02182eb041615c4aed8795290e0d746fb90cf151218c4702427190464ffc17880430946082c2b889fa81bb09e413881430dee0c6c4698f3d06560b9406e431b86364ffa138c2791d4621920d0c17701d21a64344869701ce110421f843904e2068417882e505e63a7a2b4d47f0ad2082a752c41121893a8e1e883d30ae2518274fc2792432055444c8cc506b6545c4698cbf0bbe37c46c98ac11bc53a4e80c8f270476438a0d0c27901d2039c0d04a9b95360a3414090469537425c142903e91a7414c1428a9a834307bc0ac815b23ce010c0e295170d42082c6ab88d30ae215d409286f90f4e1cec0d08a35a14248846a741a1a4fa28d40d0908e9d2300542034d5788064ff420248d385d60d746ab95c084ff410c8d590b684e309e40bb80e901ca039c15c8441087245fc9ff827f05ca0bc4962827090cb2a6c146939484e348641af923d0e8e09c213fc27927fe45fc1c481591182479c17580ff024a48f474b923b10ca09c629c891882ef039c21c843f08820ae407286970d121a64074817704e221442e0827f1e7a28fc9ce83df1be109fe13f957324f909c61c5827911a60cbc138831b145e0d640b787a713d20c6474e8e9e93f715cca94431b8716050c37b81c906b21e9a138c38b04e227ec30d831a91a7230451742d19fba090c775417782ee0032137d6a52be505de07486990d121a5c07280e70572110421f84391d220cbc13c8177037e0e24a2f826f1d3a3a341688e9a82ef0cbc13c8e9311a615ec139801d02ee089c0e4888f1d3a545c6628e9f9d1a3a6a469c2791d260cbc1148e9d1d3e0d6439e854d111e3a3466288d29d3f0cbc3d395431d363a34255961714421dbc53a4e9dadb20a3478c4e9b98b631cc5b58e958a3a4642749c2710af6186c74987a69d2310e421f82b901ce039434b869901d209e48bf8e9104de0e2474a857b0d7e09cc1ac801d111e0f4a74ac20107a90d4677083511d1250541ac8d389d2709c44fd858302721be2748ce8d1d213a2677083511d113a466a7914e9d1b3ba41458a9a9d1321bc1144e838b721be25dec36506e62ef21b5c37106ee0dac6b6426f84e209bc2bd95f89bef37dc6ce836d1abd39de3e0876e9bef0dcc1b28d769bb71aac4d083008d6f1adc17d4d239aea348c6fb95ab1bb539be37883289cdb1bc49924633838618ca734d18302a9034e0da81c301a6056c0ab803f0111399625287a69cc7187c23b4e5b813609d209ed459027a4c723a2c7450e82257272bc59f0c8939563d9870e8caf049c32b4e258f3a1e3c391471d8e3a466a569c5bb2ddd06761c487a7033a2b4a711c7a1038a12ca6c4c7951b1138863f5871e9b6b147cb264d898c3e1bc26abc7472ac10c6e18d87a69aab06e41ec4d4593d648ea4afc1b907ad125e4af84969a73018c1134a0394062462488c6e11221348637887a69a2315f491d48d3a4fa316c63c88d318e532463df89ce98e30cec9924c5190de08b2624cdab0a0636b2617c60f15a71d0423b4ac7a44e1bcc23b40eda21e) (q (ReplayFast.packedGroup 6 0x3fae0d189a89fc748ec8e54fe18c1a395a7efc35528620b8a533c26114cd3f6637a93169faf15ec2b985f49f8b261c712416f82de25627e0c7950f161c7a205c40b286d3e8e9a8972b286d102eb95840a93c315f44f04fa1989e317c1b48c889f3f317c644837516dd357e1ba8d5e9f3b0064b88877708912ed65da8bf706d22f0a606c1b7032526ee4dd8c0d0bba2dd27cdc5db0bae319a7ccd11909164442655c5712e19299e1118476944f160c8584a0b8dca282a2c2c1b50b09235621d88d4811b0064046490f8a3a32aa3a1c68114cd1a8e3db86a288af1ecc22b47418032243a16fc74105bd198e3318742843304dc513406580ca086231dc63b0c6a3e2e00c847690df083443745b386ea16ca7bfc0e712d13dae3d992e09e471474a6f4f1b87463c6a77cc10d2df9277e0ec96648c1b18344ef481d84762072352c0190d493b9e2908c0a9d274eb46558bf099ff332466b4ab399fe3342233ce931566119a749d109221e122c7b64e77a1924164887910d0d9641fa2b3c0190acd26e64dc8d41066a36c24c4c097131139be19d91fc9cc737242908dac9b1b39bc0f88324882b1054b308558890312048834d77803a477a6b8d23f09f91e6eaea879a9a7f0f7c84d49a7990e269c62f4a5389ea006c5294d0b810607224cac10b03910b7e16f835c8adb179c3e2856d13290ed61da8e329a032dac63c837518b5339e5e683351741333608f815698b304e49cd87a113e12d9e62c8b6699873a4c8704cbd839e58fcaae86df18893166a9d837506ce31625b3cb7916ce2da2655c5230a4e38d2653c2dd06b51e665ec8dfd1b2e35c43db8798994b436c7dd8f2300564352607c775120214d2563cc0f1b3613146c9418183024872514d1311fb6447c9bc8f409337263c1ba897d86ce35da2b3c5671cc5083e62d8d15041e34fa41cc8391ced256604d8276928b445494c8a089217363463684c518ed225e2a78df1038f130c26481c6907f267c4ff483b97460dd469f48358f7a1f7a411c51b0a3a2f3a053c7af014e15623eac51b0a2a36ca247cce519960ccc6594441958e1e9a21cc7c10e7a39dc3b982e90aa248f215dc0f503be018c51491de85731f043b9425199c25a1466541818f2a2b1a06ec09d08090316356830080ff037415d82b9018a01fc60c87d503be110409b8c2b0f8206045b08367182e1cf416b95910872094419d928702f615ec31a8c291f3e567c7cc9317184639dc3b98c211076208c35e84ff112e044c2478c1e830300640c047d581ba0aec03f8f9b057601fc06e80c5183211046158c150032329c5b08367182e0e2439e87d5185215a619987bd238621848e385688fab0d043488a7e8883077c1ba836916c2242c60b407f888201fa21fc1cf0739060609b897d144d01fe06e807f0576060466b8cd3057232940ef843f199620d465880e7026e0cec0ad472986de32f20c0c2bb01ba01fc66980dd057600640c08cd90faa068c3468ef883030aec06e8019087e332c0628f7f170207443e282b9194a1ebc1b78cbd0e521a1c0c089448e531ebc15d80dd003210fc6658f7f170207441a087c50572329439381818dd633440c08ccc88730b5caec407f887e330c4cd807f018a0aec06e81a3087220fc67091e1171a341439481cf066e1edc2ee86dd2ab520fe661807f057603740739685065e3b9a21cc43f198601fc0ef80dd0576006415c8439024a25f44118f0112b25a146558d05196e33b42ee820f004220fc96c4cc380fe0aec06e843f13a73dac4e98ce1098e34124e9c4c3098a33924cdc07f018a0aec06e8d0b1986340406e82bb19ce0314664833703ae0e7442c91eb10c2471ca8782b913a610e419d899a998701fc0ef80c501ba0aec00c897d024a208c78096851a0e0da49628cc29a1701fc06282bb01ba329c6808cc9099210fc65a4cc997220dd46854cbb86ce3322653c01903be25f4092892f02a901fe34b801900fe1f561a087d492b333846538cb319b6470c1078fa080ff1f1406280dd057610fc03f8cb51f16256419783310e4e1bb465d49599a02075c3de950f23860d044308727238e1bac4ac4f8b81ba0aec0628d010f8a12f467f86eb06821c9a03fc07f1ef933e6092894281c3341c67c85152a1d01fe0ef80e100fd3dfe4be8f7d824a5c8277cc8391cee32e60018830995b1cf473b4a3dad0a34124e9c0c505720aec06e89590872266cacf89d2933732b44cd8a3c995b32b465c820f1f151f563ea8a86999b10e46664d01ab4a341a4e9ccc1198e266e4cd89d3172533fe5c4837519fd339e3db87b11a1525a6b478969206e08cc7ee4cb599ce0dd45c1495989fe34044ac8cc1250656545c94a3d995233a465a92d88ad3266c60f40c5818a0aec06e8441184a10fc60d8f9d01ba0aec0628ac11831031607380c5147a037415d85691dcf555c7804569947a423a1a8c351047a08dc7c143519dce08c477c40c58d2e1f1451e82b90576037421f80e71e4a110421c86930d1215a40628351139d15a62b493949e4b3df47bf8fbf047a3c927bfc23f04863b9a7bed0951f5209047894f3f9d263c9411b90169d27090c11c8ef899fb33f47d48f8304723efa67ecf3f047e08c480b4a3d85720aec06e8e93087210fc22080e701d21a5c7d1813702aa0bc4b6c936d063228f486d8fe11e4533ee3db839699e7) (ReplayFast.packedGroup 6 0x478426184bd19e13e5607b88c123ba3e5281bcccb19c232cc66f83312782230a7cac27f069a40dc069c0d300fe1c748b340d3857a0b1c0698f94a06f03dc1a682bd0032230415382a9223a01fc10091bb03be04e46ba81590cae027c9d84f958d0e0aca6bac5bb12bd28c63dc87a28e3b38942d095ea84ff1c741a6815911820af47ca82a5206e0bdc1758043024a0d6c468820b04fe4c948cd9487261228c44e990a1244259ea518c36b2c2e2a246f88d751b3628c46fe427f869a09fc780905393a6428213fc159206e3e5402188d1057a0a9438e834d04fe3a8c54d5037918203dc7ca903720a601fc65582baa0a7114c81bc71d1e2e0d344e982bd1f2a0a9438e81a09f2b1c741a68159118240dc77082eb024a4a1c4e98ea32a2244a4536923d197d3a8e6a789b90986131c5468dc68e3b1b141a6c1591f2a1c7439282f71dc209bc16395bd0402482a137c34d04dd1c76751871d040246ec09b920a8e3b3a8c7ca8159058e1a4c38e82eb20d51c7615e8ea323ca088c7ca82c7055a03dc34c81f102b209bc835871d0dee463c82982ef0b5547967518f950fe60fc2751cf951dc20fc40ac8043041615c475191e5058d3a8e10091bb08663a8a8f2c1591f2a3b8415e8a2b008623441759287024a0fc417b903700fe1a24159940f23ca3c04b5a51e5a12e02dc05986430e062b827cac0f702b22304b9e8f95200e47762de91dc9f2b3e542de88c101ee477615d911ca2870fa40344f9582b25cf400c91dd0bde0b1c15e80cb0bda453477884331f2a478c8bf914322ce25743678e24a3c739fc1188398a3bb477409c869719e60564b9e8815230147768dd911ca3a708c477d5181a3023ec28e7cc252d0a30628dec66b0eee035cb1b51b99ebe122485451ab937e11da803c383200d46a69b983d12a2e170c195514da94e573c15950dd816e02cc5644f459e8a4432825c32700ca0c927a2c28d219109fe81b8abf229a09fc12190dd1e8940deb5c8efda09640dc77e51a78cd6469a8b2c6eb07ad43761429068a0d74594137504b847208dc7a15037848608dc81b4f45a26e090c7a24281a09641ac14090dca0970a34142904aa29b3d141428f089e2f3c5c168c2d1047e45328d3c0d705651bd69b981c323e61bd419551a3a69611da8cacb35015e2f6255fc2a5057909be55f83f08343068413750b787e210c41ec426b84d642da742c2a51d09464e3d386bf0df146263788326a30f08dc1ef901aa3033bc41468350a2f7576c4335143857a450c16351618c2e186c4184a0f941e501284bd08f051a429a7d8d161212e0a1c7d85179837a0aca7c9c2811f2545de08382e2849b09348bac7bf0daa03328b3c2c722ce0af28b6d4b9272e14d28b3c0e5056545961f8919b0fe545861469096a2bf4ef48f294eca29b08f47a14e57a56e0fc240ac3791cad0e0e40a8382a28f19547915143819626127d9d00d1f6506860d08850a283018c98a44ada31e1fcc25684af0b8a5592801c233200544b612a822726da08a40a096eea2533c541f190a4a24f1954b3f438387063baa88fc7c5058d447634b82c6a12f3ea41459096a22718bca9851078d2e1c92621cc43176544164fb82e30aea593a4cdc43d08760b1a107c99b041d44065b387cd218a176415f50f797e236b41b38d7aa0e75a341ce94851c9d3abe49e85171d5d0afe8398d6b06de373a15ec2bd00fe0afa7cec69313e23e7416250e5a6a242aa78dc5b11e353f0623e841121e518b6016917f052d137e36a8fc114fd121e316848709bd42062429080a1c740847e582352215414682890e2a1c3366c2ec8d989b034eec64c4bb59b022ed4a338db2932337446f38c6d1bca364c3298990a1bf37342828dbea1b731e41ba8b6aa1ab378c8c88d92930727e44c194029bf3140428b8df89b1f364c6f4837517a512462488d8ea18b2d9c3e685d9177536066c08bb4a17f165c11a85b1237142de0d78984a16b1f9401440b981722fc2858cc831aa634bc26b8e08a15f232c06e50ad9b4a346c6e095ab1ad512461468490a15715ec9278984973319543298b98a13308d48135095a12a3f4a83fd07f21a142567e5847b1f9142068149119046a3f4a83fc47b218d41f60838554873f41fc87f90f5073e416283ccc8918be25ec64150758bb24902839cbbb179941968688f612092480c86250638eca1d7c69049838aea260a830c61129d5415e46584fc9b13317cb428c82932b1e746c449598b062562083c1071329415603f8feb0c8d414e4ff88cf0f4d282632e85c8928b1e843c9872689173dfc8264481928a28242458480958b2b147e54ca38f8e328a827c4e51231404e43793169f373e6c809504d9836553461487112241411e81890a0a087306c67285d919c540fe7b98f6988223da281ec5e508053e663158e34907f160c20144f189e220fa4e5c7bb13951c863df872095533e647b84615803614da2f2c615155111c6271847081f317942cb80f8a073273c628503387161bb43f249f18ae2515233fc67f13e140c685283dd213540060079000a03b0e6481350178a3a2f7a80acfd700513e6e2ee8f9b1b95404e7cd8c64a0231e0c99d4a918f7e2a42805c7eb049940267eb8e56996b32d46654fff884650aca974ffd9c461102690c38b1a413fe63e384489feb06147bb4ff18346593a7f7c6390de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175440e93c0869b034c1a687c704d203dc3a686971fae0b1c38e81e3086e0394b0f8657229e549c4608159145e08046ba973d2dba15a4ab591e310cb30844a58c1e8caf1f1c07b917f080e100c8b3801d09d240e22b4cc1b23c63bc2134c26901a615a43e386570f471c9434982c72c3e1dac323465781a609a4136c59f0d1a0b1c21e8fd70c8909a613485690e4a05644a280d303c21f1c65188c1243e270c0ad81350e4e1ba434886cd00320af4159865704da261a134c74d0ad2034c34b81c10e3a1a4446081e1145e056c09a96dd1d3e056407f973d2dea0af48b391810f4609a417182fa8f4720c43b08f7d1e491d364cd80d28e6f02dc0598ad68b8313943d3456991823a7c06981e10d22072409a8a2f2a4e0af42e082c70ad2191c4d187c30ac61d8c628914d0ae21be482a456981a61704163869103c2230474f81c91336549c21b85688b83034c34988c11d3e078434881c91336549c21a8569aa2e0d34517909710ca353a1a6c0d313361b1215dcf3d2351068698484a281a70af40d091bb026604dc0ef8201069a034c74f869102b215a415d85750b4e049c17d92b520f90aee0d0807f01a63a7c34888c1229a19142bd82ba8ad306848dd8137040201fc1a680d31d3e1a443b2875f0b4a31448a641818882060439b873b24b10d3606981a100fe191a0d0c1a1058d0a06378826f844647f20d0c69301a733e406982810d9a0d340ac872505de080417b921f04de3a7c0d088c106be15a48b390390f7e2d9c0068c2516c230649958c2a8ad323040ac80d305021c941a682ef243e0d7c8dd813926de48ac27e85690f7e14d43b94569869a034c14088c1243e056439291bb02724dbc177835f245613f413781a102262d9c2b48c2516c2308c0f287a28ad30d340d088c102b2034c140872505de487c1af8b67237604e49b7922b09fa09bc17b84910ad2325c5b98c631906326c64981cf0a4a1d322b4d1bb027205640898a31096e317c4d88b6e869b09bc163434787c63ca2140c26f01a606841a68347058e4a348dd81df22ce04dc3f984331d8e2a040d0828086c73aa41f8434d803209bc74f8691034205644608347058e4a3410091bb03be10cc09b8139069a010c10586570ae2027c4af842c868f09bc06981a1068e0b1c8dd81df0272545c7638f4520990d1e13780d30342056416391bb026e04e41a38ab30ad10d1e021820b07e215c4754426f99f2034c0d0815911820d1c2e08725243e09bc17b82ef06c600345b08c191836305c1b396168b8317041a3807f0342309c140cdef05010d1e069815911820d1c39282ef0e4a52dc375936f243e0d7c91584fd128d0d1e2e082bd054a01fc0d08159068e4a1c9b9927d05d61244613434783420d1c0d08def1e891746255842c8b8310c403f80d31d3e06840ac85d10e4a1b3490f87c5296e0bdc4e786eb147e09bc44289e90b8109be06986cd0d2209bc645c2b3057928fe2e880d3296e1bac374807f147e07640ad8135216e111251fc5d100fe11140ac80d30e4a52dc375936f0dd2487c46090b722fe007427e8725296e1bac9b78535140517460ac812501a61a440d08159057a19842e882b3147e0bac8358def1e7a0a04540d221183528fe2e881a100fe003461345d1857a06840ac82a5147e174417592871bde3d141a345d1947e0af4152829901a606841a69373235249f42488c29183655347ea91211e72448c815859b006e1744b149462869b0d341a34a3f8d320af433080d31d3e06840ac88c122fe0fc408f8cf1147e2a02613cae501622d822b4cc25185230645b0856918292a063d3921d209e27fa51fc4a5124f2a0448c4347984a30a460c8c15068e306a428d54102ed205609c939d2dde08b2069c0d30d2e20542cf82c72b7a0804b6e8691229a0af2069c9270d2e205442882c72b7a0804b6e843301a5214688e91bb02721a5c2e581a110a230946108c27183a307c3dc86530a2a12dca13485182b2249cb9e800c8b83170413885c110a20f7c51f426983e609a432b492791823a7c88e81df1e2e249c6ba8697102a1c7410081590d2207cc645842d013e195a645c697124e110a518cc8f16e228c4645492782b2049440a8e9f0bd217b4460815903421a5c78b911d08660af41548c8d062645fc0f98d71124e13d47928c24924f3bfc8bf81f31ae213d47928c27183a30ac32989269e4b29d488990ce9ae3160c6b88946991b07cc8b08986897b12f464684b9190512f625e84c318fd3c5e34b813923760b1a74fc1b7038a056a442cc25182a30845728c1b110a307240ac1592e7a172c34881a10d2e278418582bd058e08048dd813702725b7440a82b30c023a7c6128c291832305461081d7066653c240ac697058e46ec09c85f9034210cc40a917f19e3125c0164ab3892e1242348c1b525a10efe1df8af6869b12447d8890b1f4d09fe1e38068834309fc1a680f702b2230415e8f950e4a1b3490f82f71dc20a9467c81a11e4a0d8465f8691058e080415d90390f7e57f2348cf2500321a441b58cf083430af47ca815904fe1c9417b8ee1054a3c5c90f86cd069a03dc46081a1058e08048dd82ef207204e41b187bf1e4a0dac65f91e1097a2aca0d0c2bd1f2a056413f872505ee3b84152820d243e1b341a688c10f8a52dc4e786eb05de0d8c0d0903719e352dc3758f171e4a) (ReplayFast.packedGroup 6 0x54474a876b0eca158a74ac9830682513a4c1c14f1a160a4414a8e950602039c19d8151232e0b141c6844701ae356408389f91446260a751d2ed0cf13a560a8814f1a1601ac1488295065e02140408087011a0cec1a08301145a472c2178e950f86498c3b18847275e272c6218e9f81622bc24e5cbc317e62b5c4e58be09d2b342c043814f05220cec14a8301145a472c162829902a20214040808d029209e44f8924f1a7e3a545da90651f693a5600c951b05a214ec3c585628ad311bcaf085688c1b183401447a18f2a1e743d084409467184451943b5838e0ed2685cd0b1ae3039c2264d59a34e1fcc3bb4d0b80320fac07382c5029202140a88081071a1124685877688ff11fc87f4a2d945a5012685c611084e342a69fc61123ae033c4bc49a59c4e269471a40c58d72031423a4357813e0d5c13b4cf196b602c46044b17962e0d9c5704ce785ae3b7c3ca835c948708a4437873d041a39cc11482271a7221bc00e801f1485330e2098f3487c33cdc87883e12231293604d8a4c93ab186c1ab89d513ed2eb646784fc94070bdc48049b9975a3ac24d3c9b9134d266e4cd8a03187532d65b480b115d532ce2928b72988302bc5d6cce7066e0cc45d64c3b960602c45c64a8b95164a448ca42558d260952222c07f08892a3e15e8689056523b63da870684cb23b41328a8e9847168c1814c1f87f614d260bc4e10edd01a624c806896af1bc48fe4b4798b631dc6208c7916d624446364a07812e281a57fc15305652a3e47691a294db29b465a46fd951e1bf2560c6e922c92a5621381c895172a2c58d40e181c233621e6c14107991ade35b8382951b108c48c43cd81aa0f32540cafd2d0a2c0a539c02f01a20ff4050449b8386126a538c099039128fe4d086ab05f928c6537875f0d7e18ea501cac112b5266e05980b715ba2b04568495b970202c457e494ba0920a148674941a19e104c86548d18f2a1722168d25114e60d72134d25106ba0b741b0802f037606f4034425591a209a434b807f0032032c15b912d26da25044cd82552442353c09b91531182056408f938302b648ec0f08a0305a2081c17582f71cda11142bd86630e9a14d44ad894b1e81280e62d8b6b18da31cc95190db2b2254f24a5c243226109564cd869704d2032c15b894111a2083473988c10d22252c12a499ba1421a5c13480cb056e4db48238941225a23441068e7311821a446f8894b83c228bc69c4945a14a3c541208faa92831f14366921f139e3e1a468c2690d2e032c1f882b726d909b689490a084d31a5c03f82690f8a2514392921f0e4e1bac0ac82f71dc209b421d843513d223449108159118204944a0494781622dc24a0c7c50d2e1c9c374921f0032032c47d8a9509be4e2c5b3962691a32344576426d8d2e1c943e287270dd605649b788c10dd2487c4a2826d1282252c91089e90846257c27e81d9128d252e0bb84df024a34024a0c6970e4a056417b80cb086218b2468c0b1024a2daa136c27126de0fc421890b7003a06e40ec8a0309be14f2134c69704d210ec136952711821a440f08435145e056c6a79517244257fc15f89a7106b131ca8442bf93720cc419b84b91ab109b685091292d6a31dc6369527097631ba134c69700fe23440ac8cf904da3bf441a8445057e4a1c4a0922105d609a24a0c423005909a667c8268857f01fc15f483591a21a5c1368efd019633e40ac807f08620afc94382eb0c590afe75880b1077d09b60658cf91d3e1a4446082b704aa0fc421883ad04da125c447937303963e9c76789a7098a319c61d883518f909b60658159056e095467c88c11dc20a3c4a082eb250e0d6c15f89b90a2a09b24a0c1591dc20bdc67c88c101964dcc95089b9040e0bac3a6835b0a7a0fb4544926d1985234634b807f214223043488e9f2d6a125c5388865110a2dcc0588af2910b24942628c6690cb2dbc62f8e9519051e8e853841321451dee10385aa8e9b006427092748caf11b4850456993d611ba25ec6ab2e4d078e5a381e316aa12ec5ad448b9d4637ba138c4bd04e10fb65da9539098a034a132c26508ed0e0e17d944b06050d3669f8f1484d30e0c9438c6d18e6316c5b582d7255109566f78ea304aa37c444b95ff04d20cdc25c8e32857f09a45468dc7066e12ec6d6426d84da12fc25b9241252236c2136c26d17fa36e4a118d8284db0cdc2628da884d30fb472141e3898a12dc5ab40d397760afa065c0d3069a032c3e3826d0f45032e2b4874d0bf20d3413480d301ee0b1c15e81e30196549c460815902b628bc2ea86470f862504b0f95170ec6270c24545d5808623422b4c693069b195c2b4834d04d2034c07b95271182056434881e1145e0b1c3bd87c70e4a1b3490f843705ee270c2ea91668ef71a4446080d303c228bc134877b103b3c04b67477b8ad20b1c06981e102b6549c32b834d04d210dca8b904720864292245cee10916306c61484c118411c762ed8d088caf034c21e82c70ad3034c1a6843b0f9209a407b95271182056434881e1145e10d434482bd0ad21c9490f82f713860acc2eacee122fe219460d456981a609a41a6843b03c21a444608a2f02b610d4a9395170ad2353c3bd92208ad3034c134834d0876078434888c1145e056c21a95272a2e0af414c807f0cde3c548238c1b19ca2bfc6658cb319be1edc0e990a5073a)) (q (ReplayFast.packedGroup 6 0x290c4e182b5055a0aaca75822f885a111a115c20d1ce6113415a8229062e171411540c7818e0722115c44d088603a4a868feb293508761cf90c883b70f0c215842314b9002e10e837f043a002c0db898305220a5411589f1144e0fc400c83c7045e049402283012396023445986b908d607740ed8532845f47c4256822f26da0aacaa98301229207fc92c421d801606dc4c18295297e1d8c3b4821d24ba16e44fa8cc5058908761f8821d04570494774421d87823314224400b85220a54005830123960cec516400b836e260c148829504f2002c1bf82e707b600641f88a2713e214ec29e94b90abe10f421782c5043a48fc95b91f3056616342c89095007616744ee8f1f22023cca10ec38d078e049c0a38a2b144907fe3f98319095a08ac2e0400b85ce044c0db898305220a5413c863f0c721d8c3b4800b03fe497410dc003137d07fe3b4876305ce0f6c00c83f100a60cec093811f028e05340ff843d14460b14a648a172be216320ffc7690a6a07fc69f88d9058a000c89f41ff9e72068c0ff80031a8a42520ffc0db00760b3c10181ff1efe000c5d58d4508f617fc2ce41ff90321f9c4088841105a125c00090c91e223c247a38f3b0d3e182c1db40538fe608ac690400b836e1da43b186390c7e0064005925d2ba216ec7fe400b803218e40db87690c7e1e8424983db09fe260c148829504f2188419783f1075a0f141e089210d3611a429a94c30a9e10f41628299071a26a4326822b00163f4c7e785951f0a3f1c7cb8f1b1f9d002e311803b059e07fc4088819105a229c0058771099e014622f9024801707fc40987d310321f9c408884122d627644a496e1043a16c4005805300a2178c10d87b30dc219ec47088e71096201c443831108420b5462e929d16d91dc681789071fe5188e4b496df00760b3c1018819114e133c1678bab0dfe3bbc4ee90248a6714cc22483cd14e5031e0638121058916767fd900f203e57947f6437b86f6432a289c5152b110b3e2ce8597223107a66d98e391c1e264c5a841b7ac3607a414882cf036e1f0c3b885130ac6587c3cb8622836f0dfc3e387170ac606dc85a4991ac2e2642167c1e9130600641488295059e0b9c02281e10676259c2b18155004a45143e186a105c615d4a0142cf83d20b3c4c18291052a1884180835d03c25bd419d8127023e158c3c787c3176a432cb0b8991058a285c3f983f11bc1264621b843d1321188e0da862286bb0d741ad878b1c6706c42b14de19bd2149c5e94d9d9d3e2dba6c1c4371af3469c1624cfb942e0b12650cbc317e62f844568bee980b37946c98bd30caa300249ec9eb247d12066508c9e88f3148c2908b78859f0a4414a8479090224f2161c2cf05851206173848105ae3ba419e897d24ce4e7249ec47903d20a440f096f50ac61e2c1ae893d12fb25f41bd910115a7442c242911892fb432c8809110927b5bd41bf467f8a42148c2848c0488ff25f46ce4479a4c607a218dcd5905890b3e23c847f08f2443a0f4c1e913060a44197833b0682586c18d82cf05ce28b490c8e930522188491791850ff219fa167c31b2c360d040f4832f1d260a44310928f0cfe1fe4767873b0ee21e3449e851d059d2696751968c859f2f0c5f98bf513664d3c167939b17a60f045f0493d8a3a5a145e1467f9b5a38c46418e3321ee33ec2ec8ea28637586c1a0833b03d2260c1488295065e40ac1bd8481028e19fc49e85190a2e3abc5e78ab5175e52e486291c3098a0c6a33fc37b00320a4414a863f0c724a3c28a926d0c425b047ca8f490cfe1b842918bfb180e12ec2ec893f927e3952442cf19190502e63fc80b8900b14146f044b3a61248821bdd0c9090a43420f4c88513060a44197833b0682586c865837b05ce28b49f1921903d22ed46c1836115a61e5490e89a513660dd425941e9ac360064148863f0c7248bc8c2924121ee521456984bf1216387c5f68da91af220140f4490b827212c43c68f0086f72214865961b06820a44197837b176a360c35a835d0f2a48748849191096736c425f8da886f70a54180827913062214865961b06820064148832f0e9618fc31c928f248243dc1bd84bf09662fb46d483671af112ce0a3834106760cbc259890b24e64974758ceed10c9242e1a096c31dda242a6c1cdad17e20dd471a4ad3aa1e3ddc0c28bc2910b586c14882c321960a5413c88850d6a54e4197833b068228b41f680d3226a1b0c1bd488593060a4414a82790e9618fc31c8ad305861ad48658019065e0cec1a0902b145a051c1bd84b7098a221433f8d8317fa0d9c6dc437ba0ce3f6c89a950f211208441a2881710aa0dea569c6390c7e0a4416186b52196260c00c82952d820cec1a0902b028e442433f923f0afa278475887f304520fc415a844c8cff12cc7638ad3138d12ce10687f31ce612cc3c6867e8d6b52e435c86b48587442416191148d6b0d741ad86b52af140ae19d8481060140a62ec86789fab17648ea4f958a462f227bec5090a462ffa49ed539297224f4285cc0b0a162ffa7a2c01905be0d6c2c691789e8336b487b8e3113ae382250cc2df05ba286279cc2c51ab21122794ce931dd93c968d384489e2f3f4c79b823320513c063ca879d088112061738a2d09013bf695c82269d8f25a4758d0811dd93a561da8df09a1707549a04c57821a315a4c1c9831a16) (q (ReplayFast.packedGroup 6 0x36c49818d7e9397078421783628fcf497c21782d106fe078414a800b144e27c400c830328a2049c08f853b06c6020433ac8cb139206bc162436386c6056a195d4030d410c463d9867485a318fc00592630f8618e4295842f08061d8c310801905220a544f782fb024e047c3f786a1257e01ac04082d1058a0e3419589f70c9a1f9c32b89cb01620c423f3c9a713721f9c52180b1138d290e05883bf144b0cdc19a8b0a93df49bc0ac80850d410cae09b86f11a420ab419549ab801618fc31c80190de20a4414a82db12420b142c6822313560caa4a4c527129127a6b2f8acf16320d9c57140a182da028226bc7f30eee135a4eec1e102a927660f08898938f2c5c59449c3953e43224c9d6250859264602e83eb23911ace2e186b2931f37942ec8de693073aacb4649498a22392a49fc75f0eca27ba090c1210c1901a6034802e927b1e0c6c2493b9da22212483cab7156a14642928e5091cb02c45b148d988de472a459c7b30cf522b65bb881381622bda029c9eb00a52016173972a8ff315743f286408fcf41fc86447df9a7a35241b38bae8fa720146f44771944e27c42d297112c9e10b2134c75f0eca1b4413440b98ff23df405c46f38a0614745eb4623a47e53242be8a468c1b06f40da81928c17381c5a48dab132638aa2ffcc891906317c99f8b6e8bc70264a5145c1a97251f420445b98bae24fa23fc98f08fe357c1a1836f131d16766cc8e0306ea2f6a2cac6530caa35845cc83751a5116461d694ec8a673efc7dd86ff1f8514c62178e5689af4db4113912f00be10b2234c22710ce4ae2183c3071559009e01388e488bf034449d44218fca5a043d3441ba01e08cc78f43c3820e27da1dac6a102a90e266fa844680170d04005435da576530a16fc3b5112e083e26384b91c85002e1c483db0bf2002c1e285a505d2260c14882f503360b7cb0b835d041e501c5da9101090e442a16fc00b05ea0e244c1832f07b617e40019617078a066c2d286bd05220b7c36d87cb1d86456432680d307da57d43e642df87b617e400183c50b4a006431c875f0da21d9416f892101d203940d186bf088248841da8ab9090d0e2600583c307110f163b5944e841f0064148876b0ebe1b443b289212c3e21bc10743c3a89e0ede3b592628713002c17a8983065e0edca2785f90b4a006414a86390ebe1b443b282df124203a40d1886f20c60e246f8896911a50ede005944f05ea260c00c875f0da21d9449093e3137e1afc1f843898b4a00643b586d10eca0b7c7f884430336248415a8a4307961bca16fc01905221d7c368876500a209a64378920845f2f7425d8bd4845753ac54a421d8f4212c20eed4bf0891063e0c8818f039106de7878ffb04663e92063cefb046a3cca029d25909ca399449e400b836e014c00582c50522111c11591a68017014cb6182b500a6002c0db89830522188419780c7198a14eca5c8bb52c2e301468f40c7856a014c00581b709fe260c00c8291052a1884197863f0c721d8c3b481a3043a38841158cc5045e10dc295899100320cbc13480c707120b7c2209192818f07745db8ca1039e0d9c0638d7c84d300641978ffd076e4a3c13482e700890ede0ee8bb72482301465092211bb2073c063422f89fe14d443294b92db225a487b81ffa3222b1a0eecdab1a2e358cad58d9e818f3c0c32a86531a49014e0ff81b713060a4414a83b7058a0e3402989f10c1a0fc406381dd085e04947ab40c7858a0e3400c80512aa61fcc0638ee480a70edc162838d03fe06dc4c18019052218fc31c87630ed252fc02989bf138e1c5c117405387e2014c02843b783fe260c662439f9a2e350426b8d9e86232c7c6008b4c83ff002c0db898305220a54188853d0a76157421e842f29720b145da838d0c1a36741f896d903fe4ada188c00b036e0cbc3b1876906220b141c6839f137e0d044e3439f865e06dc0058311058a0e343b487630c7218fc4c1801905220a5431083f100a61afc8d380511242157c16f8ea902aa049c08f8a170c9a0e7cb6c8d9c873f0e2c0588bf31786074c781438b963e2b5c1b38b12862313fc00c82910c420ad421e8433043a14d443294b91e8246446d78bc31a2e35046cf87b903a2488c26b841b0fbd0b5658f8b5106ea2b5a117c22f00a108761c5863f1fdd083e6c1844680170d04005418184663c1a028cf250589002e16a800b036e260c1488295065e0cec16782e7024a06042fc8291052a188429e853b1b0652e422382b500a2585c5b380d3098e25a2028c5f9043a0144b6c8c7518b6275c63540518bf2083c02880d2843b25a45a3418185224a3c3b487630c7218fc09285f909fe006414a8621043a585c1888d830a56111c15a81a3073e131c25c90ad000606047238e151a6e22b471f439f800648840c089e8862317e427f8311098e130c18bcd871b8e0d9c604431192d25b0488591911f350876148928f0ed218e431f811f024a044c2fc84ff00320a5413c83110f32360c295844729860ad40d18d23043a12ec00181811b2a31bc5ea8d6f06ce5b6210ec00313fe0872188d191158e25a462d42d5801608ac0db42cf860228b48e540c78a7a526c0c880c6845f08347398feb13520ab4162422b841a39cc19d87f30456157c16789f1045a08a402f8063056a0ab4830822e859f15742af87f3041a39cc31c87630a62) (ReplayFast.packedGroup 6 0x11c48e5898f163126ce3ba89d692b301fc86685df131d0c1e1839616876b07bc1788966810f0cec219843d010e01fc005827903be0ad41da80e500320a5c8bf847301fe051c17a81270392026c017895910ce0fa4064495987b63bf406d8d48891f532491f817b12b111ce44c8155243204cc493847328720c021dac1df056a0cec1a0807f00160cbc0f7820505e60bc44b388992632009414783b507e621948e589f3091e138c3ba87ca90cb2194858839f2d0a464428e89b29aab00644b34d49a3ee350266ec015080e249a60bc0190b56305a317c62f19b924460a3891099bf337c25d8ce49a83407473f8e8b162d34869428e5498ff2ed49348d52986731fc636417798e62dac6198c7502ee3bfc32a91271e46340431085cb150d30a611f823d1e65280e14a8a02865b109404e8d21065908de807908f046e3c7a60dcd4b0662364a522c09b065a186c5224ba99f3625f46144aa993762dac5ee85d917b5275e8808aa9176916067948d8885ff11cc17f45798b0215e42fa498fab8e2ea44c7462f8c5e364c6f28bd31ba20dc44eb413196d631ac63a8c5b2a8204c460d4d3f8ebe1d948c94c7f98fe321c642958518f534f6a45918c9a531fcc0d1402ba1a63c847dc802b21ad348e04e84069a4313cc2044aab80fe110a317ccdd0c5e37920d1c07f0346459a247cab92bc23512128c48f04a1244602286a086ab026c083835515551d560bd93508753041c1aa89f681c30acc0d180e10eaa24441d44673826a19cc1eb85810d41311665f923d14d906deaa8803b036d30c661c929116d230c48a38c64985731cc6228dfc8e231c44615471d84624092388d0430e221c72683d6d91d9a432a664c4eb01b93016630916e874f01fc0168c71180a49f20dbc1b7074e3c5a65ed3090566469cb104cb380723b72650d11708264442638d11718c3104487c4307860e554262ec99518e1304638295fa86e733241b983711821312641e85f8980b30048c88c0498732dcc61c8c63182a325a4bec97d2d0a30024bfc5d71d5521464bf88512afe3bfcb428c6118ce3e6ca784c019f3643824becc45180225f2622c5dd0bb237ea4bfc85112fe3114a428d5a92ff21446228eff2a9e3e6c4bf8c66988b32645b98c63192e175c65e4c2f80323a5c917938d13e211da614d6851b0130960068e851d3930866148c21184a473a615cc290e22306a612c4bf1849306684991012171305632a94d0980b49f460285d9180130166fd8e410982393a600c5db1bf904c60e7813092ff156ca7888bd188a23e44bf4bb78f5e156a5d7cb23164a14145954b999b6a58625b1c4ef080923463b788d1182d2d262b8857b1d22082a5a3c08f20b92c6686691192106416c1419116962f3cd42088f2a957b141455e8daa959f1f54731450b8a36142a550cf550a42341a538c43b0c8d244660c8c1516c230ac4888c2894a701442294a37824a14f24fac0510c8d27be29f85430a8a384a49dc93b1966326a4e5c08112cd18de00d87eb13e91806376849a8a17140c6e1426984d2142a24ec35b28fa28da1a9c16306a50ede90c9496871b075420a42b185622a82140ced91eca09047a7405180a206d6349800a820706d40e18a2b02ad014634982810522040ca2781f1076e0142140c281003218dc162838d052212742d286d52e5a27c4b2794030c1e3ce441889ef139628ac855449d803218dc162838d052a0a4418182fb0e4a389408f859f0bd2294c27a8a711e710a0600c8637058a513411082ab27060a04b6486ed18e20a5424e82ef159d127622483030e4a049c24e860107fe00a227ac63909e9294e3088a53280529c632087c720664414a5c934b14e214ec7194b138f8e1c9a580cfa120f12b5e1f78158959f05641f58f9c8c6f18dc26ec68d09b92ade26284bb17f5252684890b3275a54e2090c019024109a628e894883e307c41344ab581363f7a365c3eb1ffd0a0e14186ca86af18741ab4a018f8e2802553c4ff123112760fa849c84a71e04129412d8f7204b209ec57502790eee1d083ba950707d454148dd8032237254fc7bf1d652a565538fa68a27144c624450ba7a63abc2854a738c9e19444074a71985e4e5a4d5c9ab157e3bb24d5c9ab1e4e3b8a4c5d3e31485040e08182c68937126c194479394e2262a300c0190c021e4a538c2871f2529760588b00948f27543d34a43a4320fc444c8d548eb31f0c295875893f328cc53889f893570a1c77141038016040c0ec8cf92c8204940208081011925f672796851b951f9e0428081005d1e863c687a08f2711240f4c3e90859040e14a800b060607a4081879300160bec16b87e71356040a3f3c37f0a7a25f47498bb521251e4e08181e900160bec16b89ab06fe14f44be85ff1d262ed47de823f21990a0631c863f05022482081c2c50f2607a40058103144e14f41c1951b0172428a081c38d0f2607a400582fb003218e431f8103052228b4850890b03c602c44da4793858a269c0f4800b0206289c29e83830586097435a4103871a0bec08192b5052228b4161876922da27dc33ac66b0891182e0ea95ae85a30fc421783d8852742ec85986ff217107a600582d1003207a418182070526500c4f741e980320b444f88a2706fe002c3f38793139602140408621023e00bc8a2867524b214ec161842f176a2a2430581e91c1a)))) (q (q (ReplayFast.packedGroup 6 0x17e47eb85cb0886199c216809f07fa026c14b859f2016405204dc53505d60bdc93d947d049a0b0c5da82370191021e045802b010e10dc0ef91e702b6545c0ac8127040204cc09b807f056a089c070809b0522006435094c30c22288ca5c972d144e0e0a04dc2271dc20564093809b0e4a5bd490f84df05de50e429d8019052e3e8c82b40e185ee1c9404d8a352bfe038415f834c81c3353cb5a409b986628d441a8c6f097631da043c02b03be022c03f809b0402077c0ad91e7026e0ad41138ee104e20564093827900fe036c22180190eba038414886730d4248841fe8177010d038614b809f0059026e0ac812702b604dc8f3869103de0bac17b927b051e1d74a3e86a10e4a110c1fe80b90a6a27cc3ba82c3134e3062045c02b087a10cc045809b02b2049c0ef815b23ce230403f82b501c217a42f680190eba0394148874309ea0caa072c019049a0a5c29e917f04c6099c31184f7130e0b0c05c8bb5219503860ef82b502b2049c348815b026e479c460807f0616278455c8e8301c20a441bf874313520d7435040e1852e45fc49340c998623b3c61c409b811610cc21e802b02b208040ef815b026e479c460807f24160d8c1f88f591dc215c42bd857d0b860ad404d872505a6487c177972d06be0a5ca1b80b596ce452a04dc4970c5a0a443208c2f1a7e0e0a045c433087a00ac100869103be056c09b91e702b201fc0f782eb05ee010c3ae920b24f6022ca3e82b5051e1a841f980c90b960fa404d824d0a7a02d407080e502620e7c74990b102ab2ed4948413186f654e43e68515096e1654a6f80ed974e0cc45e240e58a7a1e8a070cb6718624eb461c40b58a7a252405a80e1073e3a4c1988c7e81c30dec8b49538816b2d9c864409b8b960fcc147804324f60bdc175811313c20de455c8403013626e44d38a9503a2148c161853d14061ea42ac88bf11c602d426284b71a6e475472340b5ad56148c0e890e9001e02d444a9059204243fc34f830d0c0616d2064c3db02b604dc8f3869106c61c942be8ab9013626e44d38a9501da125c26284b724d63cfa04dc65710c9021e05c85351dda125c514402b81ce01fc04d96c301ca026c04380c901c210dc015834103be051c07f832f00fe04c4b0b8a2102aa0634143828d1fa2191c4d18a2308ea42544c78fce831b1c4411784c7199e33d45c3818d19d108be66b8d09172233bc0c6c1cf12d9060e9eb8ef92911055603f8fcb050e1c44885413183be051c0e4815f02260cbc03f8131067628840aa81832db232fc536873d0f861dbc310818d050e5b7a0c6cb8319c6332c4d68cda83071fcc2568ef927ad055603f81310c5e060caff822f02aa0dc466f418380fe036c7bf89632612163c652871119ca2e0c6718ccb0306260a0aac1cf072a21844038523031900aeb9081df1132026c070843702aa545c06480872d5a077c0aa88992a2e04cc90c832f00fe036c098862f1dd20ba4a1c8c450056329423e828081c30d0407041a38d7e0f5a070c0e503be021c04d80c901c2051c0e4833b028e044c19781df1442068cb0b82511bde274c1438ac50fe65b7a128d2211f961fcc1438f7f239d068e03f8e9b04a209f416f81a31bc50b7e2398ad284fb274c74d89ab03fe14d40bd879884a301fc128858f12c63dfa070c32f03be22640aa81372e4203820d1c51d17a5038603f81a301c20b7c2598f7e81c301fc6f882511efe25f44b18fdd04fa41a2064c09b010e077c03f82f11132055490c80c9086e545cb9082f1065e0bcc17280e12c2e488455683e1030a122464e8bf481c318bc62285de81930bc40aa813711325c8419780e12c2e068c06495b72bfe225c1b88ba48347125c42840e19d3637c4064c97d2215026e04381df00fe10f421980e107d23f841a0830b06f2039406482f1028e049c08f81c91a46068c0068963013624a20d1c919005a14d4273948919e5032603f834106f227841858fe103be22640aa92191572460c183804512ce032409982bd1222068c50b84030a7a4e8a183ccdd22e10386219843d010e0cbc0ef807f07e20cec3f980e5057a0e9c183814705ea07240708647134645340d18573013609d40bd95790a6a02e41618eb081c3047c09382bd053202ec1f8833b0fe60d0419780e1013600bc1e383b5184233cc7bf43b5984a2aca070c2f50b56047c09382e7057a0a6405d83f106761fcc1a0832f1e8a285c4c2800d1a521e743cb906d146e1aec0708c5719e60fb427d8d06860f0af414c80bb07e222640aa92191486011409981350afa32ac2df802f15720c1a1d3c2f111324864521857d169232ac55c8926860f459c064c09f124d021e073807f010e5b0c19d834100160cbc0ef82b5076a039418382e7028e0bd4093811f00320a5c0e4809b005e0e9c7d18919086e15740648229225e171452240c980fe03241e683cf182e14ec0bd848f2c2e034c5da9101098e2562247c47f22950f361e896210b8629121d3caab1f46135c1e6848f074e1dd41618e950b010e9e27f83a692b344dc208912a88e72aa461593f718010c1e03f800b010e0ed4b6186c703be0ad419d827901b622640aa9219008a34e400c82970932027c0458473086e545c18386c701b63502239c1df08e50ed603f96c30682002c0ef81ef040a0bcc17282f1076a22640aa802528fa0a3c35089591366) (q (ReplayFast.packedGroup 6 0x85a2c7c041233103ee0f78207040a097c07d8a668af315e414a858f0baa0bf22c7c2df0af1160627193508af3003c846437da7f20d14419885506f915a621183f086ef312cb428c52819b1e3406641dd80320dda064c02b0192168c2cf86970b4215a41bf81dc8ad303242f68697297e158e015844c83bb474414b9351058a1ddc0ee44f780560142064c697024a066c2b483b701ce032428795d3275e1efc2b18a7f09ee1e5439e80892d8639bc55143b7824a0eda2b4c1bf1819032602880c88ac71efc00c85bd2832273455284e111ba01443738fea8a1f1d9c3b086d5137e17ca27dc28f19f513de00c884514fd12f63b387610d5646aa25cc7b70e1112d6ac988d889670134119830c891f32f43bb4473887a0142236c68b201111760e185d08817117c205879a88a700ac229444588ba1c143818fe6888700ac160441fa4760b0a205c79d119a10b21fac76b03310f967e4847d1ea10f863e085a10ebe18d43408a6f23550ed602095d6875f2c4c47d87ea82cb0594971439f941a032a170c5630f92111a127c445088504ee0158acb05c22e1c1278b8d07c22e3c21d87c91706102c5c896f5086a2e141cf83f507ca12e45c486eb043e2e0409d81d307690e7e1f08b8f170e093c5c6840b172210d45c2843b17060eb41d7839e88172e1c1278b8d07c22e3c21d8b83098e0b841fa83e716c10fd643b87f700562b2c1fa8b8501860b845c081d301bd0fd65c3824f171a0f8421a8b8e87c319bc1d3c02b058d0b86035802b15960b841fa83a701962e4c5c3832f171e1eb41278b8d00562b2c2178b850c564ef41f088e887eb0b845c78b87049e2e34035802b15961f0c5b080711706497c217852b01962e145c5832f0186194c1fa841f11120f86431895117010f5e4bf8950872b0fd497a42e1970e093c5c6802b159610ec1d3424f80562b2c0ea854f049e131425b84c317222e245c186eb13da04e492483ad170a030c1708b93154258f43298b8f06825ada170c6eb05a5093e5c082e116fa00ac56581d5049e2e4c5db88c510c6230c5b042e180562b2c0ea824f17262edc4628863072a2e4437682e0872b2e040158acb03aa093c5c98bb7118a218c6868b60849f2e041eb8b61049e5a1445c833711560e545c843d796c22df45c083312d090e56932839519221cf439d8b8716fe2e2c35c85011236087c5c442e1970200ac5658b9305c23b7c5bf43cf8d3e03bc54e43cd8f5a18ac9de413b80fe2b2c1ca87a70276388c5bd8b81075a21f21dac72b09fe01fc5658435170a113c2728b8b07ea136449688ae872b0e54344802b251a111a1d3cb8300e22d821cfc9ed17110e563c7879d12c20e545c7865b0cba10ec5c6839f17225adc4638b87065e006c1e6919117010e7e1ca8b8f08760e7c5c64395970e00ac3c783d7171a078492f866f076a1ecc1d38b8515961e741ca83cf0a5659749cd8139243a2e2c1d683e907ea457c4b288990c424f94630802d0dfe43f21cac66f076a1ecc1d38b8500562b2c3ce8b93072a18ac9cd83ad22bd0f5e337839f07690f3e1da8b8909760e9c5c287a50f1e497c0f0852b2cba2e2c1fa8451224a15a41579698872b19bc1da864d17261b0c1ca88e10c5622ca1e6c4ff24be2a821cac66f076a2e2425d87b30dbe23e41ca8706876b2e3c1e683b5170d0f365c78b910f2e1e3c326879d00562b2c393832f17022e1c3dd81d312a2218442f888711c60f345c691911e0613fc9a28aa0879b00ac565864d085e2e14061841f08224ef21dac5cb00562b2c1da842f170a0fbc065832f29b62e021dac02b1596172c326879d171a075477b84b717120fa49cd43a78cbe19ac8d7802b15950e7e5c38515170219645b043958bb22d821c3c61115cd0dfe1f485f886ef211453e4373906212f21b8ce252ba10d8e64d8c5316e60d7e25a9312869b4424209910c867324ec442432b933e51ca107d23b247e04240ab41c79d2a37c40e3820e861b00dca1a430b84ea09cc0d789fc85bf00ac16f4089802e007c04440d980ae0362183cb6b01622bb216fc693057f06d4163428181a611fc2638bb484530c64114427d98ca543c64b4267962e090473f42638bb6394a128c25103163fd2128cf63030e436211bc50f1c5e2fba117c3731b9e0ddc5e64201947a335a0efc62b0b7106de873841121dd06363948cd882ef12942e186b10df104c6ae988d081cb04740ab40c98bf23f5c2bc859f22e640543f589a88057039c015409b92fa2ea4469402b998a00aa045c1331999021e1928fd9264900ae00180e7005501ce39e87c30edd00ae01580cb03be00ac0ad813723ce23040ac8691040201fc04580870b9607047eb8d752dba17e455c81270af21d7404d84372dea032403982910b3e4054617876b070501ce0ef82b502b604cc09b815900e6401c07286d505de0a5ca3e840b091e0d348c38b1681cb3bc437d827900fe0c4c9288a7f05c603840db948c81c3401c2369095047a474a039c2b502b201cc36a82ef052e51f420580b480e7077c15a86fb04f2479c03f80db062647dc9288a7f16ce0384aa8803b00e60d341018817109a0ce407284b916de30d460a8c8481cb2dc461b8c15191d01ce7978073204103866368c75287a31e2064c2f7040e1fac9e7409b82b2049c03f82010d22077c0ad81372dba0ad41c3875d070e) (ReplayFast.packedGroup 6 0x170401a800f01de07b416f8cb30722046c82e83050ffe503c3f990fb204e0e8c048804d0fad02763a88185051a12041be84110912119c8e590f50b024162047c8b30b82023c0008035001e0b7c17282f301de061408a87fb105a4fe482f88eb0c85023e16f82f32235000617990d10b82000404790c307be4322047c00107b622cc04e800f0b820b7c0b9803505e60bc4b0b85bb02324dda000c8b3001e170416f8173006a0bcc178869f219a168c00085bb023215e2000c21307e60004459800f0b820b7c0b986a1006a03bc0f682f305e2430c1d0804f0bbe0f3ca32874f011e481c8658169209216041c942139d4a1a82000c8b3001e170416f8173006a03bc0f682f305e21a7c86681190f4a2104a178001237e4322000c5a3006a1ff43ff87e30002028c34b88d124fe16ec8618e8907421f5a000c305000201d410980472dba403a34fc8b3001e1a7c2e043938726431a3e8c23b14251a8616f90ce823303bc37d85df0d4204623d2c7fb0bbe046234fd429219117062e0809d1e3d17063d288b3001e027417985c11e6e1a7c0778e791e0d17063d2809d0b82104c79845c1813a0bcc79b87a5013a0b7c45993e10b823cb23d2c09d05be3cd22e0c581162d120601c8185079d003e00784808af30fa42fb448185be0b94842400f85ca003a231c48118f10e4e0788d3c87231a7c965434583a61b842ea430b8fa20b120b9c599219d05ae01595d71df22792090c1cf28dd03de0b584ef24ae454204ec0f702420b9418585c100820bcc17881ef02e6000c0a88345013202745354345a3960d14017805d11223be40cd8c56868b472c4cf846709c646ca185c28f01ed05ce16f830b219e0b9416f817306160d1482488b301de00e407b82df01ce09e417282f31cee04643fd8801105a23c4a91940905324f9c58c4345801e41da185c17311660b9418587510b3200e40c283cf001d0c2e16f905d02e60b7c45982e5196642120b9c0f705ca0b7c13c88b305e615e407790d102e641bc1a28039030a046c3fd882d1082118c8d04173a0be03bc01c818527f24e4408d412185be22cc17988e90c8603dc147827905be22cc172914b02424214208907a82430e4c141839121f503de46c8041041615cc19d929f05be22cc17282f303de00ac1a0814902a203dc1d3830b118e0484961898904ea1e944fe86fc82430e9c15e86610de2285c8eb812102e63304474c643091200b2463c3a7057a19840a88041041615cc19d929f05be0bcc17881ef118e020421d808d0f4a285c0b9888706d51e9607b92c30f490c2e15e86610056010407b820b0ae64a7ca9283db232e02244f28a171cb623ac1858cad11d202cc3ed48e999fe190c01686ff18092366a9282f305e2177c46c83412192433486886ff19ed238607388d291b30b9416f90cf129623ac75248d387b6575c4e148c780fe0104105857306764a7c16f82f32332015c07b8a6b0de2396c6568df68b4f169c14a8611294922ce16f88b305e23dca365c0e7232e1b2a459c8e111b2234c46388b305e60bc47ba82e511d223ae9a8972b051e48aa474c0030ea23d6c209837d068a0a0c7b7817f295e4a9c07584e328ba596429a853b0f8627aa470c2f105ca3d7246cc2f305e23dd4172869f001d234e1788f6891a3168c4ce48c785e23d82459c2f1051a3d82457c2891ea5225e1338c60912b147409d48898caa0a8a443c7c1181d22162be938304591f9623b84e10fca1dca43ec0ef001d18c62cd88931116206c47582030c625b6a320c52f0d710e46077869f0721185e2ae87670a7913c6344844c837f06fc278413d8b0604f20b4c73502d1143600c8640843b185c10e41658a1a0592247c0d7091d214e3c588528edb1f0c3b647f787d61fda1cfc2f3073d017e02f8ec888bb1e7422e487781a25aa20b9c173194d219604e8b628563017c158477182162ad2305c1d70056182a096c1d50259162e8e1907283eb07d450c449babaa126a184c3090ee1099600c826489e306c4278413d8b1604f22e0d17d0b8121563e08a3090a71e5c4ea41f383e6299a282c72d0a0a1362428c02b15c911ce2398a708edb1cec3b6484da9ea1c22422d0dd184d20d614884528c8f0d447c646378f7e18dc548400b8016191a1eac4b1095e170c1ea483390661ed43db8d96906737f43de8d9a8e3b1c747e748319f6e0c0a403d21f0d9a187a3fbc4232a5d1fae07380508f5320f406547a5931209d404081510292290223ac61109c65484b2c802508ea27fc2ba87690d1e500a3cdc04f283a4fd23ccc7990a4e146c5ec4799a02e37fa3a1d55f02291cae8cd8a8326e51ca698491a72c6232f2193d2b7064d04fe09f83248e231f14391470780560b12378ca8f058d05a60b4885287c316941f0893e8d434b049f646818056111a339ce5b032519b693b81d90032525c9da87e724310f961f28fca8cb700642c3875c8cb33aec75e421d855219b20c0c1811fd9071610e81c5088119361458287203103e601d823501f1190651c922e8c5f521c37842598d2e168c4e640098012011c12c829923bd18b6015847508de496404488988c470cbc4cc42298f2a1e34437822883bb01440ee45d58f6e0cdcaad41dd8daa077454345d18e724d8a2dcd21f0d9a40e22dac185027516ae12a85f88b2b138c8e5433d8b2e279cab34217867a))) (q (ReplayFast.packedGroup 6 0x3ad2294c52903163a62294ce990a8214fc3a98529116a206c1088e6a90f339f47538e9910f223ca4c6c7c712e921e643c80949317151429f807f087610c40288cec929701741f5858e8b6f0fbc8cc44bdadda516c00c97270b4216dc25e48738866014214dc29b19a51dc6009801d13951b9e4a895ed29d919b6b55802d0c86104423d90f28247048c2eac1d9024a19b21d8c03d235909de00c81af04be1b9a0dac147028a032a0c9c34108a9048ea5f81d900560edc091814f032606d419d834101120e9c3e4868910820c04a358bbd0c1a19cc92786f0836b0edc091814f0761064e09181b5076e1dc4020802b052e09dc13082c5076e048c0a781d904ee52fc3b88041068251ac0c984350ba91d0e3dd96ec84ef07641db88730ee2010414b8123029e4b140a4852d297e09dc15b82a90e86252c0e087488e8700ac0ec83b710e61dc40208297024605240a792c504ee0adc29693510062022413c817f0d8e0d04062898b05d226341f294f7103220043a1903e931b263c638498b876e048c0a78771008221cc0ec92c50c1a0a5c0a4827705520cec180855d07851dc60918001024606d443983b7005607643ff95d72332015c091814f258a052429694bf052e4d4420e83410baa51ac4c682768bab0cec14b83010ee20adc340441d8eee1752091c3b703b210740e1805702ae048c8cc441d83b20edc439897d118610724c4cf6707ba3dc24bec0190026007409a818f14c521ce00c887312fa004c00e812514c525f61db81d900560b8443980e50f22230e00c8123028a127a072c1d90032070c02b80d101c921ce1db814f03351ec61a392208f5f0a5c16346e7893207221a3c34707be0f747994347868e43b231dc32f19f1188e09c896523cd12fe21783e907d6262a169c4bf068200ac9f382d289bf0704373871085a7345c1698d350f6200ac58481d3186a137c68f84bf0c761bb46878331073a0b1443087f50252349421a86231a5d18ee01584bf296e0b12169c4bf195e0af425f84df049b1b54169824d062649d437496ca89bf00ac16284bf0bde10ec69784df1a6a188e0158b0903aa1ebc28d8559118a218c25f87c51a2e188c39386ed186a230c68744df897e17bc015863b1952014426f463b805602cc58444bf9a2e1c1c43984bf087634ba25fc97d0e0e21cc699899923225a1469a851d0a0612fc3e08b9b1a5a34acaee92a10c7647624becd1712fa34ca240c1d3090121ce4398d331a2e1edc0158b091a4a030c68f897d25f201c461a48739a66347c43984c91a5e10d4383498382720784211842703060722439cd1f1a6600ac58489831a5e1ed49e188bd10e630d403883e69307260c21a8d309307345c0158b091a3e34cc1eb897d866e30d24b6c7a70e76248a46cc06311b10f8600c83e08fcb4d942e487e48e3b1a4c22382911af1196675e86590e39259e4b38231047e40ea4b3cfe504723e3a0b5c6bd0ee9000e001816a813b000c04e47e580061f924b1c00314d52586001917688eb000c23a465b8006196a1f0c00307c1257e0018a5092b3000c50344bd800612f21fac00307e9143e001850e8b73000c2dc437380060dca0d1c00303450cae001832a8753000c1d4435580060d524a5c00318910666001819889eb000c27a4949800627e249fc003148d1fe600187f880a7000c029418f8006063a485c00312150f0e00183c28843000c210422b800608aa42ac00310a9214e00188529277000c51f492d80063512494c0031919041e0018106924f000c55c45e580061792491c0032079110600184409223000c76148f18006376a1b6c00306d923ae001895e91d3000c55748d98006314246bc00314dd23460018a1e80c7000c03146c980061b222a6c0030a9906e600181b8918f000c49146bf80061afa459c0031311065600181949123000c4ff488f800626a2420c00313ed20f600189f28d57000c35547ff800627923fec003111d1fee00189c88fc7000c4d047d78006267a2c3c0030b0d1f4600188908f77000c41e40ff800603fa3d3c0030f4d072600181c88f570ab468947a980062aea3d2d45b2e4d0dae16486bd02260c0213bc003140e09da172c6ed289a0cfc01583a72d6e0dac17296f302b10b96001836b0dda0cfc1d387c51dbe04dca2680191dca1b54a5b868d0ada0b942f2818d22950dae376833f074e1f1493282ef0e4506361b5818c8e9f049422a418d827632ec0c646658cca3f1239bd69b18f2146c63946a198023e6c62d469f80061ea2324c6130056014432446758006052c2c346718da21b6423b45df8006281c1b6449f8006076424f45d5a86e264a046c1d90119170600187aa86030c0400082fc8af302c45b544d380561bf2240c5dd0ba9111639b8a5d027510fe6d9862b1b5d0f3e5a8862b16990e8e28884d2872711143388fac87230fbc8a1437d856a111a172c1d92999084e330867483db1c047ba417380560c2a0b4d4192281046e3b0876710dd04662de917a813b26fc393408f8566469c71b40778f7610fa01ac04d07c61bfc03b88d70fa1003e0c29018800322cc0008185013a023c45982df001e43bc88684890231003e2e0804f0742027404788b3006a003c07781ed05be0b9408d8b47012223ac87d411ba8ca1224886409d85e20bcc459800f0002023c2cc809c823322cc0008185011e) (q (ReplayFast.packedGroup 6 0x10eca5f84731d8a065c70c862b1c35061e7308187085e10f421d85450a82069456a8be517d202cc09d80511d8a104c3158eb90a562faa0c3c5450a7e061c0d28be6830f10cc00c8431038a150429f81a517fe2b7460380b3027621cc7628413111618ac75c842507f613a460587670f4e521c220409580f6150c29f8095030e2fec4f7843301622d520c3c5450a8610f42178be301622cfa04ac07b0a8a15042a18095030e10bc2968e10830f15042a1853f1c7a27bc2978433086239144fa97131c81025604880951d7101ee04885450a82150c29f807b1bd637b46e98437166202c40cb8bd480f7024473081c50a8a15042a1853f031601ec75c818717a22f645eb8977086e10d420784131d4e3b141fd85a528061d9439d838680f7062c0488e610356157c2ae8eb5005615142a0801903fa02c45e88bd700f62f4a0fec0190a8a15045998b2f165a01ee23e807b11a23ab20d5c18b0a7e02447308bd9034b061474c418b8122150429f81231be605c4a4b407b838a11f475686ad09c6222c76285a5288e192c26d807a8227103c753409589fe066a048c113031607f404881c50d7a1e142a28541035606943bf853f1baa375c6e8852d0a562f446ee880906ea3642048c1c5012215042a1853f084610ac4458ec50b4a1dac04a8df314ee37b429e949b0796063c2538bac812b07143b5842900523afc75a85a50aba10d43fc83f50fda02520feceb90316059c34980911d72103c75384230d01062e04883eb11463ad404ac0951cb1059e2098ec4812b07142a1853f05ea0bdc7478e6b0e0a084476940919d42071404a85a102ce21c440d818b1d8a02443458ea70c22500c13d875f0eca006410d845b2e220d7421288d682cf15142a1816707723964023803f0b6d062e0e285a1031639641f7814f1d1e0bdc735859b051607f4118869708e9062e0e2869705ee39ac145859b03fa08f41198e8f1cea16f48ed4095838a3afca068871103602547628305079e396204ac0951d7e5034048818b1d4d02460e2886b10f621c440d85450a8202441fc840f0aca17f475c82f7110639ac13c94f683171a4c30881c50b4a150ca01827b0ebe1d9475c80191d32062c0158387889a111ca5f842508822f5204acebf281a21ac43d81c5012a3a9c1d280e7060a3b1402888f3070d0c1675f940d10e2206c2c983051cd60a2c0fe823f029e3a3a1d2cebf281a21ac43d80951d4e21c440d81c51cb20e9476283cf93160bdc73543a5838a169430888f309ee191204ac1c5012a10442078e7d1d8a3ae42d2876b0c910c1617b81c4850b1a4ca0142838c220f8499e40298d161e94014860f1971059e2a2854302cd084640c88a7099d082607395d683df039cb7941c5899611c476584850b320a142a085430a7e3a9c1828ead074a1a74b828893111a1f6441b8869038a093c2118ea1099a39d40f79351156238f473e93b90c06548c2b7829928a507be0e28ecb090a0c14238853f03de45745f880b100562d2a0f7c53f08f507162428471060a104c75c84cb1d4e0a0c10881ef0eda07120f7c47109963a9c2a285410a86387c4c18e06838b15142a1852d03de10d421b81c5079e02c45f641ef9c1e2f8431580b11c1601fc59e41c58a5a13a42ae81ef084a108c21b866307fa0714222820909190c16242830508263ae2182c4cb1d4e11c42a0853f09c638a42658ea709c659648d9828308e23b2c142855d0abe3ad436484a9084610d475083051d7e00044ba85f88953219449184a903910a0e2658ea708e212147658e6b08263ae42bb8ead09c60a0c35c8e8685073b2c735848508e2132c75385771d5a104c75c85811cfa0a0c74c4577807618c4b8244cb8822121223dce350ea23a62238c4cb1d721214765847b0aee04142088ea7290220fc23886b1273515de75a84891cc111ee75a847b1d5913362a285432af5132e45a8eca890b084476243058a8614fc1ee86ff14ae5032142c2111d8a3b2c1ed85450a860a141f783e91d6a3964750804f077221c44368837114a1044753830508f61214b918ead1d721ae42c08e871cfa4fe474c43058a8614fc26642859d7e3b2c1ed85430a7e0a1472c83eb1d423ad4a0686ff13250a167658305050a262c735430587b6150c29f881110321f3c453940d08223a847538eb50dfe132c244847b090a3984756883f1d710a1676585990a860a14750857713390a1676583db050a267c2a28eb50dfe0c1439284111d4e108c63e43058dfe267c01983051cea013491a8a12860b47c42e380670fe63a1c8ef8305053226841478e7c934309e4301920d1d31267e121899d80023a3a142c2111d8a3b2c14288a307b615142a18ea11d7e0fbc72c804f077221c440d80cb0066000473591b51d31228e1f48ebe850b3b2c75a899d050a122423d84851cc23ab475c883f11171044753483f88465c8c41f9480850b26747658eb50dfe0f6c2a285410a8614fc26588a311161044b828ea71d5a108ca078e7d08260a1475c84e319d526767658ea11d6a1bfc1ed85430a7e50344c9c86d114a133a4c5c28b1cb923ce2a2853f00fe262c218843b01662d0a43cc43d14a514a60598b5a88eb273473a421188a60a5474c8ecb0a5239ac75a803b0522084423d847484230844408888b00760a44b82847590f211d475645299d963ae429488b5890a) (ReplayFast.packedGroup 6 0x44347b984892235070607383410d2e022422f86d72bd62734a2681c10c6611d416282c705660be412e884083831a5c0e080e70112117c00c8fd7130e1b541c391970296161c7db8359044a4f9a1acc3590e9213b42f1445f81ce0d0434b8fd7232e022400c8605062638942d189cf25ae117c0a5858706820bec0de83a905664f9a22fc34100321a5c7eb8c230c0903563e28ff881a300642c980d112be035402d8fb681a31714068872507de006433380310a7d03562e280d10e4a0fbc07380190b26257c7db805901aa18742b6814b0456178a06ac5c501a2039c00c84270cce0acc9f3872481a3171400c866708be164c01886d50dae0bbc0688cb90e32035426e8057079605743fd84f309b60d647a285b7852e0af226ec0310b6e034206ac7190b7a231c96b815d0c0103462c985c50032199c26e80d500b60344216847792be3eda068c0d500b6164c00c80d11f6d03562c9801908ee034406a8fb688ef1b5c00c86cf09ba1714333895308ee117c216861d052e322a26ec5930b8a039c00c845f0062017421583eb0fda52dc0a581450bbe1eba22fc0e70b8a117c21883ef195e27d222fc5930062006408f845f0b8a199c3fd84dd2d3a10b226ec0190c22418426e85e3adea11322e2c14f0b25166607380888b2700ec01c8f508b1b198432e865f1aee58422bbc7a7243e24a4391456fa74e09748bc44478d26111c43c84488acb1e4c13c8a9b298e032a1f1c3e300590c463c383108a9b45fc30e822a8937265424d454592b20a5a2a1c6cd12a505de3ce817708590a36828828d050e3f922a0cf61115e3dea29fd199079701741e544f588da00ac0ac825b0ffd11b6020804302b110a608d8bbc86a307dc1a890031e2510860408085147103de05880b302750146015845300a203dc349876b245211343ac82950842195c5e980b1165d108635c82fa86fb00ac914421b8c1624e45e440f78ed21d8c1ed821b06fa167c07b437d88a60f6c85090310c7a158c3b1876b0ed21afc46e855f06fa1bbca05846c86fb18f43b48763111e1084214837c88db12ac0ad421b8a7e0f6c3b487630b3e086c00c876b08da389427a453f8ed61c92236c76b08da1c9207dc22101f503d607a92be8a5b1f1c2dc4521916e03742028ef50da6072226dc81f0435059e2158166821b0434ad944cf8fd2326c2908c82899b086c35f83f0899700ac529422f845e33fa23eca752a55067656187a103390efe1df8a2508f912a606080df25b6227a242c2c704c20b12238c64308e200b223ecaf716520cc4587447b9186023223ac0e70b4601048cc89cd2bd6015c18544718dfe3184860441987d61b2a1ecc0e70082168c34b952507de1064af5808909f5057638985e502b90c9e8cd83d90b860c9a232c36912f510f600c84650e4210f4066446580321a3441c445d8daa1dd222dc6830d4911063b087670f4d10f631a84dc886f0974163425b8362096a219cedb248e3cb2207c051052d0fe601580190272479c90e815700ba465c48643f5ac0625c21f0c341100e261a1e9c6ed0d2e52da1e8c84106010f3e34487a68797015c21643c5a9661c3a01bc0372d4d036621380d88773078451743a5849e198c29a4389a37a0b021c3c5a1043617d21b9c86f23bd0d76204802c860b0bbc306892f13fa1abc177830505c60cae0ec8934860b005c00f808c845b0c7c2e2822d003e2102141c42907a109ee0dc846481770a6405d858c84230a5c37840f181e20ec2005c00b109907f600585fa838b002c9ed41ab80161f720d2c00b1191066636886d90c95065e96b8e688317018c1164187a692297a0b3c3d507a505762d086ab08ed044e27191b30655025622e815681230f04a44407b84f22832014c6990f4d002e03d800b1d7200a475f81131d721a5c0e283db0032059c2d086110506500c38c815d0ebe086a014c00b1d7201ec75a83e307ba3964750802908263b1408986110846348c2f18962805301ec75a83e31cb20f7475089910b960f6c0e28095005221543478090812b002c0b38eb8805301ec75a83e31cb20f7475085cb001600a2048c1990fda1c9a014ceb907b6071401487650712108c0894029838a0f6c4f8944f281628042b1400b80f60f6c0e280911d8a16943b580952c9e27c40058eb500523afc1f183dd1cb23a84a0583c5140235c2014c76b0051025604886931d89024603d83db012201fc44580951cb2465c0c384252c21061e03f83db232e245c3658ea1038a061c75f83dd1d69061e2d08695197203de10d85f6812b03dc34b8ebe812301ec04880951cb20f6c8ce4095812a3afc07bc3e31d6902561ed84111d4e3324956824f1d6a157c2ae83df043615347504091805601ec1ed844d012201ec04a888b0a563ad42ae81c5084610942748ea106e60f7475f4095812a260c44540958a82150c5fc80b116a502461ed8123089901ee0e2807b032e10cc21881a5012a024476240958ed627d2048ceb5012201ec04a81870316065c21881a51116150429f80f71c5238c42978f9881ef0244730807b012a061c23e8ead01ee525a0d2c09500f602440cd8186832f062c048807b1cc2065c29f85450a82385c22488f31d8a104c4458eb909c63ab4704847d1d69065e048807b012a061c2a0853f0316151470b81712a65062e048807b012a061c2a28541085e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac29440db8d2e172c29180db058e0324294c0b11785148e6d68daf087e2b3c73d45098ef21e0c33e408d824a023222ec45d062629f222ec45d2d9616f438e82c688bb006416382c50c7218fc548875f0c6d0afe3a7845d0a120afa22ec50924521172284c7bf0d2645d434b86d50e3d10de21b91a6821706f40d880ff02160c02281c4ff2c36098a26ec12513bd11ee040808508f50776015834103ba032a04fc1252e65025e04b809f085913568c88b72831729b43cc8a8b2c1904ce1558a2f031504460998110897b502c46088ea805300ac22684f10051038e1f780e284fb321425e8b750246325c0ec812518ca09f464f84d50bbe16249628c5489ab12f40c98b7484fb319426a8c9500562bd425e8b750246325c0ea8c85058e0b1406493a918aa09f42ef87bf0daa24949be832f2b06323a13ec4bd16ea04946428123192e135464a8501098a09f4197845489ab12f45ba84cf83b2247225ec02b01622bd2240c25d19cd11e6092879088bf1fac040814b028a15147db445b87fe1122210cd9b06ea2f721f3c4c51bd10f16934836287730494b9843a98c3629321cbcab7181212dc5fe42ffa8720bfa172c5c501960b9488f808106ee1b3408182b286ef4b5c2dc436b810e4f7a1b2c69701c50d1639285de861f3c340c642379c5e08da166c5bd058a0b1c15284dc85971cbc09593cb06d61d6a14dc0190841098e9d6845e84930cdc2ec891f073a1e1cb944215842a0924a5f84ff04c6320c281824b1901098e10a8249297e13fc28a85091926092e0b8937e8493085409184ce842b085423c8b6f0a4e322210acecf0492148c10a8c8284933b3c5b9821589fe498a100c8c10d220ee20fcd31310b64c1a0d6c02b108906a648a938f0541057e12f840e822b016c37840ab82460494a4b81711b7a057c0cd84ff1b5a02ac6e481150d7a1d3c197833b0682350c6e385d50dc252cc6cb83a92b9223fc47b887511de4c14208930a822b0494a4b817102460c0435c91cb1b5902ae0918dad024a066c05583010c82472a055c1250246066c63186d51b8e17546cb84bd07521774885409b84c63812037ca5b26a100f66618f30804f00643b8402186760d041978123005600f401091cf0402009c0378b03160a27ec57d406fad0a34141a28cb6804f2bf4658829b19ad0086481803d06760cbc091802b0352009c3db806f0136217447c968515e62c342ee80208137470c1cb8365162901be01381a9007a0cec19781d328de2164427885d11f25a14092812300de1b8435184810d7a0ddc1b28c832b92326c49883012382324a037c1d328de2164427885d104e5a1469d8c4706ca177403884811302092c3c092fe804f06a401e833b06820004197802b0156009c61f80711615009e0158123004e2bac59285dd0f6a551447f91c700de154a013c6e107b6049409181d900e2318c3da93c32c76075445e809b11f21c2c35e8c5f2ab231a43e0845b11e2009a055c1a9007a0cec000832f024a048c0ec83e718c6350c2ee86e1015609244128829109223f4187870d078a0b2435e9651004d02ae0d4812306760f9c6a18c630bba359c015812503b2083405582cb0c1a1bc429481f88157048c1f3833b1a86318c52a8a5900562c9426a82cd07b6152410a820d065e06a42ee80ab007a06b41ed8001024a05fc33985fd0c26203440181150a8119ce000802b04ea465c4b441f9807a0f6c0fc452992c2160c33942cd82460f9c19d8d4318c606a42ee8d67007a0f6c09281d90d360b34306896103f3152484541ad8bba07e412581ad10551356015820d09aa1bc2206c125292d0f9e0d4803d06760cbc01587b501662bac58585dd2a8a23fc0d6c85707cd06a601e8341024600ac0d480b3165106a619796850a5100f619d8341065e1a2c346803d098613241a08db1065e02f68c8806f89fe586a01ec02b024614a409184c71b5a131c09281d900d600ac1ed92c5024605fc3db8def16962a4c54b8d531af617744c0806f06ca5b5c0d481ad017a217420688271ec20b2c125803d28c91a361ed81250246076444c81c68d170f6c09189d28403473c2ee82008d0f1abc4b046838056103a071c0e30bf119fe01584488cbb075c0ea8b288b7f048c2b143a9958e2ee213fc6b90601038e1f781c081b3038c06c422d8f1a08b2072c0e50d21064e09281928283050413f409d8dd202720dfc1bd075104f60de81be82131bbc09e407d821201f2141c5bf0505192e073969c8c93168c93f421d8d0e08721aac1bd06a904c600c813087430e843cd4645937a3172317c0190c5d18f64b389c48bcb00647db40fb800203ea196c5e50659021e09b8086875306c41d4449d803212721aac1b106a918d616b83248c630adc9ef460f910a1b6a253c961060101f62538d1100f91806a0582548bc703dc58280b715c1177e2f18c990246177a2fdd0112a7d178e01585e28bef0994210c4211181178e4568c670bc646442fac32f0e9d14fe349853e8bc7145464345df96ee00ac40942378cfe08dc5fb45c587de032a037c06f017e4be22b6c7b31fa914fe9a18305195913ce2bd85e5175906e6211824f19924ab42af855d037223a226ec297081e4a5226dc94926a20a5a22fc90f1dce3a4a16dc2db12410686acf81a0870f097414b41c181ce070434b87c708990d668dc90a0844b) (ReplayFast.packedGroup 6 0x93c3498019022a18cc2168227069a11e415883e107f6261a1f0d4b70e4a1aa41a5846e8563121c2224227a96e1fb40ab807f0f8a13c41278633085a08444be85b90de1084629a84e30037487c3e2809d0e4a006429a8663003614f208ac019024a00fc9b781150796246430f90570c2904561b284270229055e283843b03c2048c0ab81ef09ea0bdc88383f905d64a1a0abc07f0876078404486890d2e141c34982270562084409b8157007e285c2db42118a0e1a5c21a8227083e048c3e480190d260fe4392921f013a084466483e0842310ec283869700fe089c15881e10112465c00c86930b0e18cc10843f980fe167c1df42b183c21f24349805b233216e401f825b0c66003451786311039089e03f843b03c210d41fc805b05620a948cc8227145e00fc12d43f980fe10ec21a917f02460fe434b85070cb20c1c562803b0d2619bc5428c710cb21c142d585968a0f10ec20f81e1086a1a4c283858f0fa233248a7450787f21a5c8238507056e01fc21d841f232e10d43e4869300d617cc309914f0cb2101427490128c27177c6358c5b12aa2bb22f9c3f9208e141c13c86fb19464f7c7d590a501f24012283c07f0876465c21a841f03c21a4c8a782bd080e040c28345e1937202bc1df43f98876078421a88d52982170c1fc459d847e31c2283c57b199204cc0ae449980321262232caeb25222bca143c6fd0bc62114143895b0a0e30ea143c0f7016e0a1c56e84c91335117608d9316857f37ec015845d17b6240c15f8d7308ca380a22ec341005605fc4d8859d0daa11722ebc02b01622cda1cdc1cf0735110e397879e86bf088415d84428443353c110832f0402175a110c02b232e353c1af82210bca175c0f089348baf00ac15d844c86bf00ac15d844d02460aec0158d4f065e47f43ce85e1250e0b2409b86350bf2175c15a835e8bc3022402081af0615175e0f089351a9d0d7e23f8cfd06bd17262eb8c4c8657049419542bb80fe0aec2e4832f0e9e02c45b5833717b90aee6a7813700321a4c03f832f0bc2078421a82bb273a08048cb808924de19d4aff82e1199200b22f0c07f1636365c0ea88331b3617ccb0a855b117e458c6a780b1177e086403580df018202cc2f08d148be7353c4198d9700fe2c6c0ea832f158e156c45f91630be64ee430980b1177d184e9c181d90432043403592e7145d17ce9b9807f16364db405985e1856e332a1afcb6b189a31e41af8c5a8baf31e41af8b6a8b932bb419b8b388b8b31640e345ab8b5e16c480d45a79e62421c888459f816226e22cbc5970bc1139e0128015142e097c1634461838e4282167c4b50b3e103c9528489048211847728867054a0b3a244cf371db6122479744b58b3e4a9425a85c71da912d62cf84b525491186230910a896b016c53c91cb08ce0cec9ef924f055615f425a84e712c5167e106840f0466167c2d385a31755169e10682330b3e08d42d385a31ee1169e244910b0b471a5c071459f9e5e335478b440f881e3f2a118c2311e09166ea9e93751a01029e49e80a68aef093c29c8a8c8aa30f6c0dc87b089f718fcb5144b9ace219e211dc4db04cd00d611d80348893175c2ed85de84cf099c63843298b36080a10bc3291b1a085c9b2946a881f3d442448fd2878742848858701221d0e5e34284250d0103a6074855f08990db63d184cb005645543d1869306da167c8e689cd0e390db61b680e781ce1e8c22383970f46455441a8d790996113402d82c506ca0784931825b13e204ca1cbc6930f450db63d191552146169c4a2821486cb052c01f814f0032257c213836c856b00fc015919900b60b1c38e802b029e00fc8cc805b056a0b1c162814b0ffe06f404495d3019a13ec50b8e6f05f609741e187c308990ad6015803f2bae052c044919900b6049417782c706ca1d841628913056a14ac22643658daa17e436c86d10056006416280bb142e0a4413093650b9219c215ac0890ffe465c0be4037806e080a13bc265108107a67c88fb282bb18744c2411981ae07a207fc0ff03c60bdc1ec815881ff05740f180ff06ca056207fc15d06ca05740f185a1019616ac38980ff139a0adc177811881ff05740f181590d2e1a44460802b0b42032c52782c500560acc22681e101fe049c13b415d82ba0ad401580190b42047c093840f0d2e0e5c2f982c7058a16ec22f81af04be01a2207c5a1136d0e5e01585a10d2e574467d42c18dc20de20aec02b0032078c2f485ef0e320fbc34882c102ba24a40f48397056603d42244397805617bc16242c183c617a42f787190e260b040158396858300ac16082e5055215da1cbc2c50552103a15acad703c7168438d8697056a1c6c34b85f90d2e1c6c2d085f305ea066c95082df069a1c6c2d086970be62ef4015926303c602c41cb89b4883f1f2492f4379897251d4a3742cd8d2e0de2002c59b00090ad64f0850f0db505a60e981cf15bd041620f82c3020a119a064c59f0192168c2b98169262a00749b141698b46167c4f140c98b7a1cf42cf8573153e1a9c3ba80730b46032416682b501d215440b4419383262d2c0588bf08b131d1490f45458a765bd22a0c3410daa093665791b706260934071869e817b00ac5a680bd01622fca0eeccaf07de077205ec1231c6202f46d745298272492205ec5f50179036e06d852380562c7a06dc0db0a9e)) (q (ReplayFast.packedGroup 6 0xb1c0f8844a8037000c00084f503c2115400d81ef00b20bb494385a9073e0a3c1ec8001005602248cb83b5298e01040f780190d321a2449d86db0fca1d8404b82bb214211842e2848d28ba187a04bc02b11a6411c245807f937206147b640598006000427a81e108aa096c34486990002007c00d802b03de0164072813b103a025c7af4059800224ec18083d9003601048cc8059005602241da94c703de081c098807f273a5bbc13b407f800201048cc8059005602240f78fe308c2269c15d8635176a234a00dc01b0d2e11d200dc001005601048cc805703de1b3400d830a800708440a5802b008207bc17b82eb040e466402b807f06160b140f8879d0f2e02ec35d800305c2113203fc3d904220a3c0a7815703de00ac0a282eb064a0ed417b807f024a010439283f9029e052c0928145208e11843cc84af0d6a000c23f90928423053c015814503de0bdca928725058e0bac00f8157064a2074829407f829e00ac10882f72a4a1c9403f82c6842307bc01582f7040e0ed415a874d0d261a5c0668a0883e30a3c6bc41e78c06079c407880d102220dc0038328838f0a64484419d854a0b1205bc0f7016e2b7203fc693038e07c403f84310e761d84ae0891880ff1a4c3e0877303e2071c1cf86d90196055c3a786a500fe006407f82bd086214d410880850102040c46586f10ff645fc17c9057141e043c17f826b0339084634986a50f821e9c3b9839f0db21b440658019108e016c18f811b157e0be423b856683e3071c1cf86d90196055c3a786930d4a1f0403f8019003e274c850869706be207415e81f10f4e23341438ac483e31e5413784e0838f032c0ab874f0d26221a0d0c5e321ba03dc05b833715a106563e0843112d9050e1958143177e00ac0588b1a82870cec3a78143005606540d080b117b1068621a81a0832b04dc0ca8b34834304dc127819583c2055c0ad4143832a1d3c0a14195867e07c4b42919109fe06842a78693005608440ca96a10f821e9c39d86f2832b1f043448019026e07641dc91970112071c0ca813d231d08460f8919109fe06843499364828707c4b42919109fe0684349936507a613fc3e0854f0d265a843d3873b028627020f8c32f07a60aea0d0c1f10bea00ac4cc81a083e307c42a782bb0f3246420f8c02b034207c451d929127d611fa0f8c1f1065e00ac0d0933f0a9e00642fa82110dda07e2108c18b06622e8a0fcc7c50e4e1c442f585e70d0a233c65c41f18a9e464427f81f1042246420d0c1a1167507c612587988343068463c81f1065e0cc40378d512d924fac10c82631bfe11fc94841f1831e37fc4928de8831f048c0c741a1831e381415d81231bfe0f9cb42418f81622f7a0a1c4c51531045607f8a00821b04340918142821b043415f8d98821b050c70080bd024637ec262810d031e37ea086ce01021a353419a827c821b043408a418fad0a3662086c32f1b3204340a1c5d717b5043605e8123124a37ea050c1cf03f20dd4208933880cf00ac440829109ee0b7c015801905560ab4050806700b6465c41881f10b4a050c2e3940b0fe6068408641438d260c22050c02b09ee46c2033c4f70d260b7c00c80670eee1134050940303e21d643e182fb14661f8c917892104460e0a050c2df0ae2169431f830305f6028418e9564814313dc16f87250f6207ec1108c5b21b6063c1b6406789ee0b7c00c80670b8e1fcc98481a102860b6c37b810d0b4a0c0c00c84b103f62d9c08e80a107fa1fba086c6f705be466c0a193d90d261cac22687c70ac212c44958273021a2d9a139c2df280e07ea138c02b08a613dc38e422786c20d6c1768a7a842337e43e941fb95120d120c5cc7318b63d346809290822b0764092938481cf0adc04340d180b617bc3e285b8812f0614847401f81a21a5c04b827900fe007c09b882f12ae0aec072869300f503962c781fb003a015c2b984a304ea1bc200fc69700361a4c00f8041001a09e434c8689007e1a5c04b81570576039417c9497127e01ec2e187f701cd007e34b801b00fe575c349801f0d2e025c03d82ba81cf1a4c17c893f10a61acc25284fd0aee1a4c29a82b880f7124414683dd1d1a43ba00fc697012e01fc00f812505ee1c942f0401f84f2007c0ec92c50c1a082c5068575094d007e34b809704f21a4c03f80e700f6163c0fd86890d32007c1808841195a1f6c23e88fb1881039e34b809704f207ec4a589c311f60aea072c35505f1034613c807f01a2016c15291972939034634981ef0019025e2b280d10082039413c81570d2601fc8cb820b141a15cc13a8cad03161a5c04b904681cb0764092827900fe159406881fb232e4b14a7740d18d263ec204bc69300fe0ed47d8406f8d2e006e0ab87c5049e1a4c00d8919084627b465080e700fe025c04482b709e252dc392921f069a11e4376884701a24dbc17b806f052d03464f6825b125a09c424384f9183608e405c83dd2059006e03f8157011213c412794b706961c943f680d128e61d3c00d40d18df61a4c33783cb18e2453c2c780d11cfe08fc2cb85ad0c021ddc98b85aa812f055c03f84f1049e0064a5b87ed022a025c11382110eee10b413980e50b0a0e92108d22b12060842113c725296e1aa490f87c5013a0d2c349834d1232490c50a85a90cb209c208ad4b70fda487c3e2809d0e4a0d2c0ab807f09e2) (q (ReplayFast.packedGroup 6 0x22a440d898b05e239fa0c1c34102b6132c14183db029e0eb41f881e305e2538c73f828b09660e642de805f0b8208ec21d927f075a104426589190876048c0c18ef90cda43cc22280bd092a03243158e2682e30bd4321405398e21bfc35e8919029e19b40299599000205c42ef428382b6132c0a78b168477132c016415b820201f40ad823b05be1524082423b80fa051c0ad8101046e0b7c0f0828304760b841a6803d08460f7cab4841321d50a0eb7a8551072e1eea11dc5512dda08aa11bc1e10f16186492f822ba9d608acb9a81c882b701f40a3810103c2048c00082370a92056a11bc2df229625042a681b5852e134a0adc00105be056c23f8cbf2a7a0a7c11d415b85ea000416f880500e629b411d8d00828b1b143d84105852a31c203ec1270202549c0f081230d22056c4608201078a0514b7a841f24c6497c170878b0f1e041403e84f9046e428a03ec83d00fa21da082c9a71a9e04143d888eb00fa2ef416141058be21e9408241458202095408081e1024e0f140a281b50402056ca9381230d020d941e98a2329920a0c3d88d4f0cae2f4c058830885070a0c21184ab111e19b44d3914e87a71a0408081e1024e0f1409195270a760f4c141930903c2040409383c509ce1c1a1e9c3fd0eee1c1a1b2c10103c2049c1e281450bf206d6a9381e102461f1c25e87251c4a1a5c34088770a8214ea0a2c1e10202049c1e281232a4e05143e384bd0daa14ec0da82550d0106d62258876828b0bdc08081e1024e0f140a2876b0b1d051612a81e102b606d414b825f0e0d04060f0803f07a6053c0ab8145007e0784091810106ca497c34082b52332016c2308209037a14ec0bd84eb083a102c18d4365837a053c091878d0f1e1f1c279855d09f610b41b2805b23fa0db4287c59f077d13ee01f864a89e7055c34044bd897a16ec2e18726835300143a741618182058c0b081a889bf27b41f589d8874730b4ac587871a41030e06183a289bb04944a7847b09b9121e009801d03c20f1221ec3db0d2e158a1c7c787071d09368d3870683bb1b541a0843d03ba09320d1c487069901760d189c300ba585a26dc5430261068e1ed81a3138504b6096855889b31fe42cb41678a7e059a050c5110141110e10384fa86df0dbc22140618386018214fc2df053d0466335811888e71cf448940d981320362116c79d04590ae634982b880a30b7c028443988e6165a1f3c693144d0f8e34989f08513184429041718c42225a0b7c75f0ba1059e2cb843880c301840b3416d89be516a078c5a10a1d038e2b984f2805300a41f783b68053001407183b6804316fc002c341000a0084092949702e2048c2cb800103b24b149da824f0cbe0cecb0d84ff065e5834006869924560f8c1e8871521aa5cfc14483e4800b0494a4b816d02e2048c2cb8001125e18340ec92c5049e0cecb0d866f02fe09e414b82b709b64d340b784d7005217f4b76817729361d2c2c985970d8e00b481f8c711cfe37bc0788005046a40d21f1c59722950f3e34c83ce852b0f8c58b41d187e613620e6c1d1039a0d5210dc1270089019e3498067074d06761f3819c80cf0a54033419d8c16067410d454388a2090a226c8350ac909c62a1844c80cf019c13842938526304489d87032261165e34984cb0ac5163e349944e803319a400c426f85661c1a0f6c1ed1ebd06760e9826e80330064332402b8056067205bc02b016d162600c87e6834300ac0d041f9803207e2232c02b08c9139e01584e682d300ac0b4445b8056116a22fc01908bd064e0158192886f00ac21b4587803216222c2c02b0cb9057e015815e8aef00643384069803201a2172c02b05c913ce00c84f28937006424d44478056111a23bc01908ed15c601585e281ab00ac06a4567803217da10dc02b0435158600c8604890b00ac242438980560e220c3c019030d066600c8198888b00ac222449f8032127a109c02b0425047600c811c8a0f00ac37842e180560b82205c01908150ebe00c83ae860f00ac18344f580562eba278c0192311138601589c6896300ac67844a78032242a18dc02b0635076e00c81da85ab00ac16a438b80560e2a252c02b21b9128e0158cb4892300ac4ad43bf80560efa246c01916ad122e0158a8088f300ac4f44475803242ba237c01909191186015919688ab00644ca40838032020a229c0191cd9113600c89868897006433343fb803225721f3c02b12710f8600c88ca87b30064b8843d380561ffa1e2c0190eb90ee6015960a876b006427043a5805624da1cfc02b126500be00c802e86bf00ac564435b80562baa1aac02b16050d2e0158afc868b00ac582433f80562c42195c02b15d10ca60158b06864b00ac577431f80562d1218ec02b16810c2e0158b1c861300ac59742ff80562c6a16dc02b16750b1e0158aec858b00ac57842bf80562d3a158c02b164d0ab60158af2851b00ac56d428780562be213bc02b161509d60158ad084e700ac566426f80562b72135c02b16b9092e0158b5e848700ac590423180562c9210cc02b165108460158ad883e300ac56a41ef80562b8a0f4c02b16b1052e0158b2a826300ac5914115a19a090c78f40e586722d9c1e240c981fe032204bcee101fe025c78e82311de5025e80681e8811304544c6405986b6063200dc9891ed9000e015800303de000427a81e10036) (ReplayFast.packedGroup 6 0x48c269405d84aa0034031805d00621a5c3a7806b010211dc01d83f322fe01bc0d686590b1a021423a808f047e028440e830f1f69028617c922f045a0652047c063001a10ec02e808107d600c434b874f07e645fc03781ad0cb22054679910a80df1d3c09d843b039a01ac06882e50cb201ba031c031001e45fc031406f90a230742548c12803f085400f84a301621352031c69300c50176018917f116100c6000917f0062100cae084051dea03741b0802504aa257c3a781570d2601bc04787c5195e224429e805d03462ed2047c15700de1d3c29a80b9057251ac14984671c5a38ec6d880a117e901be1f7800e80630954035803b006245fca5c82b70d2e01bc34c874f011e02dc17680e70a1d02de3a781570d26240429e805c811f1d3c0ab8693011e240406983c30a7a1c14650408f8e9e010417685a9011e1cec15c845d0a1e03cc278813f080200ba047c74f08f2034c5b38337066a0dac943811c80df1d3c0ab869303f21bb465793df0a7a098c3d1805d16ce328411c902280bb1a4c4a0403184aa355c50680410e9e082c2b98407003a11dc222859508cd00363498031001a0174037827904aa01ee34b8a0d0e490176018806f0aca1d3c02e406f80621a4c000800c806300c48bf843104f248ac9a88747086a0f3c36e801b068209e400284d3094a06742b885dd2ac602da018d17f0862003c13c803080bb09e40d04031865e032a00fc35b23220ab200dc255001f01ac00d803b003601bc00f81a9001e004c0018461057600c424882b70d321a5c25186930cb24db41b9805d0b3a39fa02ec693122e328411f8ac4806301ac0d4801b02ae007c03782bb00621184001800f002600fc02e8337099206b43de819d0ab6231443182b700f60efc1af839b07560caa03dc84311c9017602e813b01620d1202ec5df02ae01741d582b70d2e4f7c32c405d8bbe01743e0843d0cb20adc181816f06e501765dd8907252100c600d806f02ae06a4007803f000600c454a805d066e0eacb60405d87560c5a018c01b02ae01bc0d484b1066e085423280b116e5006e0d4800f0d26006c0168aa7123200c4127832f00261a5c638805d07ba060c215896300f613b41e78ac103fe37bc2ee84b080f706a4349801b0062093c2158963123211842cc853902ce05f202ec1a9001e006c34b8003007e00c4127814309ae1a4c73f8c71065e2a9cb4d82350d8e40fc02e82e900c3400432680ef18860ec202ec32f0d262a9cb4d82cf21a9006e018824f084e258c0d4800f0026000c34c807b065a29e400d4031829206a400780130006118434987c9086a497c34b8031056e0184664823722fe101429584e306c20f540c6805d0369018634b8031056e06a4349802d18e201841ee84d280c310d43e481a9001e004c03088e90305018604789630f92497c21a8151030654bc05f8060811f06a400786930d2e31c40168031056e10d43e48013037a04041ee81831e7a23a41d4808e820300c415b81a909a500c634b86890352003c34980030d8e1f2492f8435007e00c4009866f07720af44b18279199239fc81f8c710202050c9ef8297148a06fc3ca8203217e23a440c90010306200419e8c4328f5060e34981b68203004c349802d18e20f7414b8a450f2a23a40db40bf8afa13943164057817e037a007c6972332003c127818300ae202c080806f00b6118424c806b0c6a0fe401d4057a332015c001805b00350406007824f2332015c0c1805b0006258c00d807b8eaa202a00dc693052e141a007d19900ae000c34987c902ae04044b1868900360af4007829706020cec0df400f82ae006c15e82792332015c4b184350f92497c66481010d26016c104800f005a31c41ee81b6801f000c2c986930d8e19bc1748e7f207e31c410190bf10324004400947b0732003a00dc0030202082415b84d30d26238403d85b50035060e32f83ca82e33ed478f8241219904760588ba081f302ac5e440e9864e1fca02fc1f1063a1cb42d940559e7a582415940518522032a01dcf150b4600e6074805f007200ec82082bd00a2429c0e38faa807700e47d58f1500be00ec07c8609214a28544a690050cb20a642d8946300aa426c1f581b906d903a601c8051229d017e78a803906da42848478fab00a2429c8528e67052e20443e78411213a10648bf85812062426c20b909f0b5e506a028c05f09ee0db402883e307ce1a4c0748447023a0c0c2d283d9012a136208ec07d0b2d017e02f8e5e81f311347d8408d81f2165a01ccf15011a000c26590a7051e423c820811d05ee0bb47af9071007206149fc939128f50476847874f0006132c85490a107de429437f87250102047423b914e823b3d7c1ac818517e90236001808121420fbc8528041280242a439286ff011a15c207cc07d1435018e14b80ca80bf01441b6405380c60472027c241204900d60ad84cb07b6048c141805305ea0bc48fb8e7f006a409c2598233094900d60ad84cb024608ec14189190aba014c17a814f006a0bc4217843b0b7a017c2e0804f00560032027c3db05e247dc73f83e921de013c07c80f7120903e64f186830452087452240358996190c1ed8c710dfe000473f8267006a409c298854b0bbd00d637f8035016603e2029c15b09960a0c11d84110306439c0b884cb07d231c448c855d07b6153c02986ff09a2)))) (q (q (ReplayFast.packedGroup 6 0x14ca03404180460bcc00c86fb0e9e143a01cc2ed0045006601182ed0046010401885a905e6132c00c808724ca4a1c9c181f3264a126c36d805326c9006601182f705e61d3c04085a900324b5c4e892a10072177c4dc8ec1134e183c214926304a212dc54a40398062008c17b82f304b611a48ad92d713a24a842bd80810e9e07740718377075e008c265861700722504a9c8479069a02c425b80ec80732ed44a0401980460bcc17b86330072023c00c81728073008c17980310e9e0bdc31985df0b520a3c04780ff02e63d143a080d3219a08e48074031941a008e037813d0062000401185d507de00e45fa80b1057d00e60358a89012606145b78039066e2f0a049cf5f1eea07b43818f7880630004147813d0062472c51683008063175409e91cb099604dc508926f0f56081c04791cb1422088c233828f05fa4e0c04980310a7904f6147814f01020bac265820708ee19140478103027a389400796dd02e504f60408041029e023c08187fb07c211dc175849d024a132c0b389190b4614ec06695d30f8604f48a584710cda49020b3c08108ee132c17582070c8a059c00f419584f201ba04dc18f032a177404d41ff84c226120c7c2db03ca063c6ff41e58a9e0182071c0e30e9e07745bc81cd81620a1a071c74f01c607345b440e38e9e038c99f84a281c7038c63181cd8e9e038c0ce874b036a085431585fb08fa2d9c047829b0b0e4e9a071c74f085e038c5b680b10649038e3e380e30b0615d4367856081c7071c3a596f50e9e14ec3e381e1041e07940e68727279e038c1f781bb144107961fd83ae839b1ba43ce874f094606d4329874b0f8e15cc0f281cc83f302c45b441e588fa159c5b341cd836a18ac0da963326460d7a0e3c1e10dd6188a015c44903690016002802a821b001408641bf800a139a0b4c00502d106f600282b48373001422d40bd800a02f20dbc005086d06d6002827c8137001404d41b3800a12120d4c00506fd068e002843e834300143244195800a118a0b9c00502e50646002837081e30014078418d800a30aa0c1c005155105f6002898e82df00143504167800a0c6a0aec0050b15055e00290de828b00144f04143800a26ea0a0c0050e6504fe00281e482770014681411d800a3fda08dc0050f9904160028a1c82030014a5e40f7800a4a02077c0050f95039e0028da281bf001415840dd800a2f2a06cc0051b9503460028dc4817f00146b440b9800a36fa05bc00504d50286002824a80ff00146db407b800a1a02032c0051b99018e0028e1c80a70014031805300ca14ac8d9935104dd0196002807b00ca19fc21384230ac603fc4b183f080f7001403f806f00f619fc211856301fe0fc422f82f880ff001403d80650cfe109c21180ff00a6018c220876b0daa0c1405082ef016e160430e80b9036612bc05f90a1219218bc03f40bf8cb2125a05cc1c906421a1a05bc00504990286037806526ea023e002870680f70014032867f0846014c3b0807b2e5e0e2203dc0050cfe014c147824c80cb001433f94eb00a6109c0ae870680a700143b3876110de15dc03186ab08821b54032852f060a0df4a5f91b30cfe0ffc03d805305f20c64927809f0df1014e740819100a501ee00082f708f6250a032c7670ec221bc2bb807b00ca10bc04780010006006a047c7670ec221bc03186ab0ed61104a439243052e01ba032c0050abe14ac36a876b00c61104a43927f0ece1d8443785770d020a241918065249e0fc203dc005183e19fa037c005074d018e00284252cb214ac33f4061800a158a02cc005275e3552018c3b50c3e3e2a00fc0050cfd00562d491590db60bb4947400f86821c92006c141092d001600a800d001e00c4002400d800a1a4c006869700c631c400a80010682007c73f8235067640749ef82b7055611ec2b8401f8baa10ec1ed80150676000434b800d0d2619bc34c8063029e007c638914b123239fc2c982e9217e018476a93df108e046c15b82a517620162030c00d0d2640fc00a80011cfe1a5c36380610009018e00280150063000434b800d0d26099a00fc0310d2e00343498c710dfe190a002c015065e001421d85d5003d01760ad89d8800b1a5c349800f001a041400a8005060d00c6349800d0059006e03e8158802b095400a82b70e9e055c0ce800f08620fbc035800d0d26453c638802d12322a9c38280850102006c2ef823f047239fc147914b0062143418b84e11a4e037c3f8916323d622fc2ac877d0f7a0a8c68d40318a7252e4069401b995e14f200ac2bd001e0fbc3a7800d0d26006c1528015229632bc03d865908f9006e00783ef0e9e00341728693229e31c4016914b0e0a331c117829b245d0056349914f18e200b43828570801b0054218801b0682005421a8431001a01740188ce100c6001444a4031802a10c434b805d0846003c1a38015086210d4006832f0061018e197960c80bb00542188423084e00040078693056e1a640a2814304360a5c7d1880b06ae0b747c3948300d100c600280f7091500568bf80310d260a5c00a4055810a020423a80d912c5005602e800d002a10ec02a806309fe147426e813a80ab01541aa4063865e46441a5805581ee47bc206401580c60af4007805d22fe198400a84070af6186402a87430f610056330800f22fe00540128a170d2e3cf43d84063849e) (q (ReplayFast.packedGroup 6 0x37c0ea806f0132023c9d489310181026606c807f0dbe03c406e80bd0026034406f81d500ca1b8c09281d9065e4e14082409391360cfa02ad60105f1010e00180d2806b0184009c0ab032a005c0098111008601ac09180350bb601c40a5852304ea0d2c29280550d8a086426386c30126090c22b88ff11ee228443a88ef01460dbc0778130812b546c04740938d86078409c8a21227101560888017008602ac01a80710296148c03580130f8e023c0f0815b003601ec31589d926320b7c3358092806b004c17f80b10069010e04a804300aa004c0b786c51e86078444c95fe812b015402181110026005c055808f012a3ccc2ed818f03c2594c6c984330912044c97882df00a2328c6ac807a812b010c02a80ff0912036a043c06f03d6023a02ac01302b5010e00980ab0006010c3e396c9038201540a7921f108e196202ad6c90f8e078400180ab0682487c32c825b11b1010e009816f0d8a07840918003002e02ac7e7910b00860b7c0a791172bfe0154037808f0532242475b825d0502433202ac93523fd010e009816f0d8a442c001859908c202ac32c80af143657fa020c90920b500d60918bbe8027048c01a8013002e02ac21780fb007a01046e78dc10432030c6d24041825a18ac81488e710ea02c4185829d026100f606e8bcf178202545e34035802e004c0918544804f0b3c181401d8bda0fec05d93308027021c0f08139006a004c00e8081004e0f1c084816727ae520423740358156021c099813903c2005c21c803513b2059c06784e308d601549eb804307d201046508241007901561f087fd013200ba01ac0ab010e00d401c816b0266048c2d1814f00aa04f4630416b83c2479c042808107c21ff40b0c103011d04ce04392a103c2005c21c80ab02c2479c00185a3010a020431e83e10266023a0b0c087006a00e40f0842f002e10e4055816100aa053c06784e309de11ac9eb87fd07d20f1c04c834d194200f4203802f0dfe0904a3580431fd1033e09c81e129120f1c2f28127030e1004115405582724a840f0842f13b2009c02a8085019e00bc23584bf291105860438035007204e40918017087202ac0b385a318e204f62ec80fa826b02c406e4035843e5bd40e384df09c600d2043c017022204f404396c9085e04d40a58243061609dc3d6862b0ca60e1437281fd0e5e01bc077c0ef011d04d60888123002e04d4315814981622f3a09ac13d010e07843e38017087202ac0b0816b029204d400185a30fa20d042dc863c826b05ac047806f2d9207843e380170872059c0e181350f52482c27e817303fe1cfc1fd826682d706ec0ba81790b12059e4ee8035257d052600b8439027a023c15787970f3a021c0f084fd0392249c09a81490aea1ab47ac819101b600d41124161802e10e409e808f00de021c3e3842f2dea5b240f084eb09c613a48bf88d902c21e741578979039200740a48f5901fe5aac06d41498b46052458941618f4e0acc13d816100061a0a0b0c3f10e2e1a4209ec1110246005c21787b301561764037808f027a04b431585270cf2237c47792372a3602c419f413d8f6617645e78bc517822f0c36f8f6b09761b0ca74412d8162052a088c12301f70374078c0b101bd03bea8d833e81871cb406140ab81de02ac5b440ef81620d6a055c5d50155023616f808c812b02541e640ab83ca0d6c05581f881db1af400740d393c6023a060c0b9017a01fc9be80be816703bc488402b8df600aa057c05b007e16248cc40a38dbe12ec250409585b2239a03cc17b26e901ce27f816a80db487c07f831280af01b402b40598b9a1944a6f40538dc20cd42ec8e54803311440d34017a4c6006400b852b02b610bc01a91b31992170200cc01724c6056c2af80590ec20bdc045812701e201cc32d801d00a6479c00c407380a6230202cc04d2ba6033400b815b00b20bac0019325090e1a44905817280b3005c02687c30ede01cc0ad86b70402014e22f8100809b005c265815a804b39c40268078802f025400b802505d201bc239808e804b01bc04a801705d2498c0f180530002009413c82df0d8e164c73f903f040620644008547069d009604a801724c60b7c0298001052e028c29587150abe1f5c0d99156802f498c29580af24c6025419d834105be14ac2af87c3297e01cc3b795d307a21ce400b8025081201641ae914b18e2190c37f9240812b02540ac8003060502be13f91ca812b1b4493187610abe0254045893502b2009c001808505f215540474095a4c6014c2af807b0332025422040198f86133416840038032000a051d73f207e3f04016402b8bba00aa020c4131f9900561478014807303640438dc70b0a1ee40208dcf099e2f349d0851f117222ec42791e911de00e46b580d3059500e601c80411b9e086406c80871b8e133c5e680af0a3e1ee42c28a6514c2346c09680d91a3619540208dcf0432021c6e384cf179a4e8445c91eb0a3e25ac5308a65015e00cc05188bf11c61ee49ee80c10542180c0b08627111201346d89361109e35ac06982530389024e3d4973e808301044988bcc810f048c5e680418162086201cc2192a3602cc66b403180320c0a011c06b00750066011801900d60bcc01d40198062008c2d482f30996006437d803905ee18cc020825b010e4a1c5178137264a114c07d81e108aa06e42c48111042e) (ReplayFast.packedGroup 6 0x2e01580110246005c1ed86c5011e01bc003801b0062004c005835f16f2074c01a8b67090226e4029802c806b074c01a400b80260f6c3628011003600ac8668007066e023c03780310f6e0e040158123002e00f402a84790902546c139828d0dc21cb402b819f00b21c2400588f50ca621240f8913d041a06da02cc6c305a9015e3708007066e1edc1c08a492d1a0b0410688590ea61d440db81a50ca6017a02ac3370f6e074c12480538ea2269201ec007066e048c00b81ef07ae131c5fb401387b61b14008808f003600c400387b70056048c00b81cf00260dd401e8337149201dc106885f11c620840588479036e0c7a01ec00706ea005c0e64031800e1edc0158123002e06d40b48337073a292442e8861041a23e43fa803d0252014c018806280a7001c0db8141219900f619b80170062028200dc0070f6e00ac0088123002e006c0da816900e20cdc1ce80a110ba23e4018c0fd0179006e003801100360cbc018806b0056048c00b83db02b6276401e897f024207bc10886df03bd00f626081e904220dd40e780358c5612e2018c06b000e078409183db00e20f5c260815b1132251a00dc06b00220f6c00d40138056004a016c38f06f1006602a830280270f6c36290cc80230f6c030400998522512003c00900260754008813f0032001c0168065017a130c28b84b7021a01fc29480e70ab222fc8b1923300d6027c09a402d8012004c0ea8011000e1f54018802d029100c600480110032001c0188db3096e07946dd809f0dd604e44b24031800e004400487d500260754016c62b1cf6029c2e580ec802700640048013048612dc2914013800e002400c802d05fe004c294801e805b130c291401980220164004813f002600b40ce80351732155c45c88ab10fe001c055803d00ca29a45e780531b8636cc00c8dbb043e27b422786b9075a56e493294ed1ada1fcc0db8da6803322fc8b1805711c622e44558165238a006428487310c0e174c2e785db00620eea01ec02d006a004c29b80091732165c01e80b90c5644ca01ec059001204fc009802d033a00d45cc8557117222ac00380ab00ea2f0c04883f300f200f2048c505089e114410f8bc480f306742ab80dd26822e5c3bb83ad00322f141e0806080eb0164004813f002600b40ce80351732155c45d91e9117222ac43f800701560654983966707e6113c10f80f726820244972845919a2292c68c80751b4201e46b28a05090604aa03cd3eb00f10246009802d001200d45cc85370b2e068c899407984ba356203ad50329ca53b41fb80a907410166004813f002600b40ce80351732155c45c88ab000e052c09882752cce113c291821f09b500b6004813f002600d403a84f50aa622fc47188bb11de22e4455814b02621cb40ca834b00b2001c2cb862b0cf65a1c3ab808f0ca6172c35e830b005a0fcc9a8931b234e0cfc4f19669000229ea03ac059006a002400985972d6222e445580751b86142c1a4931b120635b203ac03500122af402c8009027e004c2cb862b005a0fcc1c64059806a002403280b902ae01641f980130b2e00b202cc00901be07549e488b911564c6c48180be806b004c01a806080a704fc032814b1a3a342cb584035806a01ac004813f0026165c2ea819d00a6156c45f88e3104602c406e8bcf079a18ac5e096870b9615a4016405380a609d201ac00900ea004c02c808f006a175409f950303aa03745e08bcf104618ac05d83f3082901d6004813f0296023c0038009032a0d2ca8d833f0e5e037cad6862b0a3622ecb4388ef0b9603b43ab40598162014e0a581950696037c0bf80092462025423c403993c63b82008c1dd000d00260098009002603e2003c013000e03e40098007001302c4118400781321ee401a80ab000e00e410c85851b62370428092cd11724d0443f88ab1a36002409b80111b72246c22884b71ad6069c1d680311b4a035c3bb89fd07e647145e640318a024b3445c887f0729004610c8d8b273a16446d24009815602640038db10b0a1ee410c80391b82140496693411a3622e4455887f117a22746a380111b7200241ca8da4801300e46e0803501ae4e4c04880090f1a05dc4cb872d0e6a4d440d88dcf245e35aa008c4b70afd00269c9809102ee113c0e84007813200d405581950bb200441a58523098a00c43c488bd117e23e4471856d065200240a5800702620fd4262805304ee194c1858d8b048612040494009898a1b0c315831111d9001e00880ab0132148c26280310f1222fc471856d065222f447c805304ee22e44278827032a0d2c1cf83a50bb200d41ed80130b2e24c403c819d04ea0cfc19d8ef72d0e142402c87870c9e18a447686bd0d820334539880d264a47f43f0883705920834111835303ce001c0048075048d00c628b85190a02052c13a89310261004600980110a2a2b3c289851d12622f0a008c1d5013202ac2ec87b9006a004c9078e7b29ae22f445f93410c5218943c38651113a458c02b80ad0162029400f80c1065e0cd406196930d7a00c45e1896f12e62e843608d8b101a2f14097801080630cbc09280310c75030e262874f178503060ea80990156176401a94f1074613141698da91786035c23d809e8177165c3bb83eb162d028e06489b68133026407880dd006a049404f8139010a0204306849e813303c406e801301a2))) (q (ReplayFast.packedGroup 6 0x16c01bc06f006e0d040fb8297000a013c362800903c60c040fb8297000a003c0a681470436047c0478959005e06bc1c84037801e07dc01b803b024e047c1a08549011e01bc069815f145606a4034403b806e051c0a6800f03ee1b1c01c803b04f2049c08f829701a6023c4ac82a700d21794a078047061a2c5a01dc037024a06b201bc009006e078c1804037865e003c0fb86c706760d040058195000e023c037803b076e0fc4004800f2432456c2ef81f704360a5c12f8d5503960784a37801f10ba2164020884b006d012e00481f705f60be414b800f011e278c15382a904be098424c92bf016615dc08f85e5079201a2024d2b901d100de25983810bbe0c34a6780490096074c89e81ab187a058c5b24035801e00dc01a8f148083003c2118b1680730f6c0084037801e08fc11e8f0b12123d2a01ac241217a2424822402783ee278a004c195007207dc16f8059001203fc01c82e703ee00d40138041001e0b7c8fb8037102e236c408882d011e0a6402f8f1700c646942b5869d00de0174a02834304ba095c0c0405d801e3cb4119901e80830cec01cc00901fe07dc047800f019623040208039003a017201cc0ff00721b12020c00901fe003c06582010b2e018400e8041019a028c7374041801200d404780ff03ee0c0c00780cb05ae0804030801d0b2e04944f1800f03ee0d441f69006806b002407f808f03ee00d416f82e723ee0cec1a08029000e01bc0a28387280a0b8c8e580eb189e2dbc8c583671ec100d600480ff011e003c0fb80350196230402086c500bb051426583870705010607f80e3007301b40b693a7070500d600480ff03ee0c0c09282c9001e0b5c0658201000e0104166803901462d9c19c80348073165c9b98e6f092e18bc01c4041800e077407180410bfe0d8c26185c880830774b64803880130654037800f03ee002416f86c705ce00dc40b88db05d2023c164805d004e01041a0800b00ca02f402791f1095a0fc46ef8de71a9605f450590cd2206467c88b405d811e001c00482df03ee0ba417386c7065e003c0da833b06820edc0058065239631b41628b6f07e20eb48f886e700ba31ec1b381b7189d019608780c52a365012020c009062a013a004c00f0196003c00482ef02b100f600389af16ce00f4b60403981ca001a004c08f001e07dc18180390e9e049c460804100121c94005800700ce177c0fd877b0b360fc43f98065280a26bc199865680cb09740fa4041801e23043a78725000e01944d3800926ea3e7c847403983ee023c00782d70e9e08042cb877b00721c94005800f03ee07eca9e83f113c60102032c00903f61d3c33b404f80ca08cc0274065801e031a02ec00f00ba3c7a031c00f1e6a08cc813405f801e106a02ec4b3201d016e007815880831bd40ff848c8013003c0fb800880770b1c0108578801f01bc01d81f708be168c01d804102b6003c0058055037a1cda007c14f001e023a01dc06f0076010402d808f0102021419d82df03ee0fac02e801f002e048c341917f04ba02d202ec0d70eee258c1f090e50105016e01d83410042010402d403b8076040402e403b80be01ac02e803b0082048c0f0893501c6143a02fc05d0082038c04785a307b601ac01d85df04260fac00f8007066602040fb805f092e1c14249881521da0ecc812405f811e132c4f1800700d600ec07185df0666023c2fa8031036e162486480f3135d017603780610246168c02081f70032016e00583068033078418187c72d921b5c12d808b00da1b3400c809d04c9015e1a0801c8083168c02b802300ae023c037804100aa003c2cc81f700da096c9d3803f00b614b42cb89e2807f513400c400f8b32118401f8a2b015e082400781ff04e10106037808f00ae01ac01d84f7047e168c14c81f70082196202bc2df03ee01bc14b808f03ee053c16f8195054a017418080ff0d8e310c5ce805710fa0ec202ec8b3011e01bc12e82a7054a0d0419d81f7029e164c0a882df032a0ba4a02810712c247dc25a858928b653dc0be8819173a438c1de910280830a94020911680b3023c4f1806e80af426488b4055811e002c11040538532009201ec1d70a9e165c370833328e201cca87401d803a023a01ad29106c500761f780cb00da0074489803d15ae03fc0ee80070b961d3c0718a370a06499401a837b2cd611e408d89251cf60cc431587de807b0fbc06580ff05f60a3c71285e901ea2bfa00ec3ef019603fc712806d15ae17a42f6803d0996046400e80d50fc500f60658e2500da132c17589e3052e15bc0d9917f2b8610bc01e80e101c500f60ee8b010c8e33e45da403582aa064a018c1bf011d006e2f28158802704ec1478259056500460ad806080170f6c008801300ba00441ed80130006002c0918017011e01bc003801b177609740468296803700441ed80130016177c36288e1007e286c16f801a80570a3c1528ee08027001c037808f00160044091801700260b7c0158bbb04ba00b600082968057004c00585df07b61b14015800102e100ae00982df0016177c1ed801b800601bc36280431765004e003806f011e002c2ef80110246005c1ed86c500262eec240951b04ba1ad400d802b06ea392471d8d5d1c9a0cc45ca402b97fa2fd44dc8b951805006e1ed809b06ea050a009c00b0022048c1ed86c5219a11240a180b1016d) (q (ReplayFast.packedGroup 5 0x13dc02c4001803e00a40008057003d000600f81e3000200240a284f7000e0cbc19d931924320c0405e802d039607840ae885d10c2209c8e38021001e009c5da838b21ee1dd427f92cc8043172c10680a3004217fa016c197001e258200fc01f09ee0034392802d05ee00b400f84f7001a1c9435e80e308be0bbc1f8809724ca1fca016c01f09ee0034657874f00da056412d800305f200b401980d3141d00ce001802700662ed200fc4f7003d004e009808e8013002420740398442023a01bc15f011d00d6394808e806700241f2402f9456023a016d3a7011d00ae0048fae804b097c047402380123ea2010c0090489007e010800307e20034460869102b211b4147874f003e001c04782f705d6047c8ad802503b60124825817313722a544d395d30a32008c9484021801a007c04780210012117c17c868313c6097c2c480f3021e0f944d34023800e276c5b34021804e00240068159023e049c460808f02061d3c4f186831dc207fc007825f0bbe2d9c2f2806907260f242bb401f80420a3c102800d0046023c0a9815911820fc408f81db003e0096a9384870a623d640b94021801200347d7808f00463c541ed868313c600ac7c080330049003e037808f04ba0d843cb8086801b000400680091f950036007800d0682002c0478007036a01bc0358001065e00b40218021058e074c4a888610fea48cc63581b72a7a009a016c00f001a0544047800100de057c0428081005e0d0414b85d504c2097415389630fae042c0138b67002e1b642538496801b01bc007800d001200047758fdd052e00140198f89004a0d04005402580a6023a006c025001e003401683411bdd00b600682f5002e049400480010682002c2ef8d010a65003601a8001052e023c002825f054e00b42f281dd001900d600b8001052e023c016c00905ea000412e8341024a177c5b38532804b01bc1db808f001e0d042ef800b0676000476b8299000e0a5c4f1825d04be00b4012803d2d82131433b40258012433478f80251f0500b60f080451aa9003e0378009001e0d040058001065e053c003808f005a09741538963006a00dc013803907ca315c73f4039a0ea02f201bc47b0336048cb5e818c806b00247e7402780123ed2007c009000200b400296de8013009c16f8009001e07dc2658051011e0bec2cb804d0b4a0a1416f858f00f602242474027804e00dc00481f701fe0bea013c037001e032c01d8027024a049c01c808f03ee0a5c0078037118209e4363800922b6097c00d8047061a3c7c5b3953d2d16110c0254027806e003c0fb8ee1004e0af455f82990069009e01b81f7001e3b84013808e8077) (ReplayFast.packedGroup 4 0x6f0002003c00580090d8a000c0028cf9001a001c0088017214a060c0c693f702f90046003800f0016002400086c50006001467c800d031e423c23f83750842363c00a8183022d003e0048003000a33e4006828f0002077400786910026423c23f88c1044d003e004800d000600140008691002609b2006c00100aa003c00482050006001467c828f00020774003869100260044006818a8023063c19881151076339c23f400f8012000c00280010016003c03e9720801f00040048003051e002c00286910026585c00381dd19f2004419880190036025435a8269001d006e3ef837506d22e7a00cc0090006002c93282eb2e410046000800900060a3c005961703ba001467c8b670672025435a800f8a6e087c01a85a6801300240008010801b07843e383c50d9a121c2dc80308013001400680090b2e00040b0815904b61664021800f007d0036000800b000a0c0c07f8009000e01540158f5f004606348c8874f0312060a004c0050002005c0918007060603fc00c800b0072063c015802306ea060a002c2df001a1524000c01f07de000400f801d000a068408e869102e500160008691003e05640938683004a001400d84990721000600f83ef0002002400f82f1023e049c017803707d201a2004c00105e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38280 : (runProg 6 (evenMask 217) (s38280,get4 s38280 0) p38280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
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
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h34 h38 h70 h76 h84 h88 h90 h94 h96 h98 h102 h104 h106 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,Z7330,(R u1 Z3 1)⟩,⟨(R Z888 u26 26),(R Z4342 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1917,Z5184,Z1917,Z1917⟩,⟨(R u49 Z2706 49),Z5786,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3682,(R (R Z7593 u34 34) u98 98),(R u76 Z176 76)⟩,⟨(R u6 Z1084 6),(R Z4624 u106 106),(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨Z2143,(R (R Z5293 u84 84) u106 106),Z2143,Z2143⟩,⟨Z2886,Z6344,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R (R Z7755 u34 34) u98 98),(R u65 Z437 65)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z4792 u106 106),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2349,Z5411,Z2349,Z2349⟩,⟨Z3086,Z6776,Z3086,Z3086⟩⟩,⟨⟨(R u6 Z682 6),Z4168,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5077 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),(R Z5692 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),Z7176,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,(R (R (R Z7357 u34 34) u98 98) u108 108),(R u65 Z26 65)⟩,⟨Z960,Z4456,Z960,Z960⟩,⟨(R Z2002 u40 40),(R Z5202 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2753,(R Z5839 u106 106),Z2753,Z2753⟩⟩,⟨⟨(R Z244 u70 70),Z3722,(R (R (R Z7647 u34 34) u98 98) u108 108),(R Z244 u70 70)⟩,⟨(R Z1153 u24 24),(R Z4668 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,(R Z5312 u84 84),Z2212,Z2212⟩,⟨(R u49 Z2927 49),(R (R Z6535 u34 34) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3978,(R Z7788 u108 108),(R u90 Z491 90)⟩,⟨Z1383,(R Z4853 u96 96),Z1383,Z1383⟩,⟨(R u38 Z2365 38),Z5470,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3119,(R Z6833 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z728 15),(R Z4208 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),(R Z5726 u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3259 127),Z7200,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R (R Z7424 u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z986,(R Z4516 u96 96),Z986,Z986⟩,⟨(R u104 Z2076 104),(R Z5237 u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2800 u102 102),Z5857,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,Z7687,(R u15 Z308 15)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4714,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2250,(R Z5356 u106 106),Z2250,Z2250⟩,⟨Z2968,(R (R Z6560 u34 34) u98 98),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z556 79),Z4020,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z4878,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5601 u96 96) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),(R Z6874 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4244 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R Z5140 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2633 113),(R Z5745 u96 96),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),(R Z7246 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z7459,(R u65 Z127 65)⟩,⟨Z1053,(R Z4545 u96 96),Z1053,Z1053⟩,⟨Z2104,(R (R Z5262 u84 84) u96 96),Z2104,Z2104⟩,⟨(R u127 Z2841 127),(R (R Z6131 u34 34) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3828,(R Z7727 u94 94),(R u88 Z385 88)⟩,⟨Z1277,Z4766,Z1277,Z1277⟩,⟨Z2321,Z5378,Z2321,Z2321⟩,⟨(R u63 Z3025 63),Z6748,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4126,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1497 u94 94),(R Z5057 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2500 104),(R Z5655 u96 96),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3209,(R (R (R Z7118 u34 34) u94 94) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4290,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1828,(R Z5165 u106 106),Z1828,Z1828⟩,⟨Z2669,(R Z5769 u106 106),Z2669,Z2669⟩,⟨Z3351,(R Z7286 u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7340,(R u1 Z8 1)⟩,⟨Z909,Z4356,Z909,Z909⟩,⟨(R Z1922 u102 102),Z5188,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2718 49),(R Z5819 u106 106),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3688,(R Z7623 u108 108),(R Z190 u84 84)⟩,⟨Z1094,Z4640,Z1094,Z1094⟩,⟨Z2152,(R (R Z5297 u84 84) u106 106),Z2152,Z2152⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6412 u34 34) u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R (R (R Z7759 u34 34) u98 98) u108 108),(R u65 Z447 65)⟩,⟨Z1349,(R Z4806 u106 106),Z1349,Z1349⟩,⟨(R u38 Z2353 38),Z5415,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3093,(R Z6788 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z690,Z4176,Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5082,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),Z5704,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),(R Z7183 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R (R Z7361 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R Z965 u84 84),(R Z4470 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2009 104),(R Z5206 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u38 Z2765 38),(R Z5843 u106 106),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u6 Z258 6),Z3732,(R (R Z7651 u34 34) u98 98),(R u6 Z258 6)⟩,⟨(R u88 Z1159 88),Z4680,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2231,(R Z5320 u106 106),Z2231,Z2231⟩,⟨(R u113 Z2940 113),(R (R Z6540 u34 34) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3988,Z7806,(R u90 Z502 90)⟩,⟨Z1390,(R Z4857 u96 96),Z1390,Z1390⟩,⟨Z2371,Z5487,Z2371,Z2371⟩,⟨(R Z3123 u108 108),(R (R Z6839 u34 34) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4215 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),(R (R Z5732 u96 96) u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3264,(R Z7227 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R (R (R Z7434 u34 34) u94 94) u98 98),(R u1 Z89 1)⟩,⟨(R Z995 u24 24),(R (R Z4528 u96 96) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5244 u84 84),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2804 u102 102),Z5862,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3767,(R (R (R (R Z7692 u34 34) u94 94) u98 98) u108 108),(R u79 Z331 79)⟩,⟨Z1235,(R Z4751 u84 84),Z1235,Z1235⟩,⟨Z2259,Z5362,Z2259,Z2259⟩,⟨(R Z2989 u26 26),(R (R Z6566 u34 34) u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z599 76),Z4030,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1455,(R Z4884 u106 106),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,Z6878,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z757 79),Z4254,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1801,(R Z5144 u96 96),Z1801,Z1801⟩,⟨Z2645,(R Z5749 u96 96),Z2645,Z2645⟩,⟨(R u127 Z3298 127),(R (R Z7251 u34 34) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R Z7480 u108 108),Z139⟩,⟨Z1063,(R Z4549 u96 96),Z1063,Z1063⟩,⟨Z2121,(R (R Z5267 u84 84) u96 96),Z2121,Z2121⟩,⟨(R u127 Z2850 127),(R (R Z6194 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3832,(R (R (R Z7736 u34 34) u98 98) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1318 90),(R Z4772 u84 84),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2329,(R Z5390 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3049 127),(R (R Z6754 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4140,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R (R Z5062 u84 84) u96 96),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z5660 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3217,(R (R Z7129 u34 34) u98 98),Z3217,Z3217⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4300,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1850 104),Z5169,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2681,(R Z5773 u106 106),Z2681,Z2681⟩,⟨Z3359,Z7292,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z7344 u94 94),(R u1 Z18 1)⟩,⟨Z923,Z4422,Z923,Z923⟩,⟨(R u38 (R u6 Z1934 6) 38),Z5192,(R u38 (R u6 Z1934 6) 38),(R u38 (R u6 Z1934 6) 38)⟩,⟨(R u113 Z2732 113),Z5823,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u6 (R u1 Z201 1) 6),Z3704,(R (R Z7638 u94 94) u108 108),(R u6 (R u1 Z201 1) 6)⟩,⟨(R u88 Z1106 88),(R Z4656 u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2162 u34 34),(R Z5301 u84 84),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u88 Z2900 88),(R (R Z6456 u34 34) u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z455,Z3880,(R (R Z7763 u34 34) u98 98),Z455⟩,⟨Z1364,(R Z4838 u96 96),Z1364,Z1364⟩,⟨(R u38 Z2357 38),(R Z5443 u96 96),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3097,(R Z6813 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z710,Z4186,Z710,Z710⟩,⟨Z1619,Z5086,Z1619,Z1619⟩,⟨Z2541,(R Z5709 u96 96),Z2541,Z2541⟩,⟨(R u127 Z3251 127),Z7187,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z7375,Z35⟩,⟨Z972,Z4492,Z972,Z972⟩,⟨(R u104 Z2062 104),(R (R Z5211 u84 84) u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u38 Z2773 38),(R Z5847 u106 106),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u38 (R u6 Z262 6) 38),Z3739,Z7675,(R u38 (R u6 Z262 6) 38)⟩,⟨Z1167,Z4693,Z1167,Z1167⟩,⟨(R Z2238 u108 108),(R Z5341 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2952 113),(R (R (R Z6549 u34 34) u98 98) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4004,(R Z7843 u108 108),(R u15 Z531 15)⟩,⟨Z1399,Z4862,Z1399,Z1399⟩,⟨Z2390,(R Z5491 u106 106),Z2390,Z2390⟩,⟨(R u63 Z3136 63),(R (R Z6844 u34 34) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4228 u84 84) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1771,(R Z5127 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2598 49),(R (R Z5736 u96 96) u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3268 63),Z7236,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R Z7442 u94 94),(R u1 Z100 1)⟩,⟨Z1037,(R Z4534 u96 96),Z1037,Z1037⟩,⟨Z2084,(R Z5253 u84 84),Z2084,Z2084⟩,⟨(R u63 Z2811 63),Z5871,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3774,(R (R (R Z7696 u34 34) u94 94) u98 98),(R u79 Z341 79)⟩,⟨(R Z1257 u26 26),(R Z4757 u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2268 u12 12),(R Z5367 u96 96),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u90 Z2998 90),Z6624,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 Z608 76),Z4038,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1471,(R Z4888 u106 106),Z1471,Z1471⟩,⟨Z2470,Z5616,Z2470,Z2470⟩,⟨Z3195,(R (R Z7043 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z762 15),(R Z4270 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1812,Z5149,Z1812,Z1812⟩,⟨Z2655,(R Z5761 u106 106),Z2655,Z2655⟩,⟨Z3319,(R (R Z7255 u34 34) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3651,(R (R Z7568 u34 34) u98 98),Z160⟩,⟨Z1071,(R Z4564 u106 106),Z1071,Z1071⟩,⟨(R Z2131 u106 106),(R Z5272 u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2860,Z6228,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R (R Z7740 u34 34) u98 98),(R u1 Z415 1)⟩,⟨(R u90 Z1328 90),(R (R Z4777 u84 84) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2340,(R Z5397 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3057 127),Z6762,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4146 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,(R Z5067 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2525 113),Z5668,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3226 u94 94),(R (R Z7134 u34 34) u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4310,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5174 u106 106),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2694,Z5777,Z2694,Z2694⟩,⟨Z3392,Z7299,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z7351 u94 94),(R u65 Z22 65)⟩,⟨Z935,(R Z4444 u106 106),Z935,Z935⟩,⟨Z1989,(R (R Z5197 u84 84) u96 96),Z1989,Z1989⟩,⟨(R u113 Z2743 113),Z5829,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R Z7642 u94 94),(R u65 Z233 65)⟩,⟨Z1129,(R Z4660 u106 106),Z1129,Z1129⟩,⟨Z2203,(R Z5308 u84 84),Z2203,Z2203⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R (R Z6495 u34 34) u94 94) u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3884,(R (R Z7767 u34 34) u98 98),(R (R Z483 u12 12) u26 26)⟩,⟨Z1376,Z4848,Z1376,Z1376⟩,⟨Z2361,(R Z5458 u96 96),Z2361,Z2361⟩,⟨Z3108,Z6826,Z3108,Z3108⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4194 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1629,Z5094,Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R Z5714 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),Z7193,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3536,Z7392,(R u6 (R u1 Z40 1) 6)⟩,⟨Z979,Z4502,Z979,Z979⟩,⟨(R u104 Z2066 104),(R Z5218 u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2788,(R Z5851 u106 106),Z2788,Z2788⟩⟩,⟨⟨(R u6 Z268 6),Z3758,Z7682,(R u6 Z268 6)⟩,⟨(R u88 Z1218 88),Z4700,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2244,Z5350,Z2244,Z2244⟩,⟨(R u113 Z2958 113),(R (R Z6555 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4008 u96 96),(R Z7847 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1420 u12 12) u26 26),Z4866,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R Z2398 u102 102),(R Z5587 u96 96),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3152 127),(R Z6851 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4236 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,Z5135,Z1787,Z1787⟩,⟨(R u113 Z2622 113),(R Z5741 u96 96),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),(R Z7242 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R (R (R Z7448 u34 34) u98 98) u108 108),(R u65 Z116 65)⟩,⟨Z1046,(R Z4539 u96 96),Z1046,Z1046⟩,⟨Z2090,(R Z5257 u84 84),Z2090,Z2090⟩,⟨(R u63 Z2826 63),(R (R Z5991 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z3813,(R (R Z7723 u94 94) u108 108),Z349⟩,⟨(R u90 Z1264 90),Z4762,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2316,(R Z5372 u96 96),Z2316,Z2316⟩,⟨(R u90 Z3009 90),(R Z6737 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4046,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1493,Z4893,Z1493,Z1493⟩,⟨(R Z2478 u40 40),Z5641,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3199,Z7065,Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4282,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1817,Z5153,Z1817,Z1817⟩,⟨Z2665,Z5765,Z2665,Z2665⟩,⟨Z3324,Z7270,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3661,(R (R Z7588 u34 34) u98 98),(R Z165 u12 12)⟩,⟨Z1076,Z4576,Z1076,Z1076⟩,⟨Z2137,(R Z5276 u84 84),Z2137,Z2137⟩,⟨(R (R Z2882 u24 24) u40 40),Z6288,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3860,(R (R Z7745 u34 34) u98 98),(R u1 Z424 1)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z4783 u84 84),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2344,(R Z5402 u106 106),Z2344,Z2344⟩,⟨Z3068,(R Z6768 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z659 79),Z4152,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1521 u26 26),(R Z5072 u84 84),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2529 113),(R Z5687 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),(R Z7164 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z877,Z4323,Z877,Z877⟩,⟨Z1897,Z5178,Z1897,Z1897⟩,⟨(R Z2698 u84 84),Z5782,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3405,(R Z7321 u94 94),Z3405,Z3405⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R Z7332 u94 94),(R u1 Z4 1)⟩,⟨(R Z889 u26 26),(R Z4344 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1918 u102 102),Z5185,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),Z5787,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3683,(R (R Z7594 u34 34) u98 98),(R u76 Z178 76)⟩,⟨Z1085,Z4628,Z1085,Z1085⟩,⟨Z2146,(R (R Z5294 u84 84) u106 106),Z2146,Z2146⟩,⟨(R u88 Z2889 88),(R (R Z6409 u34 34) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R (R Z7756 u34 34) u98 98),(R u65 Z440 65)⟩,⟨(R (R u90 Z1340 90) u94 94),Z4795,(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u38 Z2350 38),Z5412,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3087,Z6777,Z3087,Z3087⟩⟩,⟨⟨(R u6 Z685 6),Z4170,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5078,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z5696,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R Z7177 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,(R (R Z7358 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z961,Z4458,Z961,Z961⟩,⟨(R u104 Z2004 104),(R Z5203 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2755,(R Z5840 u106 106),Z2755,Z2755⟩⟩,⟨⟨(R u6 Z249 6),Z3725,(R (R Z7648 u34 34) u98 98),(R u6 Z249 6)⟩,⟨(R Z1154 u24 24),(R Z4672 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,Z5315,Z2214,Z2214⟩,⟨(R u49 Z2929 49),(R (R Z6536 u34 34) u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 Z496 76),(R Z3982 u84 84),(R Z7789 u108 108),(R u76 Z496 76)⟩,⟨Z1387,(R Z4854 u96 96),Z1387,Z1387⟩,⟨(R u38 Z2366 38),Z5471,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3120 u108 108),(R (R Z6834 u94 94) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4210 u84 84) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5117,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),(R Z5729 u96 96),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3260 127),(R Z7216 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R Z7429 u108 108),(R u65 Z69 65)⟩,⟨Z990,(R Z4522 u96 96),Z990,Z990⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5240 u84 84) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2801,Z5858,Z2801,Z2801⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R (R (R Z7688 u34 34) u94 94) u98 98),(R u15 Z309 15)⟩,⟨(R (R u88 Z1232 88) u96 96),Z4716,(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2253,Z5359,Z2253,Z2253⟩,⟨Z2977,(R (R Z6562 u34 34) u98 98),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z557 79),(R Z4022 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z4879,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),(R Z6875 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4246 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1798,(R (R Z5141 u96 96) u106 106),Z1798,Z1798⟩,⟨(R u113 Z2634 113),(R Z5746 u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3293 127),(R Z7247 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z7465,(R u65 Z128 65)⟩,⟨Z1057,(R Z4546 u96 96),Z1057,Z1057⟩,⟨Z2105,(R (R Z5264 u84 84) u96 96),Z2105,Z2105⟩,⟨(R u127 Z2846 127),(R (R Z6132 u34 34) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 Z386 104),Z3829,(R Z7730 u94 94),(R u104 Z386 104)⟩,⟨Z1287,Z4767,Z1287,Z1287⟩,⟨Z2326,Z5379,Z2326,Z2326⟩,⟨(R u63 Z3031 63),Z6749,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4128,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R Z5058 u84 84),Z1499,Z1499⟩,⟨(R Z2503 u108 108),(R (R Z5656 u96 96) u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3211,(R (R Z7123 u94 94) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z793 79),Z4292,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1838,Z5166,Z1838,Z1838⟩,⟨Z2670,(R Z5770 u106 106),Z2670,Z2670⟩,⟨Z3352,Z7287,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z7341,(R u1 Z9 1)⟩,⟨(R Z913 u84 84),Z4358,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1923,Z5189,Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R Z5820 u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3697,(R Z7624 u108 108),Z194⟩,⟨(R u6 Z1095 6),Z4648,(R u6 Z1095 6),(R u6 Z1095 6)⟩,⟨Z2155,(R Z5298 u84 84),Z2155,Z2155⟩,⟨(R u104 Z2897 104),Z6444,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3877,(R (R (R Z7760 u34 34) u98 98) u108 108),(R u65 Z449 65)⟩,⟨Z1350,(R Z4827 u96 96),Z1350,Z1350⟩,⟨Z2354,Z5417,Z2354,Z2354⟩,⟨Z3094,Z6790,Z3094,Z3094⟩⟩,⟨⟨(R u6 Z691 6),Z4178,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5083,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z5705,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3248 127),Z7184,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3514,(R Z7365 u108 108),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z4472 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2010 104),(R Z5207 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u38 Z2767 38),(R Z5844 u106 106),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u6 Z259 6),Z3733,(R Z7655 u108 108),(R u6 Z259 6)⟩,⟨(R u88 Z1161 88),Z4684,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2235,Z5323,Z2235,Z2235⟩,⟨(R u113 Z2943 113),(R (R Z6546 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z512,Z3990,(R Z7809 u108 108),Z512⟩,⟨Z1392,(R Z4858 u96 96),Z1392,Z1392⟩,⟨Z2377,(R Z5488 u106 106),Z2377,Z2377⟩,⟨Z3124,(R (R Z6840 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z734 15),(R Z4216 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5123,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u98 98),(R (R Z5733 u96 96) u106 106),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u63 Z3265 63),(R (R Z7228 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R (R Z7439 u94 94) u108 108),(R u1 Z90 1)⟩,⟨(R Z996 u24 24),(R Z4529 u96 96),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 Z2081 104),(R (R Z5247 u84 84) u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2805 u102 102),Z5865,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3769,(R (R (R Z7693 u34 34) u94 94) u98 98),(R u79 Z334 79)⟩,⟨Z1247,Z4752,Z1247,Z1247⟩,⟨Z2263,(R Z5363 u96 96),Z2263,Z2263⟩,⟨(R Z2990 u26 26),(R (R Z6567 u34 34) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u76 Z602 76),Z4032,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1456,(R Z4885 u106 106),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5610 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z6881,Z3177,Z3177⟩⟩,⟨⟨Z758,Z4256,Z758,Z758⟩,⟨Z1808,(R Z5145 u96 96),Z1808,Z1808⟩,⟨Z2647,(R Z5750 u96 96),Z2647,Z2647⟩,⟨(R Z3316 u96 96),(R (R (R Z7252 u34 34) u98 98) u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R Z7481 u108 108),Z141⟩,⟨Z1064,(R Z4550 u96 96),Z1064,Z1064⟩,⟨Z2122,(R Z5269 u84 84),Z2122,Z2122⟩,⟨(R u127 Z2852 127),(R (R Z6195 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3842,(R (R Z7737 u34 34) u98 98),Z406⟩,⟨(R u90 Z1322 90),(R (R Z4773 u84 84) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2330,Z5392,Z2330,Z2330⟩,⟨(R u127 Z3050 127),(R Z6759 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4142,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1508,(R Z5063 u84 84),Z1508,Z1508⟩,⟨(R u49 Z2518 49),(R Z5661 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3220,(R (R Z7131 u34 34) u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4302,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1851 104),Z5171,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2684,Z5774,Z2684,Z2684⟩,⟨Z3372,(R Z7296 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z7347 u94 94),(R u65 Z19 65)⟩,⟨Z925,(R Z4426 u96 96),Z925,Z925⟩,⟨(R u38 (R u6 Z1944 6) 38),(R Z5193 u84 84),(R u38 (R u6 Z1944 6) 38),(R u38 (R u6 Z1944 6) 38)⟩,⟨(R u113 Z2733 113),Z5824,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3706,(R Z7639 u94 94),(R u1 Z211 1)⟩,⟨Z1109,(R Z4657 u106 106),Z1109,Z1109⟩,⟨Z2189,(R Z5303 u84 84),Z2189,Z2189⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6482,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z459,Z3881,(R (R Z7764 u34 34) u98 98),Z459⟩,⟨Z1366,(R Z4842 u106 106),Z1366,Z1366⟩,⟨Z2358,(R Z5447 u106 106),Z2358,Z2358⟩,⟨Z3099,(R Z6818 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4188,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1622,Z5087,Z1622,Z1622⟩,⟨(R u49 Z2542 49),(R (R Z5710 u96 96) u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),Z7190,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3522,Z7385,(R u6 (R u1 Z36 1) 6)⟩,⟨Z973,Z4494,Z973,Z973⟩,⟨(R u104 Z2063 104),(R Z5212 u84 84),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2775,(R Z5848 u106 106),Z2775,Z2775⟩⟩,⟨⟨(R u38 (R u6 Z263 6) 38),Z3741,(R Z7678 u108 108),(R u38 (R u6 Z263 6) 38)⟩,⟨Z1181,Z4694,Z1181,Z1181⟩,⟨(R Z2240 u108 108),Z5342,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2953 113),(R (R (R Z6550 u34 34) u98 98) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4005 u96 96),(R Z7844 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,Z4863,Z1401,Z1401⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5492 u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3137 63),(R (R Z6845 u34 34) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4230 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1772,Z5128,Z1772,Z1772⟩,⟨(R u49 Z2609 49),(R (R Z5737 u96 96) u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3269 63),Z7237,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,(R (R Z7444 u34 34) u98 98),(R u1 Z102 1)⟩,⟨Z1038,(R Z4536 u96 96),Z1038,Z1038⟩,⟨Z2086,(R Z5254 u84 84),Z2086,Z2086⟩,⟨(R u63 Z2814 63),Z5872,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3793,(R Z7699 u94 94),(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),Z4758,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R Z5369 u96 96),Z2295,Z2295⟩,⟨Z3002,Z6668,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z612 76),Z4040,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1473,Z4889,Z1473,Z1473⟩,⟨(R Z2475 u40 40),(R Z5634 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3196,Z7050,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z766 15),(R Z4272 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,(R Z5150 u106 106),Z1813,Z1813⟩,⟨Z2660,Z5762,Z2660,Z2660⟩,⟨Z3320,(R (R Z7256 u34 34) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3654,(R (R (R Z7578 u34 34) u94 94) u98 98),(R Z162 u12 12)⟩,⟨Z1072,Z4568,Z1072,Z1072⟩,⟨(R Z2133 u106 106),(R Z5273 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2870,(R (R Z6254 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z420 1),Z3854,(R (R Z7742 u34 34) u98 98),(R u1 Z420 1)⟩,⟨(R u90 Z1329 90),(R Z4780 u84 84),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2341,(R Z5399 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3061 127),Z6763,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4147 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1515,(R Z5069 u84 84),Z1515,Z1515⟩,⟨(R u113 Z2526 113),Z5669,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3227 u94 94),(R (R Z7135 u34 34) u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4312,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5175 u106 106),Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z5779,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3395,(R Z7302 u108 108),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R (R Z7353 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z939,Z4448,Z939,Z939⟩,⟨Z1990,(R Z5198 u84 84),Z1990,Z1990⟩,⟨(R u113 Z2744 113),Z5831,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R (R Z7643 u34 34) u98 98),(R u65 Z237 65)⟩,⟨Z1141,(R Z4662 u106 106),Z1141,Z1141⟩,⟨Z2204,(R Z5309 u84 84),Z2204,Z2204⟩,⟨Z2912,(R (R (R Z6496 u34 34) u94 94) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R Z484 u26 26),Z3885,(R (R Z7768 u34 34) u98 98),(R Z484 u26 26)⟩,⟨Z1377,(R Z4849 u96 96),Z1377,Z1377⟩,⟨(R u38 Z2362 38),(R Z5462 u96 96),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3112,Z6827,Z3112,Z3112⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4202 u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1630 u24 24),(R Z5095 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2548 49),(R Z5715 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3256 127),(R Z7197 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3539,Z7395,(R u6 (R u1 Z41 1) 6)⟩,⟨Z980,Z4510,Z980,Z980⟩,⟨(R u104 Z2073 104),(R Z5220 u84 84),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2790,(R Z5852 u106 106),Z2790,Z2790⟩⟩,⟨⟨Z300,Z3759,Z7684,Z300⟩,⟨(R u88 Z1224 88),Z4708,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2245,Z5351,Z2245,Z2245⟩,⟨Z2961,(R (R Z6556 u34 34) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),Z4010,Z7850,(R u79 Z550 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z4867,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5594,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3153 127),(R Z6858 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4238 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,Z5136,Z1788,Z1788⟩,⟨(R u113 Z2623 113),(R Z5742 u96 96),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),(R (R Z7243 u94 94) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R (R Z7450 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z1048,(R Z4540 u96 96),Z1048,Z1048⟩,⟨Z2093,(R (R Z5258 u84 84) u96 96),Z2093,Z2093⟩,⟨(R u127 Z2834 127),(R (R Z5992 u34 34) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3823,(R (R Z7724 u94 94) u108 108),Z353⟩,⟨(R u90 Z1265 90),Z4763,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2317,Z5374,Z2317,Z2317⟩,⟨(R Z3012 u106 106),(R (R Z6738 u34 34) u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4048,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1494 u94 94),Z4899,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2479 u40 40),Z5648,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3200,(R (R Z7072 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z786 79),Z4284,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,Z5154,Z1818,Z1818⟩,⟨Z2666,Z5766,Z2666,Z2666⟩,⟨Z3325,(R Z7283 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3665,(R (R Z7589 u34 34) u98 98),(R Z166 u12 12)⟩,⟨Z1081,Z4580,Z1081,Z1081⟩,⟨Z2139,(R (R Z5285 u84 84) u106 106),Z2139,Z2139⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6310 u34 34) u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,(R (R Z7746 u34 34) u98 98),(R u1 Z426 1)⟩,⟨(R (R u90 Z1336 90) u94 94),Z4786,(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2345,Z5404,Z2345,Z2345⟩,⟨Z3071,(R (R Z6769 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),Z4158,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1522 u26 26),Z5073,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2530 113),(R Z5689 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),Z7170,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4326 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1911,Z5179,Z1911,Z1911⟩,⟨(R Z2699 u84 84),Z5783,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3412,(R (R Z7322 u34 34) u98 98),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R (R Z7333 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R u90 Z907 90),Z4350,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1919 u102 102),Z5186,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2713 49),Z5788,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3684,(R (R Z7595 u34 34) u98 98),(R u76 Z182 76)⟩,⟨(R u6 Z1086 6),Z4634,(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨Z2148,(R (R Z5295 u84 84) u106 106),Z2148,Z2148⟩,⟨(R u104 Z2891 104),(R (R Z6410 u34 34) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R (R Z7757 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1341,Z4797,Z1341,Z1341⟩,⟨Z2351,Z5413,Z2351,Z2351⟩,⟨Z3091,Z6778,Z3091,Z3091⟩⟩,⟨⟨(R u6 Z688 6),Z4172,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5080,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z5702,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),(R (R Z7178 u34 34) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3508,(R (R Z7359 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z962,Z4460,Z962,Z962⟩,⟨(R u104 Z2006 104),(R Z5204 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u38 Z2756 38),(R Z5841 u106 106),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u38 (R u6 Z251 6) 38),Z3729,(R (R Z7649 u34 34) u98 98),(R u38 (R u6 Z251 6) 38)⟩,⟨(R u88 Z1156 88),Z4676,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2229,(R Z5316 u96 96),Z2229,Z2229⟩,⟨(R u49 Z2930 49),(R (R Z6538 u34 34) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z3984 u84 84),(R Z7803 u108 108),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1388,(R Z4855 u96 96),Z1388,Z1388⟩,⟨Z2367,(R Z5481 u106 106),Z2367,Z2367⟩,⟨(R Z3121 u108 108),(R Z6836 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4212 u84 84) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5120 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z5730 u96 96),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3261 127),(R (R Z7217 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3559,Z7431,(R (R Z87 u70 70) u98 98)⟩,⟨(R Z992 u24 24),(R Z4524 u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5241 u84 84),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z2802 u102 102),Z5859,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3764,(R (R (R Z7689 u34 34) u94 94) u98 98),(R u15 Z320 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4720,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2254,Z5360,Z2254,Z2254⟩,⟨Z2986,(R (R Z6563 u34 34) u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z593 76),(R Z4024 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1452,Z4882,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5605 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),(R Z6876 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4248 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,(R Z5142 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2635 113),(R Z5747 u96 96),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),(R (R Z7248 u34 34) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7466,(R u65 Z129 65)⟩,⟨Z1058,(R Z4547 u96 96),Z1058,Z1058⟩,⟨Z2107,(R (R Z5265 u84 84) u96 96),Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6186,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3830,(R Z7731 u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1316 90),(R Z4768 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2327,Z5380,Z2327,Z2327⟩,⟨(R u63 Z3037 63),Z6752,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4130,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1502,(R Z5060 u84 84),Z1502,Z1502⟩,⟨(R u49 Z2510 49),(R Z5657 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,(R Z7125 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z811,Z4294,Z811,Z811⟩,⟨(R (R Z1840 u34 34) u40 40),Z5167,(R (R Z1840 u34 34) u40 40),(R (R Z1840 u34 34) u40 40)⟩,⟨Z2671,(R Z5771 u106 106),Z2671,Z2671⟩,⟨Z3353,Z7290,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,Z7342,(R u1 Z12 1)⟩,⟨Z917,Z4362,Z917,Z917⟩,⟨(R u38 Z1932 38),Z5190,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2727 113),(R Z5821 u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u6 (R u1 Z199 1) 6),Z3699,Z7632,(R u6 (R u1 Z199 1) 6)⟩,⟨(R u6 Z1096 6),(R Z4650 u106 106),(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨(R Z2158 u34 34),(R Z5299 u84 84),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u88 Z2898 88),(R (R Z6454 u34 34) u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R (R (R Z7761 u34 34) u98 98) u108 108),(R u65 Z450 65)⟩,⟨Z1356,Z4834,Z1356,Z1356⟩,⟨Z2355,Z5431,Z2355,Z2355⟩,⟨Z3095,Z6791,Z3095,Z3095⟩⟩,⟨⟨Z694,Z4180,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5084,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),Z5706,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3249 127),Z7185,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,Z7366,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z4482,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z5209 u84 84),Z2029,Z2029⟩,⟨Z2768,(R Z5845 u106 106),Z2768,Z2768⟩⟩,⟨⟨(R u38 (R u6 Z260 6) 38),Z3735,Z7656,(R u38 (R u6 Z260 6) 38)⟩,⟨(R u88 Z1162 88),Z4688,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2236 u108 108),Z5325,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2946 113),(R (R Z6547 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4000,(R Z7833 u108 108),(R u15 Z524 15)⟩,⟨Z1393,Z4860,Z1393,Z1393⟩,⟨Z2378,(R Z5489 u106 106),Z2378,Z2378⟩,⟨(R u63 Z3127 63),(R (R Z6842 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4224 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z5125,Z1765,Z1765⟩,⟨Z2594,(R (R Z5734 u96 96) u106 106),Z2594,Z2594⟩,⟨(R u63 Z3266 63),(R Z7233 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R Z7440 u94 94),(R u1 Z91 1)⟩,⟨Z1023,(R Z4530 u96 96),Z1023,Z1023⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5248 u84 84),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2806,Z5868,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3771,(R (R (R Z7694 u34 34) u94 94) u98 98),(R u79 Z335 79)⟩,⟨Z1248,Z4755,Z1248,Z1248⟩,⟨(R Z2264 u12 12),(R Z5365 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2992,(R (R Z6568 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z603 76),Z4034,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1465,(R Z4886 u106 106),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5614,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3190,Z6882,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z760 15),Z4262,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R Z5146 u96 96),Z1809,Z1809⟩,⟨Z2652,(R Z5751 u96 96),Z2652,Z2652⟩,⟨Z3317,(R (R Z7253 u34 34) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z147,Z3647,Z7486,Z147⟩,⟨Z1065,(R Z4552 u96 96),Z1065,Z1065⟩,⟨Z2125,(R (R Z5270 u84 84) u106 106),Z2125,Z2125⟩,⟨Z2855,(R (R Z6196 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z3843,(R (R Z7738 u34 34) u98 98),(R u1 Z408 1)⟩,⟨(R u90 Z1323 90),(R Z4774 u84 84),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2331,Z5393,Z2331,Z2331⟩,⟨(R u127 Z3051 127),Z6760,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4144,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1509,(R Z5065 u84 84),Z1509,Z1509⟩,⟨(R u49 Z2522 49),(R Z5662 u96 96),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3224,(R (R (R Z7132 u34 34) u98 98) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4304,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1854,(R Z5172 u106 106),Z1854,Z1854⟩,⟨Z2687,Z5775,Z2687,Z2687⟩,⟨Z3375,(R (R Z7297 u34 34) u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R (R Z7348 u94 94) u108 108),(R u65 Z20 65)⟩,⟨Z926,(R Z4428 u96 96),Z926,Z926⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),(R Z5195 u84 84),(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨(R u113 Z2738 113),Z5826,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3708,(R Z7640 u94 94),(R u1 Z213 1)⟩,⟨(R u88 Z1115 88),(R Z4658 u106 106),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2191,(R Z5304 u84 84),Z2191,Z2191⟩,⟨(R u104 Z2902 104),Z6488,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3882,(R (R Z7765 u34 34) u98 98),(R (R Z480 u12 12) u26 26)⟩,⟨Z1369,Z4845,Z1369,Z1369⟩,⟨(R u38 Z2359 38),(R Z5454 u96 96),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3101,(R (R Z6819 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z719 u70 70),(R Z4190 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1627 u24 24),Z5090,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),(R Z5711 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R Z7191 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,Z7386,(R u1 Z37 1)⟩,⟨Z974,Z4498,Z974,Z974⟩,⟨(R u104 Z2064 104),(R (R Z5215 u84 84) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2781,(R Z5849 u106 106),Z2781,Z2781⟩⟩,⟨⟨(R u38 (R u6 Z265 6) 38),Z3749,(R Z7679 u108 108),(R u38 (R u6 Z265 6) 38)⟩,⟨(R u88 Z1211 88),Z4696,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2241,(R Z5345 u106 106),Z2241,Z2241⟩,⟨(R u113 Z2955 113),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4006 u96 96),(R Z7845 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,Z4864,Z1403,Z1403⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5493 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z6846 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4232 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,(R Z5131 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2610 49),(R Z5739 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z7238 u34 34) u94 94) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,(R (R Z7445 u34 34) u98 98),(R u1 Z104 1)⟩,⟨Z1044,(R Z4537 u96 96),Z1044,Z1044⟩,⟨Z2087,(R Z5255 u84 84),Z2087,Z2087⟩,⟨(R u63 Z2815 63),(R (R Z5915 u34 34) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3794,(R (R Z7700 u94 94) u108 108),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),Z4760,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2303,(R Z5370 u96 96),Z2303,Z2303⟩,⟨(R u90 Z3004 90),Z6712,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4042,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1490,Z4890,Z1490,Z1490⟩,⟨(R Z2476 u40 40),(R Z5636 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3197,(R (R Z7058 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z767 15),Z4274,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,Z5151,Z1814,Z1814⟩,⟨Z2662,Z5763,Z2662,Z2662⟩,⟨Z3321,(R Z7260 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3658,(R Z7585 u94 94),(R Z163 u12 12)⟩,⟨Z1074,Z4572,Z1074,Z1074⟩,⟨(R Z2134 u106 106),(R Z5274 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2880 u40 40),(R (R Z6255 u34 34) u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z421 1),Z3858,(R (R (R Z7743 u34 34) u98 98) u108 108),(R u1 Z421 1)⟩,⟨(R u90 Z1330 90),(R Z4781 u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2342,(R Z5400 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3062 127),Z6764,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4148 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5070 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z5670,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3228 u94 94),(R (R Z7136 u34 34) u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4318,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),(R Z5176 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2696 u84 84),Z5780,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3397,Z7304,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z7354 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z940,Z4450,Z940,Z940⟩,⟨(R Z1998 u40 40),(R Z5200 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2745 113),Z5836,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3719,(R (R Z7644 u34 34) u98 98),(R u65 Z238 65)⟩,⟨Z1142,(R Z4664 u106 106),Z1142,Z1142⟩,⟨Z2210,(R Z5310 u84 84),Z2210,Z2210⟩,⟨(R u49 Z2920 49),(R Z6528 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z486 76),(R Z3930 u96 96),Z7774,(R u76 Z486 76)⟩,⟨Z1381,(R Z4851 u96 96),Z1381,Z1381⟩,⟨(R u38 Z2363 38),(R Z5463 u96 96),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3115,Z6828,Z3115,Z3115⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4204 u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1631 u24 24),Z5100,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),(R Z5716 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3257 127),Z7198,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,(R (R Z7413 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z984,Z4512,Z984,Z984⟩,⟨(R u104 Z2074 104),(R Z5235 u84 84),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2794,Z5853,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z302 15),Z3760,Z7685,(R u15 Z302 15)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z4710,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2247,(R Z5352 u96 96),Z2247,Z2247⟩,⟨Z2965,(R (R Z6558 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),Z4012,Z7852,(R u79 Z551 79)⟩,⟨(R u90 Z1424 90),(R Z4876 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5597,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3154 127),Z6860,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4240 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5137,Z1789,Z1789⟩,⟨(R u113 Z2624 113),(R Z5743 u96 96),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3274 63),(R Z7244 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R (R Z7451 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1051,(R Z4542 u96 96),Z1051,Z1051⟩,⟨Z2099,(R (R Z5260 u84 84) u96 96),Z2099,Z2099⟩,⟨(R u127 Z2837 127),Z6024,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u6 Z364 6),Z3826,(R (R Z7725 u94 94) u108 108),(R u6 Z364 6)⟩,⟨(R u90 Z1267 90),Z4764,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2318,(R Z5375 u106 106),Z2318,Z2318⟩,⟨Z3018,(R Z6743 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4122 u84 84),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R Z1495 u94 94),Z4901,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u104 Z2494 104),Z5652,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3201,(R (R Z7097 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z788 79),(R Z4286 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1826,Z5155,Z1826,Z1826⟩,⟨Z2667,Z5767,Z2667,Z2667⟩,⟨Z3327,(R Z7284 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3672,(R (R Z7591 u34 34) u98 98),(R Z167 u12 12)⟩,⟨(R u6 Z1082 6),Z4584,(R u6 Z1082 6),(R u6 Z1082 6)⟩,⟨Z2140,(R Z5290 u84 84),Z2140,Z2140⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6311 u34 34) u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z429,Z3862,(R (R Z7747 u34 34) u98 98),Z429⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z4788 u96 96),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2347,Z5406,Z2347,Z2347⟩,⟨Z3079,(R Z6774 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z669,Z4160,Z669,Z669⟩,⟨(R Z1525 u26 26),Z5075,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2531 113),(R Z5690 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),Z7173,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z886 u26 26),(R Z4328 u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1912,Z5181,Z1912,Z1912⟩,⟨Z2700,Z5784,Z2700,Z2700⟩,⟨Z3413,Z7324,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R Z7338 u108 108),(R u1 Z6 1)⟩,⟨(R u90 Z908 90),Z4354,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1920 u102 102),Z5187,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2717 49),(R Z5818 u106 106),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3686,(R (R Z7596 u34 34) u98 98),(R u76 Z185 76)⟩,⟨(R u6 Z1093 6),Z4636,(R u6 Z1093 6),(R u6 Z1093 6)⟩,⟨Z2149,(R (R Z5296 u84 84) u106 106),Z2149,Z2149⟩,⟨(R u88 Z2892 88),(R (R Z6411 u34 34) u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R Z7758 u34 34) u98 98),(R u65 Z446 65)⟩,⟨Z1343,(R Z4802 u96 96),Z1343,Z1343⟩,⟨Z2352,Z5414,Z2352,Z2352⟩,⟨Z3092,(R (R Z6783 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u6 Z689 6),Z4174,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5081 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z5703,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),Z7180,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3510,(R (R Z7360 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z4466,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2007 104),(R Z5205 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2764,(R Z5842 u106 106),Z2764,Z2764⟩⟩,⟨⟨(R u38 (R u6 Z256 6) 38),Z3730,(R (R Z7650 u34 34) u98 98),(R u38 (R u6 Z256 6) 38)⟩,⟨(R u88 Z1158 88),Z4678,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2230,Z5317,Z2230,Z2230⟩,⟨(R u49 Z2932 49),(R (R Z6539 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3986,Z7804,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1389,(R Z4856 u96 96),Z1389,Z1389⟩,⟨(R u38 Z2368 38),Z5486,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3122 u108 108),(R Z6837 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4214 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5121,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),(R Z5731 u96 96),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3263 127),Z7219,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3560,Z7432,Z88⟩,⟨(R Z993 u24 24),(R (R Z4526 u96 96) u106 106),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5243 u84 84),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2803 u102 102),Z5860,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3765,(R (R (R Z7691 u34 34) u94 94) u98 98),(R u79 Z328 79)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z4732,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2256,Z5361,Z2256,Z2256⟩,⟨(R Z2987 u26 26),(R (R Z6564 u34 34) u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u76 Z594 76),Z4028,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1454,(R Z4883 u106 106),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5606 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6877 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4250 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1800,(R Z5143 u96 96),Z1800,Z1800⟩,⟨(R u113 Z2636 113),(R Z5748 u96 96),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3296 127),(R (R Z7249 u34 34) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R Z7479 u108 108),(R u65 Z130 65)⟩,⟨Z1059,(R Z4548 u96 96),Z1059,Z1059⟩,⟨Z2108,(R (R Z5266 u84 84) u96 96),Z2108,Z2108⟩,⟨(R u127 Z2849 127),(R Z6192 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3831,(R (R Z7733 u34 34) u98 98),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1317 90),(R Z4771 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2328,Z5381,Z2328,Z2328⟩,⟨(R u127 Z3045 127),(R Z6753 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4138,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1503,(R Z5061 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2511 49),(R Z5659 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3215,(R (R Z7128 u34 34) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4298,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1844 u34 34) u40 40),Z5168,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨Z2678,(R Z5772 u106 106),Z2678,Z2678⟩,⟨Z3357,Z7291,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R (R (R Z7343 u34 34) u94 94) u98 98),(R u1 Z15 1)⟩,⟨Z922,Z4366,Z922,Z922⟩,⟨(R u38 (R u6 Z1933 6) 38),Z5191,(R u38 (R u6 Z1933 6) 38),(R u38 (R u6 Z1933 6) 38)⟩,⟨(R u113 Z2731 113),(R Z5822 u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u6 (R u1 Z200 1) 6),Z3703,(R (R (R Z7633 u34 34) u94 94) u98 98),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u88 Z1103 88),(R Z4652 u106 106),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2159,(R Z5300 u84 84),Z2159,Z2159⟩,⟨(R u104 Z2899 104),(R (R Z6455 u34 34) u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R (R (R Z7762 u34 34) u98 98) u108 108),(R u65 Z452 65)⟩,⟨Z1363,Z4836,Z1363,Z1363⟩,⟨(R u38 Z2356 38),(R Z5436 u106 106),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3096,(R (R Z6808 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z704,Z4182,Z704,Z704⟩,⟨Z1618,Z5085,Z1618,Z1618⟩,⟨(R u113 Z2540 113),Z5707,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3250 127),Z7186,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R Z7372 u108 108),(R u65 Z34 65)⟩,⟨Z969,(R Z4488 u106 106),Z969,Z969⟩,⟨(R u104 Z2061 104),(R Z5210 u84 84),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u38 Z2769 38),(R Z5846 u106 106),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u6 Z261 6),Z3738,Z7674,(R u6 Z261 6)⟩,⟨(R u88 Z1165 88),Z4692,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2237 u108 108),Z5340,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z6548 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4002,Z7839,(R u15 Z525 15)⟩,⟨Z1394,(R Z4861 u106 106),Z1394,Z1394⟩,⟨Z2384,(R Z5490 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3128 63),(R (R (R Z6843 u34 34) u98 98) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4226 u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1770,Z5126,Z1770,Z1770⟩,⟨(R u49 Z2597 49),(R (R Z5735 u96 96) u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),Z7235,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R Z7441 u94 94),(R u1 Z92 1)⟩,⟨Z1025,(R Z4532 u96 96),Z1025,Z1025⟩,⟨Z2083,(R (R Z5251 u84 84) u106 106),Z2083,Z2083⟩,⟨(R u63 Z2808 63),Z5869,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3773,(R (R (R Z7695 u34 34) u94 94) u98 98),(R u79 Z340 79)⟩,⟨(R Z1256 u26 26),Z4756,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2267 u12 12),(R (R Z5366 u96 96) u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u90 Z2995 90),Z6596,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u76 Z605 76),Z4036,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1470,(R Z4887 u106 106),Z1470,Z1470⟩,⟨Z2454,Z5615,Z2454,Z2454⟩,⟨Z3194,(R Z7042 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z761 15),Z4266,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1811,(R Z5147 u96 96),Z1811,Z1811⟩,⟨Z2654,(R Z5752 u96 96),Z2654,Z2654⟩,⟨Z3318,(R (R Z7254 u34 34) u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z148,Z3649,Z7488,Z148⟩,⟨Z1070,Z4560,Z1070,Z1070⟩,⟨(R Z2130 u106 106),(R Z5271 u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2859,Z6222,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R (R Z7739 u34 34) u98 98),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),(R Z4776 u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2339,Z5395,Z2339,Z2339⟩,⟨(R u127 Z3056 127),Z6761,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4145 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R (R Z5066 u84 84) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z5666,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3225 u94 94),(R (R Z7133 u34 34) u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4306,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1863 104),(R Z5173 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2690,Z5776,Z2690,Z2690⟩,⟨Z3378,Z7298,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z7350 u94 94),(R u65 Z21 65)⟩,⟨Z934,Z4440,Z934,Z934⟩,⟨Z1977,(R Z5196 u84 84),Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z5828,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R Z7641 u94 94),(R u65 Z232 65)⟩,⟨(R (R Z1127 u70 70) u94 94),(R Z4659 u106 106),(R (R Z1127 u70 70) u94 94),(R (R Z1127 u70 70) u94 94)⟩,⟨Z2198,(R Z5307 u84 84),Z2198,Z2198⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z481 u12 12),Z3883,(R (R Z7766 u34 34) u98 98),(R Z481 u12 12)⟩,⟨Z1375,Z4847,Z1375,Z1375⟩,⟨Z2360,(R (R Z5457 u96 96) u106 106),Z2360,Z2360⟩,⟨Z3106,(R Z6824 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z720 u94 94),(R Z4192 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1628 u24 24),(R Z5091 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2545 49),(R Z5713 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),(R (R Z7192 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R Z7389 u108 108),(R u1 Z38 1)⟩,⟨Z978,Z4500,Z978,Z978⟩,⟨(R u104 Z2065 104),(R Z5216 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2783,(R Z5850 u106 106),Z2783,Z2783⟩⟩,⟨⟨(R u38 (R u6 Z267 6) 38),Z3756,(R Z7680 u108 108),(R u38 (R u6 Z267 6) 38)⟩,⟨(R u88 Z1212 88),Z4698,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2243,Z5348,Z2243,Z2243⟩,⟨(R u113 Z2956 113),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4007 u96 96),(R Z7846 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1412,Z4865,Z1412,Z1412⟩,⟨(R Z2397 u106 106),Z5497,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z6847 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4234 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,Z5134,Z1786,Z1786⟩,⟨(R u113 Z2621 113),(R Z5740 u96 96),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),(R Z7239 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R (R Z7447 u34 34) u98 98),(R u65 Z115 65)⟩,⟨Z1045,(R Z4538 u96 96),Z1045,Z1045⟩,⟨Z2089,(R Z5256 u84 84),Z2089,Z2089⟩,⟨(R u63 Z2821 63),(R (R Z5990 u34 34) u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3799,(R Z7720 u94 94),(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),(R Z4761 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2304,(R Z5371 u96 96),Z2304,Z2304⟩,⟨(R u90 Z3006 90),Z6731,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4044,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1491,Z4892,Z1491,Z1491⟩,⟨Z2477,Z5639,Z2477,Z2477⟩,⟨Z3198,(R Z7063 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z768 15),Z4276,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1815,Z5152,Z1815,Z1815⟩,⟨Z2664,Z5764,Z2664,Z2664⟩,⟨Z3323,Z7263,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z164,Z3660,(R Z7586 u94 94),Z164⟩,⟨Z1075,Z4574,Z1075,Z1075⟩,⟨Z2135,(R Z5275 u84 84),Z2135,Z2135⟩,⟨(R Z2881 u24 24),(R (R Z6256 u34 34) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z423 1),Z3859,(R (R Z7744 u34 34) u98 98),(R u1 Z423 1)⟩,⟨(R u90 Z1334 90),(R Z4782 u84 84),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2343,(R Z5401 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3063 127),Z6767,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4150,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R Z5071 u84 84),Z1520,Z1520⟩,⟨(R u113 Z2528 113),Z5671,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3229 u94 94),(R Z7163 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z864,Z4322,Z864,Z864⟩,⟨Z1886,(R Z5177 u106 106),Z1886,Z1886⟩,⟨(R Z2697 u84 84),Z5781,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3399,Z7305,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R (R Z7356 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z941,Z4454,Z941,Z941⟩,⟨(R Z2001 u40 40),(R (R Z5201 u84 84) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2750,(R Z5838 u106 106),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3721,(R (R Z7646 u34 34) u98 98),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R Z4666 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2211,(R Z5311 u84 84),Z2211,Z2211⟩,⟨(R u49 Z2921 49),(R (R Z6534 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3942,(R Z7787 u108 108),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1382,(R (R Z4852 u96 96) u106 106),Z1382,Z1382⟩,⟨Z2364,(R Z5466 u106 106),Z2364,Z2364⟩,⟨(R Z3118 u108 108),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4206 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,Z5115,Z1659,Z1659⟩,⟨(R u113 Z2568 113),(R (R Z5725 u96 96) u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3258 127),Z7199,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R Z7423 u94 94),(R u65 Z63 65)⟩,⟨Z985,(R Z4514 u96 96),Z985,Z985⟩,⟨(R u104 Z2075 104),(R (R Z5236 u84 84) u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2797,Z5855,Z2797,Z2797⟩⟩,⟨⟨(R u15 Z305 15),Z3761,Z7686,(R u15 Z305 15)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z4712,(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2248,Z5353,Z2248,Z2248⟩,⟨Z2966,(R (R Z6559 u34 34) u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z555 79),Z4018,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),Z4877,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5598 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),Z6861,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4242 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z5138 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R Z5744 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),(R Z7245 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R (R Z7452 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1052,(R Z4544 u96 96),Z1052,Z1052⟩,⟨Z2102,(R (R (R Z5261 u84 84) u96 96) u106 106),Z2102,Z2102⟩,⟨(R u127 Z2840 127),(R (R Z6130 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3827,(R (R Z7726 u94 94) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1268 90),Z4765,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2319,Z5376,Z2319,Z2319⟩,⟨(R u63 Z3024 63),Z6745,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R Z4124 u84 84),Z618,Z618⟩,⟨(R Z1496 u94 94),Z4902,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u104 Z2495 104),(R Z5653 u96 96),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3208,(R (R Z7108 u34 34) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4288 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1827,Z5156,Z1827,Z1827⟩,⟨Z2668,(R Z5768 u106 106),Z2668,Z2668⟩,⟨Z3328,(R Z7285 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3680,(R (R (R Z7592 u34 34) u98 98) u108 108),(R u76 Z172 76)⟩,⟨Z1083,Z4588,Z1083,Z1083⟩,⟨Z2142,(R (R Z5292 u84 84) u106 106),Z2142,Z2142⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6312 u34 34) u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R (R (R Z7754 u34 34) u98 98) u108 108),(R u65 Z434 65)⟩,⟨(R u90 Z1338 90),Z4789,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2348,Z5407,Z2348,Z2348⟩,⟨Z3085,Z6775,Z3085,Z3085⟩⟩,⟨⟨Z671,(R Z4164 u106 106),Z671,Z671⟩,⟨Z1553,Z5076,Z1553,Z1553⟩,⟨(R u113 Z2532 113),(R Z5691 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),Z7175,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z887,Z4330,Z887,Z887⟩,⟨Z1913,Z5183,Z1913,Z1913⟩,⟨(R u49 Z2701 49),Z5785,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3417,Z7329,Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38280 ok38280)
