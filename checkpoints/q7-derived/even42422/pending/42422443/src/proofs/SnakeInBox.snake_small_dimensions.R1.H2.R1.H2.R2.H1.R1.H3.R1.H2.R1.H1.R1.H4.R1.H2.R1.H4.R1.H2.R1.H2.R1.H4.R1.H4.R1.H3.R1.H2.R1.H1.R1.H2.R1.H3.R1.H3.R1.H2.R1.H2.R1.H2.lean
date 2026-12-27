import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s28212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734172510832263184) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 117653516156952) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297806) (lf 990873288258060308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880275) (lf 15570141220) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797112474035109892) (lf 95668450983982) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416572945) (lf 9298140883638609985564) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798001593970114710) (lf 15570878559) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 1098989367538040880) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 1135030264486920288) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 8264979110216524578862) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520916) (lf 1098986070614114316) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178765) (lf 108864806027324) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 963849490866470928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 70922862534705) (lf 8855392024062220468288) (lf 70922862534705) (lf 70922862534705)) (node (lf 16175145191) (lf 1044946174157078548) (lf 16175145191) (lf 16175145191)) (node (lf 3342667) (lf 134155988795500) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 1008913528579162128) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 1135030259721961496) (lf 128105521160359) (lf 128105521160359)) (node (lf 102157552558725185994768402) (lf 134148203995172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549845) (lf 1044950573411614758) (lf 16980549845) (lf 16980549845))) (node (node (lf 11745239183) (lf 1008906383028650038) (lf 11745239183) (lf 11745239183)) (node (lf 12550824083) (lf 8855256902879259574312) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 127557443248210) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 909834888814346290) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1677910037) (lf 6198808649475800924176) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 1135002771931103278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345474257) (lf 81367081975828) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522845) (lf 114362766884938) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 864776894657298456) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 1080983764853276748) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 114360349671460) (lf 68727060930661) (lf 68727060930661)) (lf 3391835))) (node (node (node (lf 188423) (lf 113262784528408) (lf 188423) (lf 188423)) (node (lf 129204361715851) (lf 783712102170083356) (lf 129204361715851) (lf 129204361715851)) (node (lf 1744981) (lf 115461539381296) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 1044956071238271018) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170764) (lf 954868685058244672) (lf 87970662170764) (lf 87970662170764)) (node (lf 134153036562610) (lf 9298023796645367906344) (lf 134153036562610) (lf 134153036562610)) (node (lf 53332555817045) (lf 1044916486805815308) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 1098992670234017842) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 8043537100045640073232) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 9298023804341949300790) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 108861583654932) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 120959433277532) (lf 3260715) (lf 3260715))) (node (node (lf 10805813393) (lf 1080956277062172696) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385855918146) (lf 8855419057754612645974) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 909824986230177828) (lf 16175194287) (lf 16175194287)) (lf 3162467))) (node (node (node (lf 5033517067) (lf 963877533110681628) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 927827290380402716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 111063828521034) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999036600) (lf 990895278289027120) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14161207443) (lf 954876383787122766) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9298122875837170237480) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556749) (lf 1044932979480477708) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050817) (lf 107764488437816) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 7822239221555506102288) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 1080966172667117626) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564517) (lf 1044936278552281108) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 1098992671844630602) (lf 3391803) (lf 3391803))) (node (node (lf 1315106069458231330) (lf 1135007169977434136) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59929625468941) (lf 909804096918732812) (lf 59929625468941) (lf 59929625468941)) (node (lf 1153054011731804368) (lf 13154222116) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 878297594512916496) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 138546787221528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123709085573265) (lf 81371108990996) (lf 123709085573265) (lf 123709085573265)) (node (lf 16309182643) (lf 114360349753382) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940485) (lf 981880387217866798) (lf 9731940485) (lf 9731940485)) (node (lf 11215908654132681310224) (lf 6862972514117985091624) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 794711) (lf 945866978798223434) (lf 794711) (lf 794711)) (node (lf 68727329366109) (lf 13959528496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 783705503086870544) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 7822284274044454305838) (lf 12953526455) (lf 12953526455)) (node (lf 1135028616763703452) (lf 1044946173620207628) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375377) (lf 107764756873276) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 1134986279256686608) (lf 270351) (lf 270351)) (node (lf 96718788228421268288176160) (lf 8855446067257749012544) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16175145129) (lf 127557308678164) (lf 16175145129) (lf 16175145129)) (lf 3359055))) (node (node (node (lf 1089541) (lf 1135014318145765392) (lf 1089541) (lf 1089541)) (node (lf 15570763945) (lf 7084306414808068325404) (lf 15570763945) (lf 15570763945)) (node (lf 120410953392339) (lf 107763280371750) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007253) (lf 114360618188842) (lf 2007253) (lf 2007253))) (node (node (lf 11745222791) (lf 107214866579514) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 7822257249148155150376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 127558113525823) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054572732) (lf 107764085784626) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 466969) (lf 7084252365015470014480) (lf 466969) (lf 466969)) (node (lf 102816351084699) (lf 9298113871936450363438) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564941984) (lf 114359141695508) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 111063828627530) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627507527822) (lf 1008892084880637976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026937276495052932) (lf 1135039055815114828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314408012) (lf 909820588183601188) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178845))) (node (node (node (lf 11208417415) (lf 117660831105048) (lf 11208417415) (lf 11208417415)) (node (lf 1540266) (lf 7084369465202851627036) (lf 1540266) (lf 1540266)) (node (lf 64327672045651) (lf 134148203995184) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 990889780730806320) (lf 16577650871) (lf 16577650871))) (node (node (lf 114359947894924) (lf 1008911880586788928) (lf 114359947894924) (lf 114359947894924)) (node (lf 134153036562580) (lf 1008898681950797864) (lf 134153036562580) (lf 134153036562580)) (node (lf 51133398294605) (lf 114358604824588) (lf 51133398294605) (lf 51133398294605)) (node (lf 1958111) (lf 9003001997752602951730) (lf 1958111) (lf 1958111))) (node (node (lf 51129237069845) (lf 6715398548333900709904) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559227) (lf 1135007169977614390) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 81371108605972) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 134153572876396) (lf 3506479) (lf 3506479))) (node (node (lf 15100813457) (lf 864786790262095896) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 9298239994716249522262) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 107764488011812) (lf 16040911023) (lf 16040911023)) (lf 3260781))) (node (node (node (lf 13624254603) (lf 878304193193394216) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 1008892084881031196) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 120959433957468) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615675) (lf 115461874925616) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 1008919579315667022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 8855446054063609479208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105181121531399715726983244) (lf 936849886958518284) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17248952545) (lf 8117477220718175928376) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223348365) (lf 7896044212248988041232) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980091037) (lf 9298113878533520130106) (lf 16980091037) (lf 16980091037)) (node (lf 134155989721284) (lf 108864805699604) (lf 134155989721284) (lf 134155989721284)) (node (lf 3277117) (lf 127557443387474) (lf 3277117) (lf 3277117))) (node (node (lf 30239724216359) (lf 1080966172666970136) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 127552744841228) (lf 1695823) (lf 1695823)) (node (lf 1153054011731804368) (lf 13288439844) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 878304191582781456) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 1080980466318344216) (lf 31338833174565) (lf 31338833174565)) (node (lf 123159329751184) (lf 105015708942372) (lf 123159329751184) (lf 123159329751184)) (node (lf 1675407238955417684) (lf 91266713255974) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 1171471) (lf 1080959575597277230) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8264925063722461151272) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 1098989367538212938) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658419772) (lf 120953527566384) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838675991) (lf 79169937670160) (lf 5838675991) (lf 5838675991)) (node (lf 1515689) (lf 8855301942174068244526) (lf 1515689) (lf 1515689)) (node (lf 778327) (lf 114358605414412) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 1044946176841433148) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 8265105194513416765456) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151776) (lf 1008922871206674508) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742763) (lf 1044956069761875988) (lf 7315742763) (lf 7315742763)) (lf 3539279))) (node (node (node (lf 1409392645) (lf 107214061027352) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 7895963154052764991516) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410819158163) (lf 107764958707754) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 6936804527508742930474) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 981891933633462330) (lf 1187857) (lf 1187857)) (node (lf 12685041813) (lf 9297996775047603634216) (lf 12685041813) (lf 12685041813)) (node (lf 120410684874907) (lf 15570141279) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 1098987172675878962) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 9297861653864642740240) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 9298239972726016966702) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 1098959680723779604) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 15570960580) (lf 3227941) (lf 3227941))) (node (node (lf 4362346525) (lf 819747494782369816) (lf 4362346525) (lf 4362346525)) (node (lf 127008023044231) (lf 8855401042256591503444) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211047) (lf 111055640854564) (lf 7584211047) (lf 7584211047)) (lf 3318163))) (node (node (node (lf 2751668241) (lf 131954482479128) (lf 2751668241) (lf 2751668241)) (node (lf 1540236) (lf 7822257242551085383708) (lf 1540236) (lf 1540236)) (node (lf 7852433429) (lf 107764958822456) (lf 7852433429) (lf 7852433429)) (node (lf 17248985321) (lf 107764488011824) (lf 17248985321) (lf 17248985321))) (node (node (lf 3422724115) (lf 1135014321366990912) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508531) (lf 8265069178910537269288) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398229021) (lf 108861046784012) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067553) (lf 1044938479991488568) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569877) (lf 7822203192758487072784) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107357) (lf 8855446061760190873654) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 7453286327881157722132) (lf 1925283) (lf 1925283)) (node (lf 3227955) (lf 127557443305554) (lf 3227955) (lf 3227955))) (node (node (lf 303139) (lf 1008901980485435416) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 13154902111) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946225) (lf 990893079265738788) (lf 62129856946225) (lf 62129856946225)) (lf 3457393))) (node (node (node (lf 13624500363) (lf 1008913530189774888) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 8265096193911231774748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 15570862175) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 134153572876336) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190542357) (lf 963886881576763476) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 7084369475098456277038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 936852085981806604) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260675) (lf 114361558204472) (lf 3260675) (lf 3260675))) (node (node (lf 121508719763613) (lf 864770298393133072) (lf 121508719763613) (lf 121508719763613)) (node (lf 516151) (lf 954868679756578880) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 990899680093896724) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 134155989549172) (lf 3440961) (lf 3440961))) (node (node (lf 88858040197222780681601030) (lf 954868679756480536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1504262754990153742) (lf 81370236092436) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 7852679219) (lf 120960238452772) (lf 7852679219) (lf 7852679219)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 954870333050617872) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 1135024762163740696) (lf 31339370061861) (lf 31339370061861)) (node (lf 131956429430928) (lf 13959421988) (lf 131956429430928) (lf 131956429430928)) (node (lf 16443662549) (lf 114362363985958) (lf 16443662549) (lf 16443662549))) (node (node (lf 3154239499) (lf 878307492667850806) (lf 3154239499) (lf 3154239499)) (node (lf 11289920815357025861650) (lf 819747496258879528) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 15571083472) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 134148204101680) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159239) (lf 981863889643962384) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 963865983540887598) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 990868891083964428) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 111063963566154) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 9298239956233342550032) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 1008923970718318668) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 1098959680724369428) (lf 16846250187) (lf 16846250187)) (lf 3293523))) (node (node (node (lf 13221601413) (lf 107215269134360) (lf 13221601413) (lf 13221601413)) (node (lf 12550758539) (lf 9297915703657241051164) (lf 12550758539) (lf 12550758539)) (node (lf 8043744303020015894674) (lf 105015977410608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023667) (lf 1098986072627380266) (lf 2023667) (lf 2023667))) (node (node (lf 3288604689) (lf 1135014320964337722) (lf 3288604689) (lf 3288604689)) (node (lf 16443220153) (lf 7896071247040891846696) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956933029675162) (lf 6789068428839538032652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 1044946176170344498) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 7084306408210998558736) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 864791189114060854) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 765693303735009300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 127557443289170) (lf 3162407) (lf 3162407))) (node (node (lf 6509830169) (lf 954855485616750616) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575395639430) (lf 8855446078252865290324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 7248150564) (lf 7449731119) (lf 7449731119)) (lf 3473761))) (node (node (node (lf 9740061028098951397380) (lf 878307490923020316) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 26941189316623) (lf 7896071240443822080028) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785941) (lf 13289160895) (lf 121510330785941) (lf 121510330785941)) (node (lf 140753999134952) (lf 127555697311792) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10403094675) (lf 123158389325900) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 8265096200508301541416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 990868890009862156) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657838145) (lf 114362364133432) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 8855220860888101011472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 7896071256936496496698) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 891813891221684244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211577) (lf 15570878572) (lf 3211577) (lf 3211577))) (node (node (lf 1368227) (lf 100060658843672) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 105012756086796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200722992) (lf 13289160740) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3178869))) (node (node (node (lf 42333143965709) (lf 864786790262095907) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695688745) (lf 8265105201110486532124) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 134153572876383) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 134153707094064) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 1008923977362178134) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772715033) (lf 9297978763947629002798) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218709) (lf 945863683283238924) (lf 139103322218709) (lf 139103322218709)) (node (lf 3482023) (lf 9003002001051137835064) (lf 3482023) (lf 3482023))) (node (node (lf 121508719730829) (lf 8855301925681393827856) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564855) (lf 1080969471202000960) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 127556637589524) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 1099005866521034834) (lf 3547567) (lf 3547567))) (node (node (lf 127005338443943) (lf 1080969471201902616) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967751) (lf 107762072412180) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 127557442355236) (lf 16577896691) (lf 16577896691)) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 878287698908119056) (lf 90117) (lf 90117)) (node (lf 6715398561535624495238) (lf 119852807847960) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125265038) (lf 127556167827476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 134155988795428) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797112474236461060) (lf 927837191689322542) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 62126769446953) (lf 8855446047466539712540) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510272597) (lf 13288439903) (lf 6510272597) (lf 6510272597)) (node (lf 68727732084845) (lf 115462680231984) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14295474325) (lf 1135039060579942512) (lf 14295474325) (lf 14295474325)) (node (lf 12416639145) (lf 8855274920576303972398) (lf 12416639145) (lf 12416639145)) (node (lf 1008927827197329564) (lf 909835985775837196) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244301) (lf 909834889485434940) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 981863889644388368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96716463925156082222497824) (lf 9298113881832055013440) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257833) (lf 9002920916466635718676) (lf 15638257833) (lf 15638257833)) (lf 3391821))) (node (node (node (lf 1597579) (lf 1080953530431176720) (lf 1597579) (lf 1597579)) (node (lf 12349415590) (lf 1135039055815114776) (lf 12349415590) (lf 12349415590)) (node (lf 102158438002440724053245970) (lf 105014500917286) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2072821) (lf 1044956070969835558) (lf 2072821) (lf 2072821))) (node (node (lf 13892722831) (lf 1008913531129298998) (lf 13892722831) (lf 13892722831)) (node (lf 16308986035) (lf 9297978760649094119464) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357895706) (lf 127557442461778) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975676) (lf 114362364084274) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3825410069) (lf 6420169578360718196752) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648939) (lf 7822347324439237607470) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890896033) (lf 828743699055018004) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359007) (lf 945866985576218698) (lf 3359007) (lf 3359007))) (node (node (lf 1564823) (lf 85767007469592) (lf 1564823) (lf 1564823)) (node (lf 125358554259650) (lf 1135026961187029068) (lf 125358554259650) (lf 125358554259650)) (node (lf 68727060930637) (lf 990883183660941348) (lf 68727060930637) (lf 68727060930637)) (lf 3473755))) (node (node (node (lf 319495) (lf 116553870237720) (lf 319495) (lf 319495)) (node (lf 8633913991695749628042) (lf 7822203199355556839452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820755) (lf 120959097602096) (lf 6241820755) (lf 6241820755)) (node (lf 16577880247) (lf 828760191729549360) (lf 16577880247) (lf 16577880247))) (node (node (lf 114358941237388) (lf 954870336271843392) (lf 114358941237388) (lf 114358941237388)) (node (lf 1098981675520901268) (lf 954855485617045544) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 53332555817037) (lf 9002677717688710758412) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056431) (lf 1044950574216921138) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 8264898028930557345808) (lf 14698373275) (lf 14698373275)) (node (lf 1423205656265465914) (lf 954863182198439990) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876131) (lf 114359141793812) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 1098999268511744092) (lf 3309867) (lf 3309867))) (node (node (lf 12953329821) (lf 1134999473395925016) (lf 12953329821) (lf 12953329821)) (node (lf 99739700883462732043010058) (lf 9298140915524447191126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 114361155076132) (lf 16040943823) (lf 16040943823)) (lf 3342691))) (node (node (node (lf 9597722763) (lf 981891931620196380) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 954848888547278876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330671253) (lf 13960249439) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753864818872) (lf 13289160752) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 12013756563) (lf 963883583041880142) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8265123222106065813544) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995575837) (lf 9002812825677532119052) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105585) (lf 1098986073566904376) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186381) (lf 9297978747454954586128) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548445) (lf 1135009369000869946) (lf 1548445) (lf 1548445)) (node (lf 16443580645) (lf 828743702544842772) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 1044950575827533898) (lf 3506491) (lf 3506491))) (node (node (lf 10773348921001831055364) (lf 864793387331960856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1495245658989871116) (lf 114358605307916) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 140753663541480) (lf 134153572876324) (lf 140753663541480) (lf 140753663541480)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752043212816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 954876376337989656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132505178595473) (lf 105014500835364) (lf 132505178595473) (lf 132505178595473)) (node (lf 9224480056519836713138) (lf 945847186716229670) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537279629) (lf 1008901984982138926) (lf 10537279629) (lf 10537279629)) (node (lf 11216124835161333678120) (lf 7084333443002902364200) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6510272537) (lf 990902975072010314) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366077) (lf 134154378182704) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910035) (lf 819734300642705424) (lf 1677910035) (lf 1677910035)) (node (lf 12416639145) (lf 7896071250339426730030) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232471708) (lf 945870280353005580) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3408145) (lf 1098986073835339836) (lf 3408145) (lf 3408145))) (node (node (lf 221199) (lf 8265096187314162008080) (lf 221199) (lf 221199)) (node (lf 96718788228421268019740704) (lf 9298239982621621616704) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1080992019110461608) (lf 114359142285332) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408207))) (node (node (node (lf 106501) (lf 107212852920344) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 756690504405811228) (lf 1400875) (lf 1400875)) (node (lf 133605092925651) (lf 945860936248999974) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549861) (lf 990885382684278826) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706439) (lf 927843788759089210) (lf 13892706439) (lf 13892706439)) (node (lf 12685090995) (lf 8043618178033072422952) (lf 12685090995) (lf 12685090995)) (node (lf 138003542139083) (lf 127558114336860) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609204125884) (lf 1098986073164251186) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269787) (lf 702640711807500304) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 8265105211006091182126) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397716005126304) (lf 945837291111481364) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522847) (lf 1098989372907094090) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 1080949679992307736) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 8855392031758801862734) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590604) (lf 101158828245028) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3244381))) (node (node (node (lf 13355901063) (lf 119859854393368) (lf 13355901063) (lf 13355901063)) (node (lf 1392780) (lf 819740899189112860) (lf 1392780) (lf 1392780)) (node (lf 64327135158293) (lf 107764958773298) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896681) (lf 127555294609456) (lf 16577896681) (lf 16577896681))) (node (node (lf 1204243) (lf 1008913531800387648) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1080956277062467624) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 127552744357900) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 1099005864373551154) (lf 1958079) (lf 1958079))) (node (node (lf 51129505521685) (lf 6862972500923845558288) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548475) (lf 8265096208204882935862) (lf 1548475) (lf 1548475)) (node (lf 1892515) (lf 1098959680723877908) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 111063962845258) (lf 3244337) (lf 3244337))) (node (node (lf 15101075617) (lf 95662612267032) (lf 15101075617) (lf 15101075617)) (node (lf 129207314800843) (lf 8855446081551400173658) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 108863999639588) (lf 16040714415) (lf 16040714415)) (lf 3309933))) (node (node (node (lf 13624270987) (lf 864783498371137576) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 1080949679992700956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653364884) (lf 120959433171036) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8255135803) (lf 120959433146416) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 1080977171206242382) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 9298167911833444024360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105180088500219139439820828) (lf 8117396131735627300876) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17248952513) (lf 1044946176572997688) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 8264979093723850162192) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 8855446063959214129210) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 909834886801080340) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 127558114476124) (lf 3350935) (lf 3350935))) (node (node (lf 30239724199943) (lf 1135009369000722456) (lf 30239724199943) (lf 30239724199943)) (node (lf 1504262754990153802) (lf 76973062479884) (lf 1504262754990153802) (lf 1504262754990153802)) (node (lf 140753663492304) (lf 114362765885476) (lf 140753663492304) (lf 140753663492304)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 864780748316999696) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 1135023662652096536) (lf 2751782949) (lf 2751782949)) (node (lf 131955422773392) (lf 13154902052) (lf 131955422773392) (lf 131955422773392)) (node (lf 1675403390463279188) (lf 1098969576328527910) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1140973575) (lf 1080971124630487086) (lf 1140973575) (lf 1140973575)) (node (lf 32439284424723) (lf 8855220874082240544808) (lf 32439284424723) (lf 32439284424723)) (node (lf 696345) (lf 115462680338514) (lf 696345) (lf 696345)) (node (lf 114852675792889672658288700) (lf 1098999263142838320) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 927820693310210064) (lf 5838921751) (lf 5838921751)) (node (lf 12953526441) (lf 9298023799943902789678) (lf 12953526441) (lf 12953526441)) (node (lf 778319) (lf 1098992667683880972) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 990906279848017980) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 8855401004873196158992) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 1080980466318344268) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 990873289130475540) (lf 7181262891) (lf 7181262891)) (lf 3162451))) (node (node (node (lf 2483134469) (lf 107214597963800) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 8043537106642709839900) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 107763548807210) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896951) (lf 936852087995072554) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973581) (lf 1008908582051905594) (lf 1140973581) (lf 1140973581)) (node (lf 16443220147) (lf 864783492532666408) (lf 16443220147) (lf 16443220147)) (node (lf 138003407855771) (lf 134155988795487) (lf 138003407855771) (lf 138003407855771)) (node (lf 974943) (lf 936859785113452594) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 6420223621556246741008) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 7084387493895012302902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 747678905225494548) (lf 942181) (lf 942181)) (node (lf 3260709) (lf 13960249452) (lf 3260709) (lf 3260709))) (node (node (lf 6509830173) (lf 837761893560287256) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442498) (lf 8265123246295321624660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 13959036964) (lf 7584211023) (lf 7584211023)) (lf 3375457))) (node (node (node (lf 204817) (lf 138551552344088) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 8855274910680699322396) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 107764488331320) (lf 64327672045589) (lf 64327672045589)) (node (lf 17248985273) (lf 114361557778480) (lf 17248985273) (lf 17248985273))) (node (node (lf 5570207763) (lf 113262784528460) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 8855364989270316662824) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 909804095509233676) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 846777892263657528) (lf 8658067521) (lf 8658067521))) (node (node (lf 85835946946058649289785356) (lf 7895990169053459496976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091067) (lf 9298239977124063477814) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 936846588960456724) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 115462009356370) (lf 3277107) (lf 3277107))) (node (node (lf 319523) (lf 1080959575597105176) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 860268902083624972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723052) (lf 127555697311780) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3482023))) (node (node (node (lf 7453250302387237781643) (lf 1080956280485314600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 8855392004271011168284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151127) (lf 13154902124) (lf 5839151127) (lf 5839151127)) (node (lf 16980598971) (lf 115462009143344) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182728842672787832836) (lf 981901280086278228) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515577) (lf 819750794793762862) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 108864805634060) (lf 139103053766869) (lf 139103053766869)) (node (lf 3285391) (lf 1098992670636671032) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 7822284257551779889168) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 963875879145537600) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 127556503371796) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 134154378182764) (lf 3473729) (lf 3473729))) (node (node (lf 88859811120685952419553314) (lf 963875879145439256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912858300615) (lf 860278798225293332) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896947) (lf 15570960420) (lf 7986896947) (lf 7986896947)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 963877532305375248) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 1008926169741606936) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 115455096930340) (lf 1728595) (lf 1728595)) (node (lf 2007283) (lf 127556503519270) (lf 2007283) (lf 2007283))) (node (node (lf 5301985295) (lf 107214598144054) (lf 5301985295) (lf 5301985295)) (node (lf 12550856883) (lf 7822239234749645635624) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 13959528543) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 7748461271151486107698) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 1008885487810838544) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 981880382318805038) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 127552744947724) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 13960265924) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 756690501989793816) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 1080981565829988428) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 91262686642212) (lf 16846250155) (lf 16846250155)) (lf 3342675))) (node (node (node (lf 13221666949) (lf 10939367448) (lf 13221666949) (lf 13221666949)) (node (lf 15772115115) (lf 6715398554930970476572) (lf 15772115115) (lf 15772115115)) (node (lf 8929188018558074372242) (lf 13154902064) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023655) (lf 990906278640058410) (lf 2023655) (lf 2023655))) (node (node (lf 10035244966473436872716) (lf 105564055633984) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16443187349) (lf 8043645199630836695080) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956933029609626) (lf 882786900220477452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 9002920932959310135346) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 756683907336044560) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 7822284278442500816950) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 882798995385434132) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 115461875138642) (lf 3211559) (lf 3211559))) (node (node (lf 4362346513) (lf 963862685005709336) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 9298167936022699835476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 134148203610148) (lf 16175194347) (lf 16175194347)) (lf 3490145))) (node (node (node (lf 1138699) (lf 107212853313564) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 8265006121918684200988) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704470319301) (lf 13289160799) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153056760913526968) (lf 1098979471933243440) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12013707411) (lf 131952334995532) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 8855392010868080934952) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057741) (lf 882803392895139852) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105597) (lf 945863686236028984) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663780156267462668) (lf 9297942718657935556624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 8855301948771138011194) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 7453313349478921994260) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 134155989467252) (lf 3277113) (lf 3277113))) (node (node (lf 1400995) (lf 954863182198259736) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 107764958461964) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200706608) (lf 111063828348964) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3277173))) (node (node (node (lf 9887580933094851559428) (lf 864786796906020910) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416622097) (lf 8855401011470265925660) (lf 35737416622097) (lf 35737416622097)) (node (lf 999917328870719638) (lf 14966980806) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 114362765885488) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187332) (lf 1080981571400237142) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953443865) (lf 7084387489496965791790) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890928797) (lf 990899679557025804) (lf 123709890928797) (lf 123709890928797)) (node (lf 3383707) (lf 127555697737784) (lf 3383707) (lf 3383707))) (node (node (lf 6936696433977169445004) (lf 9298023783451228373008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 1135012667535753280) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1098987170662613012) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 127558113656924) (lf 3162443) (lf 3162443))) (node (node (lf 100616656707719) (lf 1135012667535654936) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858267791) (lf 909832138022010900) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 1098993765584617508) (lf 16846332147) (lf 16846332147)) (lf 95668450910254))))) (node (node (node (node (node (lf 155653) (lf 756694357259911184) (lf 155653) (lf 155653)) (node (lf 8486322024707362447522) (lf 123151745384472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 127553281712148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 828753594659766310) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 954858789453594670) (lf 9731940491) (lf 9731940491)) (node (lf 62125695639569) (lf 9298167905236374257692) (lf 62125695639569) (lf 62125695639569)) (node (lf 712789) (lf 134153707094111) (lf 712789) (lf 712789)) (node (lf 68727732019293) (lf 120960238452784) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14295408773) (lf 702640708586242064) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 9297996778346138517550) (lf 1515703) (lf 1515703)) (node (lf 9298167940976811344028) (lf 127556637523980) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293453) (lf 990899682778251324) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 1008885487811264528) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288241712) (lf 8265105220901695832128) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175145189) (lf 945870280889876500) (lf 16175145189) (lf 16175145189)) (lf 3457357))) (node (node (node (lf 1597587) (lf 1080971122617221136) (lf 1597587) (lf 1597587)) (node (lf 127555698237606) (lf 6420223628153316507676) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438020455122562727954) (lf 860285396503117862) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443547861) (lf 127554489778214) (lf 16443547861) (lf 16443547861))) (node (node (lf 11745222795) (lf 1135014320695902262) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 7084387486198430908456) (lf 16308920467) (lf 16308920467)) (node (lf 121510733439179) (lf 115455969452114) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345000124) (lf 945863685833375794) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 204821) (lf 6715317483540607893520) (lf 204821) (lf 204821)) (node (lf 138001394393259) (lf 8265096203806836424750) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564942032) (lf 107762071928852) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408159) (lf 990902981850005578) (lf 3408159) (lf 3408159))) (node (node (lf 1564815) (lf 954848888546885656) (lf 1564815) (lf 1564815)) (node (lf 116561454579844) (lf 1080987063388209228) (lf 116561454579844) (lf 116561454579844)) (node (lf 13429788193594314408036) (lf 127554489204772) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 116561319460888) (lf 11208351879) (lf 11208351879)) (node (lf 12684976269) (lf 8855220867485170778140) (lf 12684976269) (lf 12684976269)) (node (lf 7852433491) (lf 15570821168) (lf 7852433491) (lf 7852433491)) (node (lf 16577781975) (lf 107764085309488) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155233932) (lf 963877535526600768) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134152768077972) (lf 963862685006004264) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725987057755) (lf 828739301008506892) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 9002956961756329164850) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 8855193839290336739344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1423205656064114716) (lf 1008906378532192310) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925351) (lf 990873288056373268) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 15570862188) (lf 3326251) (lf 3326251))) (node (node (lf 15100813469) (lf 819750793317302296) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 8855446079352376918102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 1098976173398310948) (lf 16040943791) (lf 16040943791)) (lf 3178861))) (node (node (node (lf 10403029131) (lf 783718705078321192) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 963856087936237596) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 115461875818578) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 111063828348976) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 981897979403911246) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 8855419032465845207080) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 882806691430072332) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105569) (lf 114362498351160) (lf 2105569) (lf 2105569))) (node (node (lf 121506572230797) (lf 7084387473004291375120) (lf 121506572230797) (lf 121506572230797)) (node (lf 2072765) (lf 8265096210403906191418) (lf 2072765) (lf 2072765)) (node (lf 15638241477) (lf 882808890990231572) (lf 15638241477) (lf 15638241477)) (node (lf 3522875) (lf 1044956073385754698) (lf 3522875) (lf 3522875))) (node (node (lf 1315106069256880132) (lf 102259682131992) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249124504285601153036) (lf 945832893937762316) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507124957392) (lf 13960265764) (lf 132507124957392) (lf 132507124957392)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 878301992559493136) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 981897974504865816) (lf 1384489) (lf 1384489)) (node (lf 132506252353681) (lf 93464864047140) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 990883183661023270) (lf 2007157) (lf 2007157))) (node (node (lf 10537246853) (lf 1080959575597105187) (lf 10537246853) (lf 10537246853)) (node (lf 11216124826914795094032) (lf 783718699239850024) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 712729) (lf 127556905590858) (lf 712729) (lf 712729)) (node (lf 68727329235005) (lf 127557442355248) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910023) (lf 837748699420622864) (lf 1677910023) (lf 1677910023)) (node (lf 12953526441) (lf 8043645202929371578414) (lf 12953526441) (lf 12953526441)) (node (lf 794719) (lf 990906276626792460) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 990900782289879100) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 8855391997673941401616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 954876376337989708) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925227) (lf 1098992668220751892) (lf 1925227) (lf 1925227)) (lf 3457359))) (node (node (node (lf 172037) (lf 92369915805720) (lf 172037) (lf 172037)) (node (lf 32438747488267) (lf 7600815248872875294748) (lf 32438747488267) (lf 32438747488267)) (node (lf 118211795902611) (lf 127556167974950) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549845) (lf 93465736511530) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892968591) (lf 927848738104918074) (lf 13892968591) (lf 13892968591)) (node (lf 12416606357) (lf 8264979106917989695528) (lf 12416606357) (lf 12416606357)) (node (lf 121510733373595) (lf 127558113550428) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 945864785345003570) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 7895909104260166680592) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 8855401021365870575662) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564843680) (lf 127553281228820) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178789) (lf 115462681165906) (lf 3178789) (lf 3178789))) (node (node (lf 2214830105) (lf 1134992876326060056) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 8043744299713359953998) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314358860) (lf 13153730596) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3277149))) (node (node (node (lf 13356032135) (lf 123156241842200) (lf 13356032135) (lf 13356032135)) (node (lf 12617859212) (lf 8855256896282189807644) (lf 12617859212) (lf 12617859212)) (node (lf 7852499029) (lf 107764085678130) (lf 7852499029) (lf 7852499029)) (node (lf 16577896633) (lf 1098976173398310960) (lf 16577896633) (lf 16577896633))) (node (node (lf 1543675923) (lf 1080969474624847936) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1134999473396219944) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 1044926382410612748) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445859000902036996286) (lf 1098976173398786098) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 7084333429808762830864) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 8855392018564662329398) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 882803393432010772) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 120960239321180) (lf 3162419) (lf 3162419))) (node (node (lf 1008911880453062800) (lf 954858784151683096) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129206509461643) (lf 9298167939321234718810) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 909828284765110308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3285391))) (node (node (node (lf 11476885643) (lf 878307491728326696) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260774) (lf 1134992876326453276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098995421161226388) (lf 15570862143) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599027) (lf 15570862128) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944596496403) (lf 1135020366734786638) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 9298239969427482083368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890978005) (lf 828739304498331660) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248821441) (lf 9002920936257845018680) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638221) (lf 8855274904083629555728) (lf 103914654638221) (lf 103914654638221)) (node (lf 532543) (lf 9298239979323086733370) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 114362363838484) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 120960238583900) (lf 3375425) (lf 3375425))) (node (node (lf 56628540203047) (lf 105558217064472) (lf 56628540203047) (lf 56628540203047)) (node (lf 1504253957890457614) (lf 1098955282677751820) (lf 1504253957890457614) (lf 1504253957890457614)) (node (lf 1990771) (lf 127556905418788) (lf 1990771) (lf 1990771)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 878307490117713936) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 1008923970718318616) (lf 3288670247) (lf 3288670247)) (node (lf 1080987069898670224) (lf 13154115620) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724936101522781798484) (lf 1044936279760240678) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154255887) (lf 1135002774548742190) (lf 3154255887) (lf 3154255887)) (node (lf 63225878470707) (lf 9297942731852075089960) (lf 63225878470707) (lf 63225878470707)) (node (lf 794649) (lf 120960238477404) (lf 794649) (lf 794649)) (node (lf 114852675792889672121417788) (lf 15570141232) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 954842291477086224) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 927837185985052718) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1044950571666784268) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 127557309005884) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 9298122862643030704144) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 1135023662652096588) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 127553281818644) (lf 16040943819) (lf 16040943819)) (lf 3227987))) (node (node (node (lf 2483200005) (lf 107214866432024) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 8264898035527627112476) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 105015306240048) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 114362364018730) (lf 7986798647) (lf 7986798647))) (node (node (lf 26939175854093) (lf 1008913531397734458) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443138197) (lf 7600923341861002149928) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029675210) (lf 134148204101727) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 7748542335944778924082) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 6715371526736136437776) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 837769591349788726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 882796796362145812) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 134154378838132) (lf 3309861) (lf 3309861))) (node (node (lf 2214797329) (lf 864783491727163416) (lf 2214797329) (lf 2214797329)) (node (lf 963883583311200390) (lf 8855419056655101018196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 120952453464100) (lf 7584210991) (lf 7584210991)) (lf 3408225))) (node (node (node (lf 335889) (lf 878294296783290396) (lf 335889) (lf 335889)) (node (lf 26941189349415) (lf 864776895462899740) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785989) (lf 107764958855228) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443580601) (lf 945857082320945200) (lf 16443580601) (lf 16443580601))) (node (node (lf 5570453523) (lf 116561319460940) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 7896161319033439420456) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767885) (lf 114358604922892) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657969249) (lf 108864805994552) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 8043564121643404345360) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 864793388137316410) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 1044932980017348628) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 127558114394204) (lf 3326259) (lf 3326259))) (node (node (lf 352291) (lf 1135002771930857496) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 666609717040283660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662171696) (lf 1098979471933243428) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3506545))) (node (node (node (lf 1155085) (lf 819750800632234030) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 9298113862040845713436) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804116164807) (lf 13154222175) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 15570878512) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145187346) (lf 1080980469741125716) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953558569) (lf 7822239238048180518958) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733455517) (lf 909834886264209420) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293443) (lf 8117513249515194957880) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 7896071233846752313360) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 981890277923455040) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 107762072518676) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 1044956073922625618) (lf 3506497) (lf 3506497))) (node (node (lf 100617059377319) (lf 981890277923356696) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967755) (lf 105013292957716) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255332403) (lf 13959528484) (lf 8255332403) (lf 8255332403)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 981891930814890000) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 1135026961187029016) (lf 3825541157) (lf 3825541157)) (node (lf 50033618231379) (lf 120952655151140) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549875) (lf 1098986072358944806) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 927841589735833654) (lf 9731956875) (lf 9731956875)) (node (lf 12282388627) (lf 7896026211044618059816) (lf 12282388627) (lf 12282388627)) (node (lf 67626206978123) (lf 134154378182751) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224522429) (lf 936852088531943474) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429905047) (lf 1080943082922508304) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 1008901980485681198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 1099005861823414284) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 15570878660) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 783712100156669976) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 1135024762163740748) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 828753594659684388) (lf 15772246187) (lf 15772246187)) (lf 3293529))) (node (node (node (lf 107762072780933) (lf 5100822552) (lf 107762072780933) (lf 107762072780933)) (node (lf 15771984011) (lf 6862972507520915324956) (lf 15771984011) (lf 15771984011)) (node (lf 8929206032956583854226) (lf 13154115632) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023639) (lf 1098992669697146922) (lf 2023639) (lf 2023639))) (node (node (lf 114908697059469) (lf 107215269232704) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443220117) (lf 8265006128515753967656) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956382669815962) (lf 936830095748923404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 945870282903142450) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 7822176171160722800656) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 8265006136212335362102) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 828743699055116308) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 1098993770953605202) (lf 3162411) (lf 3162411))) (node (node (lf 6509830161) (lf 981877083783626776) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 9298239993616737894484) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 107764085309476) (lf 16175194343) (lf 16175194343)) (lf 3514795))) (node (node (node (lf 2885787659) (lf 927831143905607708) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 8855301932278463594524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 117112149942421) (lf 14966898884) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753999134904) (lf 107764756480048) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14161191059) (lf 131954482479180) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 9298113868637915480104) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555702301) (lf 936846588423585804) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050865) (lf 990899682509815864) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736230924) (lf 6863008529720864587792) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12953559197) (lf 954865381221695546) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 936849887495389204) (lf 7852630117) (lf 7852630117)) (node (lf 3309881) (lf 134153707094124) (lf 3309881) (lf 3309881))) (node (node (lf 1466531) (lf 1008906378532012056) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 107761535541260) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192074449) (lf 13960249380) (lf 132507192074449) (lf 132507192074449)) (lf 3309941))) (node (node (node (lf 9887797105876965343236) (lf 864786790463569966) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446959) (lf 9298122869240100470812) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 120959567388764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 990902974870536240) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 1135024766928781398) (lf 10537312403) (lf 10537312403)) (node (lf 1405154423445192728) (lf 837765193303277614) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 139103322218653) (lf 127556503306252) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211529) (lf 1099005864776204344) (lf 3211529) (lf 3211529))) (node (node (lf 8117288054694580748428) (lf 927820693310636048) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 936859783100186644) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 1099005867192123484) (lf 3260747) (lf 3260747))) (node (node (lf 127005875314855) (lf 113254932774936) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297862) (lf 909808494965243924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662547) (lf 127558113525796) (lf 16443662547) (lf 16443662547)) (lf 13086851107))))) (node (node (node (node (node (lf 155655) (lf 783715955024183312) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 131948912148504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 132506252353743) (lf 105013293449236) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315699) (lf 107763279986726) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246859) (lf 963877534318641198) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446929) (lf 9298239962830412316700) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839167513) (lf 114362766057546) (lf 5839167513) (lf 5839167513)) (node (lf 70926889558125) (lf 15570960432) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 954848892909928580) (lf 756683904919994384) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 864786791067549742) (lf 106115288719529) (lf 106115288719529)) (node (lf 1135030266232520860) (lf 936859782563315724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326221) (lf 127556503699516) (lf 3326221) (lf 3326221))) (node (node (lf 270363) (lf 1080943082922934288) (lf 270363) (lf 270363)) (node (lf 96718788228421268288241696) (lf 8855401031261475225664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241449) (lf 990906277163663380) (lf 15638241449) (lf 15638241449)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 1134996725959720976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15570641062) (lf 6862945485923151052828) (lf 15570641062) (lf 15570641062)) (node (lf 102158438020456222074355730) (lf 107764958674982) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007269) (lf 909820588183650346) (lf 2007269) (lf 2007269))) (node (node (lf 13892706443) (lf 878307492936286266) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 837761894768394280) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139091) (lf 1098993770618060882) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606779068) (lf 127556503617586) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3825410069) (lf 6862891436130552741904) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393243) (lf 8855392014166615818286) (lf 138001394393243) (lf 138001394393243)) (node (lf 1013431976714698912) (lf 909808493555646484) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473695) (lf 127556906418250) (lf 3473695) (lf 3473695))) (node (node (lf 1826959) (lf 963856087935844376) (lf 1826959) (lf 1826959)) (node (lf 125357547602052) (lf 1135030259721961548) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429734148749317144652) (lf 93461709930532) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 117658683621400) (lf 13355835527) (lf 13355835527)) (node (lf 12617859212) (lf 9297942725255005323292) (lf 12617859212) (lf 12617859212)) (node (lf 5704933397) (lf 134153237332016) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 114361155076144) (lf 16577781943) (lf 16577781943))) (node (node (lf 114359947894926) (lf 981891934036115520) (lf 114359947894926) (lf 114359947894926)) (node (lf 134153036513428) (lf 981877083783921704) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332555816989) (lf 107761535057932) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023615) (lf 1044956071775141938) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 9297915697060171284496) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 1080963973643862070) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 127553281327124) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 134155989450868) (lf 3359023) (lf 3359023))) (node (node (lf 12953329809) (lf 837765192095219736) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 9298167937122211463254) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 846777889042399268) (lf 16040911055) (lf 16040911055)) (lf 3244397))) (node (node (node (lf 11476770955) (lf 819747502097350696) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 981870486714155036) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 115461875032146) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 13960249392) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1008919577168183374) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 9298140890235679752232) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718491165) (lf 7453313345080875483148) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105537) (lf 1098987173078532152) (lf 2105537) (lf 2105537))) (node (node (lf 121508719730843) (lf 837748700628860944) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091037) (lf 8855392020763685584954) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 1044938477575569428) (lf 16443547845) (lf 16443547845)) (node (lf 3178813) (lf 1099005865984163914) (lf 3178813) (lf 3178813))) (node (node (lf 1368103) (lf 954865381221548056) (lf 1368103) (lf 1368103)) (node (lf 1495254456089550860) (lf 990868890211549196) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 140753663541456) (lf 15570878500) (lf 140753663541456) (lf 140753663541456)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 837759150552727568) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 1008922871206674456) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429430990) (lf 12818186276) (lf 131956429430990) (lf 131956429430990)) (node (lf 1675407238955417700) (lf 127554489286694) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 702640716170477700) (lf 1080959579020197934) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11216124835161333628944) (lf 7822203205952626606120) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 794709) (lf 111057922941002) (lf 794709) (lf 794709)) (node (lf 68726792364093) (lf 127558113525808) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 864770297587499024) (lf 3691192343) (lf 3691192343)) (node (lf 1581241) (lf 8265006131814288850990) (lf 1581241) (lf 1581241)) (node (lf 778331) (lf 127557308612620) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 127556637917244) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 8043744265628499492880) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151800) (lf 963886874261880908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 1044950572203655188) (lf 7315742795) (lf 7315742795)) (lf 3490127))) (node (node (node (lf 303109) (lf 95668450738200) (lf 303109) (lf 303109)) (node (lf 10994736874783047434250) (lf 7822176177757792567324) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361361107) (lf 1098983323579875366) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443547861) (lf 1098971775351783466) (lf 16443547861) (lf 16443547861))) (node (node (lf 7600842263877932630150) (lf 963877535123947578) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187379) (lf 8855274917277769089064) (lf 16443187379) (lf 16443187379)) (node (lf 138003542139035) (lf 120953527591004) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007727) (lf 990900781618790450) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 8855139796094808195088) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 8855446057362144362542) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 81371108507668) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 120960239304796) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 783718697226534936) (lf 2214830097) (lf 2214830097)) (node (lf 127007486173319) (lf 8265105231896812109908) (lf 127007486173319) (lf 127007486173319)) (node (lf 1957999) (lf 13287948324) (lf 1957999) (lf 1957999)) (lf 3342685))) (node (node (node (lf 891803995751956615) (lf 123158389325848) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12617859212) (lf 837755297698627612) (lf 12617859212) (lf 12617859212)) (node (lf 6241820693) (lf 846777891391242296) (lf 6241820693) (lf 6241820693)) (node (lf 16577798329) (lf 846777889042399280) (lf 16577798329) (lf 16577798329))) (node (node (lf 1812111379) (lf 1080971125838446656) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796951) (lf 7822347321140702724136) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605901) (lf 107761535156236) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 882808893406150712) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 783705505100316688) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 8265105215404137693238) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 891810592686751764) (lf 1925315) (lf 1925315)) (node (lf 3195187) (lf 15570960582) (lf 3195187) (lf 3195187))) (node (node (lf 1335331) (lf 963865983540641816) (lf 1335331) (lf 1335331)) (node (lf 129207314768011) (lf 9298240000213807661152) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974385) (lf 114361557778468) (lf 1974385) (lf 1974385)) (lf 3408241))) (node (node (node (lf 13624369291) (lf 1008898686447255592) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260750) (lf 8043735265026314502172) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653250196) (lf 15570862271) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599019) (lf 13154222128) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496389) (lf 1135020368882270286) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 6863008546213539004462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 9002839847275296391180) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 945870283305795640) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 9297996761853464100880) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 927847081589702720) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 945863683820109844) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 1098999269317050460) (lf 3408193) (lf 3408193))) (node (node (lf 56628540137479) (lf 927847081589604376) (lf 56628540137479) (lf 56628540137479)) (node (lf 12322920488879339945998) (lf 105013292859412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 115462680231972) (lf 7852679251) (lf 7852679251)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 927848735286345744) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 1080981565829988376) (lf 3825541159) (lf 3825541159)) (node (lf 1080987069898670224) (lf 111057050353700) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1675407238955302996) (lf 936852087726637094) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 5301739535) (lf 878304194132918326) (lf 5301739535) (lf 5301739535)) (node (lf 11289920813158002606098) (lf 6863008542915004121128) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1549291054145634328) (lf 15570960479) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139105067245789) (lf 134155988795440) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 963849490866044944) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 954858784151928878) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1044956069225005068) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 1044956072446230588) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 8855446040869469945872) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 981902372551442508) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 1099005862360285204) (lf 16040943787) (lf 16040943787)) (lf 3277139))) (node (node (node (lf 10000375941) (lf 105564055535640) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 8855193845887406506012) (lf 15772016811) (lf 15772016811)) (node (lf 8929206034056162730178) (lf 105015708942384) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 127556503552042) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 1080966176089964602) (lf 3288473613) (lf 3288473613)) (node (lf 12685090965) (lf 7822284270745919422504) (lf 12685090965) (lf 12685090965)) (node (lf 8191345281055680184474) (lf 666609713080860684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 8117477217419641045042) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 6862945479326081286160) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 8855274924974350483510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1044926382947483668) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 990907379896516690) (lf 3326245) (lf 3326245))) (node (node (lf 4362346521) (lf 92364077334552) (lf 4362346521) (lf 4362346521)) (node (lf 1035941177349128326) (lf 9298140914424935563348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 15569649700) (lf 7449927727) (lf 7449927727)) (lf 3440993))) (node (node (node (lf 335897) (lf 783715955829489692) (lf 335897) (lf 335897)) (node (lf 26941189349391) (lf 7822284264148849655836) (lf 26941189349391) (lf 26941189349391)) (node (lf 134705007206611) (lf 107764756766780) (lf 134705007206611) (lf 134705007206611)) (node (lf 17248886969) (lf 990893079265738800) (lf 17248886969) (lf 17248886969))) (node (node (lf 10134659219) (lf 117660831105100) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8043735271623384268840) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057749) (lf 945832893065068556) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969217) (lf 909834889216999480) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 8264925050528321617936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581245) (lf 7822284280641524072506) (lf 1581245) (lf 1581245)) (node (lf 1597603) (lf 882806691966943252) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 120959567495260) (lf 3424567) (lf 3424567))) (node (node (lf 417827) (lf 837769590141796376) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 76972189581324) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242032) (lf 107764756480036) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3539313))) (node (node (node (lf 15944059559947) (lf 837765199141748782) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189333009) (lf 8043744272225569259548) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211661586583) (lf 134153573490804) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 13288439856) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981044251920580612) (lf 981902379597906006) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 8855256906177794457646) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 114362363772940) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 1044956072177795128) (lf 3318163) (lf 3318163))) (node (node (lf 121508719730837) (lf 8265006115321614434320) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564859) (lf 1008911876090331200) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1098986071150985236) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 127557442568274) (lf 3522881) (lf 3522881))) (node (node (lf 96218610196615) (lf 1008911876090232856) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858300559) (lf 107764958527508) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 134154378182692) (lf 7718199347) (lf 7718199347)) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 1008895936393117712) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 1080987063388209176) (lf 3825606697) (lf 3825606697)) (node (lf 102158438020456222141603906) (lf 15570034724) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662549) (lf 1044946175365038118) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956871) (lf 963877534855512118) (lf 9731956871) (lf 9731956871)) (node (lf 16308953267) (lf 8264961092519480180776) (lf 16308953267) (lf 16308953267)) (node (lf 104575551798932480008470554) (lf 990907373118521426) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664395965) (lf 108864805945394) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 963870385950048390) (lf 1134986279256260624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 1080959575597350958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 747678904554389524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490077) (lf 13289160812) (lf 3490077) (lf 3490077))) (node (node (lf 1826971) (lf 837755296490422296) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 1008926169741606988) (lf 1663171) (lf 1663171)) (node (lf 1126030764498567338) (lf 107763279904804) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359067))) (node (node (node (lf 1105927) (lf 13086851096) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 7084333436405832597532) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 13959159856) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023607) (lf 1044950573680050218) (lf 2023607) (lf 2023607))) (node (node (lf 114909770817677) (lf 927848738507571264) (lf 114909770817677) (lf 114909770817677)) (node (lf 103366442500244) (lf 8855301938875533361192) (lf 103366442500244) (lf 103366442500244)) (node (lf 1810525) (lf 8117234002149041668108) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 990906279176929330) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 7895963147455695224848) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 8855301946572114755638) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 107762072027156) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 127558114377820) (lf 3244331) (lf 3244331))) (node (node (lf 6510092321) (lf 1008898681950502936) (lf 6510092321) (lf 6510092321)) (node (lf 50033081294923) (lf 8265123247394833252438) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 108863596937252) (lf 16175194319) (lf 16175194319)) (lf 3539297))) (node (node (node (lf 5033271307) (lf 927848736091652124) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 9298023790048298139676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470319253) (lf 111063829307466) (lf 134704470319253) (lf 134704470319253)) (node (lf 135256306679992) (lf 114361826246704) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12013723795) (lf 138551552344140) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8265105207707556298792) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 7748434228663000907788) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 127556503666744) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 819734302119346192) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123837) (lf 1008908577555447866) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 8117396136133673811988) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 990906280787542090) (lf 3359035) (lf 3359035))) (node (node (lf 1315073083908046852) (lf 1080963973643681816) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 59928551710733) (lf 108861047169036) (lf 59928551710733) (lf 59928551710733)) (node (lf 141303419314385) (lf 15570862116) (lf 141303419314385) (lf 141303419314385)) (lf 3342709))) (node (node (node (lf 9887797112474236461066) (lf 878307492130979886) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 62125695688721) (lf 8265123215508996046876) (lf 62125695688721) (lf 62125695688721)) (node (lf 1108007568553853078) (lf 15570878655) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 111057922768944) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14295408787) (lf 1080987066810892384) (lf 14295408787) (lf 14295408787)) (node (lf 1405158271937216536) (lf 7822257252446690033710) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 139103053717661) (lf 107761535647756) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293449) (lf 1098979471933669432) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 954842291477512208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222010417) (lf 8265096213702441074752) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266164902) (lf 8117477200926966628372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293515) (lf 1098999263142969436) (lf 3293515) (lf 3293515))) (node (node (lf 100617059360903) (lf 116553870311448) (lf 100617059360903) (lf 100617059360903)) (node (lf 8191291231262545068174) (lf 945837291984273428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 120953527566372) (lf 16443662515) (lf 16443662515)) (lf 107212047581200))))))
set_option maxRecDepth 524288 in
private def p28212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7c1e943d1873e0f421ffc51b07fd0ff628d83fc8807146c20142eb86f20baa177c37905dd0bc61bc82f0886f0e8421b433786ee0cda197c377065d08260ec8208840b0764102420b83b2082a21fc3a1087d10e61d084388407076410143b9873a0ee2240c519090111fe28c847e88fb146423e42e986f20ba2176c37905d93e4e0528f9285530774154424383b6090a1ddc39d07750ede1ce83b687670e741d943b5873a0ed21eac39f07a90f5e1cf83d6887b0e8421e44798a3211e223dc51908f50e3e1ba838e871b0dd41c645298a2a14a225ec517097912e628b84b8896f145c25b44bb8a2e12ea7c8c39f1f21149e28a85268a4b1454292452b8a2a14aa82ec39d20f5155e2ab905c86c3070c1b04fb58a323ed27ddc3791f7536a601c8dd68b5307642d447e3807636a2392c72503191d5e3f18756a10717042f1508184660cba83fc1c3072141f638b87dc84d31b3413481a8a0f701342be83baa0f30774339866d055141de05480a5004d41d627c8528912704fc4495073888a11446b7443b874210ea69ac4511a6941c61bd80a11f4d41be0d8833b20db04b40ab506b83661efc0ab87218ef21c8220ec1310cd6107425043318ce60cc2834c5bd0b761562833cd77088e3cf2832c6b90d821a8221dc6090875418e1d0839b08d9418636e86a28877039c21d505f873e16742ac505d8a920074104433386ee0cca3a2c59100ba14e411787c30ed61d1282dc0dd087941662bd85770d99415e1198330852f075c14b50558742037421d50538ce60cca828c3a108751bfe3d886fea09f07642b98204a09b0254130433586ee0cd2825c3770ce60cd2824c1c101160312138c37b04e1411e1ba81c30719411613690438b9217142ac4cff8252049465c43938dda0e4a67dccfb19fe0f6c67a5041824a34f281fc6c10d6e198281ec6cf0d253d061ee8f40a07707540308230a073034c01a844b1f6e40de3bd80f68e2f1ec438b4fd58fb2184a38cc76b0e311eee2a285470cfd1c7629e853f0cfd0b0e36c833b036204c41b787b30f6a1eec3fa87ed0f7a1d7c38e87751faa055c7c1829101d60bcc1614f958afa3e5281ac6d50b6a40ce3dc90318fa61f442ec502f8dda072c1c8425f8b6a0dcc13f809504bd40b636786670b46133c34a85d70f9f1fac3f687ce86c30d84815c6e1072140a63698386a04f143436a851ea04b071c1c846ab8116021c3558045004d408e2ae9021805e3efa80fc73d0e591c4e2f8845101a203dc14b80c90e2540767fe86db0d99406e0e48ffa8a5b1bb42965019825204946ab50178c9e195c3665015824a114407b474d80c208ba064c7e50e99030e06481930185404e0928d3ea02309e4141894c8a5b14540e5852ca01f403c2b0855f1e91403e6f0855d1bc5367e10d82151b3d40366d682131c0d402e799855d1e694026241848b13fd3f661b68fd8a00f0b6c7ca500580d20f4a3a3c7f50e8d34ce69082131a65400e286851f02aa40063da8fff8fda1c727fec66f0cda15627fdc0a1018d3fe66d982131c11081e0ec82069fdb01a41ea4f9583b23e52790cf331fda3c827fbc59907aa0f4401086750ab13fd61ba83929fe7062c05d4ff18ce213dc3534fef825e128a7f6c3df19ed3fae2da82790bb1100628d80ad08013fa603483d69fcf19d421784b89fcb0da43544fe39e660f8467b4fe18a1a06fc7ec851f1fbf1dd47eec7bd0f753f6e1af86a29fb306fc1c54fd7806e3e940134fd58cd604c418f4fd386ee19ec2dd86cc9fa3145427d8528874f00ec1d341858c421a920c1c183031e06127e7c2fb05f22ce237ec72f0fce1bf27e6c5c10bcd198e24c86810a11197e33186b90cbd3f2e3e387309f931a241f085aa9f8f150429d83b69f8b1a2422986149f87074401981e49f83163c2d34fbf83a207923e3c7e10f8d3ef634586149f77192408e82ec9f73112c06980f89f6f15840f24fb58c92047423e477b8e661c563e687148e031dec3f287009f67192c32886cc9f6300e41d34faf829e0f840414fad8b7e179a7d5c193032209c436282ee9f4f170413845eb8a2a14b22d6c39f1f4d16a62b9822105be012410445318b5a14c42d445e58bca1aec2f54fa98b1e0f6c2d54fa78b3a01c41ea4fa581b2035c0d44fa38e9a1f943ec44018b9610027d0c39b07e60e9c29e83d484df0dec1374f898a36172c20246ab82be05a404381a901ae3e22354c6a90d6e1aaa7c4c1d9011e009c0af81691f113e7e3f2877a8f0b1f4c3c24da987363e7a3cbc5910b1e36a239ec7e50e791d4e2c88fa08de71bcc3cb474f8de61d4a39dc73b0fce1d3a7d0c7c50b551bde37b87429f3f159c23383a89baf0e6c2b283a684d70dec135477f87360e9a37bc6f70efd1d466928dc9056e375a39cc7e50e711cfe3a887e10e7d3e763dc870d8fa61c327cdc1170236009a7ccc119022a009a1c8c37507213e5e338813909713e5602682088df71d7c3fa87e887130db41c446f98b6a1b542878095037a147c3d987b90df61be43cf870d0fa2128c05d83df0bad3e4e35f86bb046a09ba7c8c13502720f5a7c7ced707be3b820f1c1d103c5224e35f86b704720cd2404c809119e205413f887e90132024449827b10493e3613e82871295202613e828710113e2e0228f89809206a27c3c03907513e16016802b005e32da7c1c1bf070d) (ReplayFast.packedGroup 6 0x453e08e847ea02b1b4480a514da0ee09c28a5c3a1073e12da8a4c0ad04e1451e3918790a28b0c1c7fa86b90d7644d28a1d0b502b1450638f8762a16f04b433490b702b144fe85a8692a27b08d4137513b86de1d7c37a831f02120a4417651398ed61d8a89bc12f094144d60fa827103420bba84ac349212944ce1199067815a419a898c00b0e8544461bb9110a25f066c063512d8ed604bc333818d08e61282895cfff02b1423e0df908ea253050c19951278f421ed2892c38922470564890c71f0ee9447e04b80ba8e2316cc04b8710a23b168c88150ab8dbe42aa876c6e90bd5425687a82330722063c0c990f0a0971b0c860474f8dd64092378c6df21290436119904a8217043408582970e9e1bc2815c12d205504d60998135004d40ae19f90ec8e4f071c815470d8e1a1c9a88dc7a10f15446609b904aa22f19043665115877e444e2dc83eea22319dc19986038c061b32887c6eb07213e467c88404a1e704dc879510d9cd60f74732510b8b36090a884c67b0669441e33884ef0d4d4416377872d1f7d440e04a85b50e21440611990c10336412a87fc12d0676056287ec3410da60e222dbc1af21f20cfc2db50fb812a09ec05d50f989be43de368851ea1eb08cc35b86bb066a066c860503584fe40d2879c23321e343043618334a1df04b4876c669064143ae2b383a8a1d31b4c873c38921cb1a54871c7cd0edd4386048818b0bb5437e01c83a4a1bb062c84c50db8cd60efc25150d98112030a86bcf9905dd435604d83f0a1a719f425e50d18112021401350cf897a12ec214850a8b6f19a4096836f09be1b440d9850d0f661ed43af8fff0f9a0c8418f815702b21a543498fe100ba16442f880d100f2169c3e2873d019214e411782970c6a16dc39550cd850e423a2d8c0c90a720a5c31a85b10e55432e04b83f0a19309ec04a9098a18f00dc04750998712426405d50c5813e031a85fc5b504fa42fa861c0a1218308cc13750bfa13a42f63eb85d6a177168c36784e7025e199c1df86952142128a85ccfff0e4942de34a90b58e421fc2859c1310cd60c82858c131094542be115824aa02b405428f4ff39fe60562856c573040d42ae0e284fd0a5542a60e285eaa14f16cc1f750a58afa0ee2851c12f09a6199c25150a18ed61fba84fc0f102ad1ab6362847e8bb70c84115826e8bab176c35685d4a13b06c484dc6d7071142663878774a12f0284137509589fa421a849c6d9071142460509072a11f1b641c48fdf9fbe147a840c6d9210142360ac90010a3d1f5e3bb87d6a11707242945089839217aa843c1c50a51420617d8422a0eb147c3eacfdd0fa941ce2e0826ea0cf172c13742618b72098282bc22b209b01d41255045a0e639c281cc565074540a633384a0a02b1a543e687b487270dd41c95011831a1f02388c0bb0bae1c443eb500d8b7e100a801c6670fa53fde2df85e89fdf17041364fe38eca1efa7f0c6930aba1a52355c0370d5509a61bd82688e8b07543a242c3898e0b0a37cc4c30df13f261bd90448e27075c3894fc58366400a7ded07320cd367e6cf900c9f6f00b480a4faf80623eba7d5c55d1f893e0e2b08fbc9e8315747e447f986da3f823fbcfe31e5d1fd61bb90808fe7145483a441d8a1e10723f6c3df1e811fae1b9904c8fcf0dec82b47e5850a40423f0c36d20511f6e0e890388e9b164c3a647d38a1e3fba3dec1951f551ec601a8fb68f4b15847df4779873e3fda0c2c6db0309077e0e881de87170db41c5423183aa08c2117c1d5045d0f261cb83c88a3f143428f42d986e20b620f9c1d303e507c60e981f084c30dcc13043c5872e0f1216bc37105ad0c761b7831c84c70dcc131425d86e609720f0c1d103c10a660eb829888470db47c1438786da0e1a1c2c36d07090e0e1b6838287330e64211441f8732107a213c399084d10861cc8420893f143c24f44a38a1e128a1f7c51307dd1c8e3bc87228eef1de43bb47658ef21d92388c7790e2106363de818c8e3f1ef438f47878f7a1e1a3c7c7bd0f1d1dae3de87a48e1f1ef438747378ed61cda383c76b0e0d1d563b5875480171ec4005479d8f621e72382c7b10e091e663d887988fa31f4c3e8478d8fa61e323e6c7ed0fd51e863f687a08f071fb43c147618fda1d82395c7f50e551bd63fa86f48f3f1fd43cf47898fea1e223afc7f50ebd1f0e3e687da8f5b1f343d647698f9a1da23adc7cd0eb51eae3f087aa8e971f843a547038fc21c0a3acc7e70eb114e63f285388ddf1f9437747938fca1e4a35ac7f90d691f063fb86b48e571fcc35a45398f8214e2394c7c30a710636394818c8e4f1c9c0c647238e56063237ac7230319002e37a800a8de31bc400546ef8dde002a0f2c1d10aba0792842c03b08c60ea218fc36f063d0c861b783208943143c25043ed8a260fb21f5c51307d50fc628983f087870e5c1e143c7872e0f1a1e0c397078110961cc842486630ddc198439383960e4a7c3c39b1f0d417e0ed905ea0a70ddc829505b8742416a803c57d200d41ee0de90269fb31b647ec503b8b2640ea802c39f20093fa61cf8fe89f87157c7e14fd1838a3f427f6c39f1fd90e9e1cd83a69f630e6c7d84fe78a2e3f9a7d3c37b1f4d3e5e27b8f9684db0dec136427386f609ca202c51b080912d628b84b4874b0e6c1d243a987360ea21d1c39b07450f661cf83d887a7)) (q (ReplayFast.packedGroup 6 0x1e643d845b1888e11146cb45358c561a8a1b5c64923050a2e29e853b07e60edc00b83d4847308e409f832e84b31ccc0ef41f3894a416a0a8c73b0882304c1088bf318962f6c5fb81f3059a0b4c16a8c5102a227146398535006a084462580d117b609146188fbf0e6a1c5c07c80f7035a1cc43a587330f861cb4064859106722f445f981d306d60dec1ba85f1053218547d5831906361a1c39481591876096443e871b041e16c414549c58ac214d615c8c7682a32fdc01a81511f7e157c639415198aa312c5fb80d1006a110439687350f261c5c07c80f702a231a416380d10882115c63285f7245507ce5f9922901a200d429a8c7703e631540ef80d108821cb439a80c90e2e0a5c07c85f702a2319422b8c6883e700d40688bf31e8207ca39dcc13138a31ba29ac5610be2078c14b852f81921cb20f9c5350e5a078c299852f052e1cec0f945358e72032429a4f41848a486a4e2cbdb048a30c41088c4b17ee034419c8bf303a60dec1ba9231138a48bc7a08b09057231dc1b183650f6231cc5218b290e5a06c434480c90e513d061228c311e822fca4e2c24518622fdc5f9837906f611444e25231848a30c45fb8bf306f20dec2f889c598ee0ae46288c3b059a049c12a89c4a45f2fdc5f9837918a20b3409389daa45b06c48924729852e0a64166831902b244843f041ed81aa17dc21241eb97e6074c1bb837b03da07ac39486ef0b1a016c1214c6f84220afc163865518dd1d9e115824884b703243b3425997e60dac12c825b202147a65258b3906762cd229ac1f30a6a0a5a653c37706f60dd4583833d15f9084660991ef17e647a42b08c6518ee0abc15a8c5117ee084401a8ca7238a1cd438b91f3888e47ca915c48d0731488e1b182c8a43f004400f808e994f032c65351e9a3d247bc5f98bdb18ca2fdc01a921f2446489c0f19229841e30ea913c5ef0896475a911c0b1006a2fcc63b82af18a208440f187350dfe010c0918058a43f00d48f78c6501a62fcc1bb83791876083c0f187350e2e488c6188067243e15341548011011e051c22380f8a4472fcc61d820f006a47bc63281e30e661f0c1159223089648962f78612a44731dc910c2b30491487e1bb837b242148765f981e70445486e6188f4184aa30ea63fc5911e81169e0f08fcb0b4d316613f8287139130b62fe905097e72fcc63f8c2d18b148662a68242994f034c1bb837923de0aa42ff8ca6a42f036c1545215850e09fc584521384860922908c067048548162ce8071048531fe5f992050aca30b463f520f8b260f12906c28704fe2c1a905c971129e09f44c352098a8a0f52902cbf3240a1dfa37cc1310cd61be2903c51301360632902cc2d06f20dec006820b0ae631fa3ccc7990e69480e00587349f530aa41624c2d86f20dec613c57d009a082a605c55f1f7e3f2c7d44bf3984e302c5f98c2d240315941d351ff802e023a8fec7371f7d47ee0ba8106a3f30fcc2d64c2f8076118c1d24c2580760e92605cc0b184a30ba8fbc4a51fd10f1e0308593078d30966058441184e308e2b383a29817302c01a8c2518461cd438b91f5824a03da611cc0b184647128f9c12701ed30be2288c2e9857159c2308f86984b034c0688c2b23de30928f8c4510c2547be1bb837923db039c30482a8a3d715947c351e9856a0ab48ed460f8e661f0c30751e78f8e16928f2c70300f9478e18882229fab17c406891e3052e03247ea51e385f203dc83e86128e071c0c39851e1806a03dc3bd81e2a3bf15c41dc51dd8bee03541cc51db8d7e1b1c32e51d99f7e475e30991d58f861cca8e9c5f10c25308e10d8c22a3a31afc3638658a01b102c80651cf86de19a439551cd8dae06ec1439098a397076c0ec826ca3931b8c2c485e28c07181c30151c78cd21a5289ec02720ee44f28e2c03503bd1be613f86f8a38701e40d78158a383159c7d851bf8dd20724206852aa37b09bc138823703f215628ddc5b504fe1762876c1c9081a43b2889c09b222546e635c86c50bc51bf637e81e2a36f1b6c310865ca36b1b9432e51b3813a027c01351b189f646be3729086a35b04b4334831ea357130c1df8f5ea353104c2f551a786ba0e4288fc1bd223d469631b811305b1468e26f8158a343071c8ca519f89ce42da8cec7370e51466e2d189b6a3333a5410d8e00871b071c1c65197843a36da8cac30f071942de19f90b69cb3374c10d8e58a3270d5c3a751919f32009c14e82eca31f3e6c23f4fd780ce076c7eb518d838e46228c5c4d3099a2eea8c4c30d071b0d5c1c65187825a0cfc3349162a30b12244dd5183823a12028c0c667202945fe1ab82509e4b33ec3f68f2481c3039407081a8a2fb136c26e84c3150145ee2148478a2f345e426d84df134545e650484dd135945de214846ca2eb101420750ef959a2a9c8778a2aa2e7136c26e84d514e945c61ab8390a2df0d6c393516d826e0d340bd516b838a13ec29351698d6e179a8b3c5cb015a100a8b2c3210ec31d843b7511986aa4462849c1bf2125458e3af8320a16319ac858511d835e1b3c03c911c9fe706bc387871f1fe545867ce80ba821b04dc086515f84660cd23c2c7850f451c4636a81bd0e21457605481ff04e11c3638680baa2b710a423e51498b9645228acc26b03420bc28abc6ed0a5143e60d990f8a2ab199c34a5153a282055a8a8c78d0f71) (ReplayFast.packedGroup 6 0x90a9a1c1c1011603029a0c57507654a9e0c892a6a66f14ec99b533f8036005c00681fb1f32013a99ecb8b14ba0cfc5ad518fa5e6463a153c1dd0ab20a9c86840c78322031a52dc9f7035a296a8a2c5ff22894cee0ed824aa673165c12553378a7a173299ac4e709a62e7a999c59507a94cc6032806303514cbe02383b6a25f063c897532d83320bb27f6c5951fd945168a2846ca657007c083532983360cda3f9c1c90fe503160c880c48df71bec8e35327861a0e3a992c35b205d4ac628991cea5431704958434d869a0a8c950515983b607640ee9158a6470c3c1c94da184363682990c56d0b154c7e00d83b6a63b0764111531b8866182a98cc5470a9a173298bc359205d0d160c8847c84b7096c1a25129854644a298ac2ed05d6046410340c78342031a062c1a101894c4e215847ca623063c1c8530f86224c3631491b4a617188c32e530985360cca983c1d903ba0baa923c6c30d76491a982c4e5260746b419f812d22a54c06314865ca4bf171c92f52ff85460cca97ec3110c3646d2829c13720a54be618181f525f14bee01b8106a5f30a7c17552f788564bd623e847902360eda979c3a1073a11e28a2c1dd074218242ac46ad83221ab2183c307228a07d43de52f1861a3fd2977c6bb0d8a186c182865ca5db076c0ec929ea5d7087c72c52dd88fe4b7423c52e9a1b64b9e88d9114a16b42d40ab52e5842a086c6d243e789c20f9a954c311255102be00f8019015d4b8e14d8fbaa5c30474178506ba0d6147a54ec10f02222a7296fc18f09714b7608b843ca5b70c0c11252d98436377a96bc21b1be53f7e36c8fdf08454b5627784baa5a73e9408f52d188124222317c62f0ad14b3e07181a8a59b3e3c67252cb823a0bba964c30d07254b1e3158568a3cf479c39852c583624b0e1a087e0a55f030495780c2a583189c8da52bf8f421dba95ec0e108790576097914322a9056e0ad818702b914d636186bb0a694aee1db80a904d54ae6959804d0b9649d295bc32305894ad602482089543270455f82f715414ace026820685bf012416f52b18b96103a957c1c9081d4ab635d86c50cc14aae2d481a885bf0b7c10452a98d761b1431385870cb54a9e0d080c0a54b071c7fa52a381c210fa041c6bb0d8a196203fc7052305000e041800300fd4a8609b8332a53f0284135529d8f721f442e9529b84ce17326edcddb07be331a94cc18f0336030294bc1c102f54a562f880d10531020607c800901014a4e0e080c0a523034492a4c6f8a7e14ec16d8c6f00320aa2355c1d90d55498e01792628b4f157c2d34bf780662fda89ed1cb227946f682191bca2d31b0c8b4510384fe440a84cc1bb213146062629180a34706cc8d150bf8dae42fa864c1bb2191455e0de9156a51f00cc0f1528d806a078a903c373240d462e263918aa22b026c88a50f386a243ca86dc13121b543ee0dd90faa19b06f4866526f823249ba8d6c33f235904361a9810ca1fb06c487e500d8dbe1fca3a6c1d50e991ec60e887b088471b642114f978146403228bc5171f2d3ee62258fb8a51701742c8822ea51312941eb514f8c92453a8d3c56d0ade1b320e1c1c3234d4a0627a9280a50f0d44942c23324754a0e033806304dd454628f915107e14a06214927ca4ff007c00880bf02de023a93ec139097149ee0e28526a4f31b14361860b20d149de02583b4a4eb15d41db52738d961b1428c811b08fe49c602381a8a4df07ec1775197843e465a936c48f092a2452935c48f092a282a1f6c09707d949a69338bbb09262882933c48f092a284a932c30506220812931c2130dfb1bf402c526184262fca424c51b014606a2423c84710921562782c1b1037606dc4824f039e0a0f6c78150cb8b661dd43c790caa4bf170c2ac515784fe02548b0907a8ff31b643fc41cb8396455a92ec06f095a0f5a92dc6db0cb14966314865e8bb704ac0cd85daa4af06cc0ab50ff836243fa7dcc0351f7149562f88296a4a713145044a6f94de29c2928c56708c20ea280fc1d10f62407c3a6524f8ef6492a8f9c0d323e549368ea81e2a49700d407b46b58e421ad28a3c53b076541f68a383ee9f7317bc83e8fb8a49303042084c9997062ef413e8b288d7b145428d8c990d7a103a923c3670d4549061439240a0fb41f430a524585da0bbc14f81fd0ab140ce819851ea4873ec406046bd8d921af42f152418dae16cc0dd923fa0620e2a91ec6d7070944963eb85d2a06340c43b950dd89ce01e40d786cf06820a1c86e912494df29d42628a6ea47719f40a18334a4730d0419f89e2a1cf1b4c33390e6a21b443466745f58bea19a414c50a5809a4292829c34f20a548de3718660a46b15cc63751d98ac24762919c571076d178637186590d8a17822d8c5b1074548c628e850a896b19c425a522f8b3a0f5a915c7371f8516c601c803b0ace15942d8873aa4530da4128521b8a6e0f228f8c24b04a20d2c121518380be0f7c03e4f418436351a1e2c05f0b1e0f12343c1d10d0d1f762f78f410fba47c27a0c0d30e2e3eda637c2db04110f161ef83c497a31b4c3b083868e77156c29d8029001a1cec6ca8d971a5a33042f791d71f851cee39d83b908e23d046378bd11f013d0668e8bd1824a2f42637c12501a62f447018bf7a06e3f0a5e8c0d30bde0e644e2c79b0e3203da39dcde71eb61ca609287da8d0f))) (q (q (ReplayFast.packedGroup 6 0x48baa25c40b01423e9c2bec04d0af951262c285810ab13e2e7c5820a8afb15f41db46458c8a11fa89cc66b0262436c89c8320a28304b481591412385454e096915320554aae9558fa6a88f005c05282091f4d180630286010d9951169198571265e01347d345fb8ae608222fcc5fb0bf21b32a21c0fd020241daa20c6e31f99098604d8260a4af0d0492b543f8dd210347e6543d8c7618e42ac543b862208a20e1c6e7038550e627c8524a30718f432c4701a3061c041e25437850e4ec22f4c4070b7e1ba42f45435954e0a0c5b054338c42496aa18c47700960ee2a17c63d08fd2a4e2a2854d15254e1629d853f25ea4b74549c43d00320eda499c9331526251413d8abea42b48549c2542d87664d04a15c5790d9924cea15828704fa24caa15ca8b04fe24e2a14d0a504e2172c9a054278dca14a2a12c1d904e5508e0dd93d2a843011c1da541f83760e22865c1bb0dae432c1c4541d806a078c3bd80f2a63f152c98f541b8a8e4cbaa0cc2c9057e17fc154535f8326066c045929726be04048d954178b320f42a0ac2830b661762a09c4ff0d51504636186b70bc5503e35b86c10cb1503631190bd86ca1aa234bc6c10d2e496a1c2c5850b023ff207dc6e50bd503d636b90bd0709001607d800501e9502e2b8858aa813074410980432407480c0ef540784364e8a512ca25146e09f45145405867a289a9fdc39d27f5500e17d82f513b950065148ac1067e2a92543c33d150d4efe36a86d117152f2e5e58bcf09a62a0a83ad075277d3ee62b08fb8a23b09fc88e529b8b2e4a6a9e3c175278d4e2e0da938aa627190498952d58ce24b5297cc64325f144a633e9128a1ab16e486a53a38abe4a3a1a6c67706994b2e32492caa56715f4959512d8a1e44b283ec51320f9042e087810aa5731b0c35d93a28aef15dc95c53ff87f249d29fec28304fa2a329fdc5750ab14fe62b685650b154fde2548144a7e74fcc51553f596f22d8419d8a6aa7e72a9c19d8ab2a7e301b419480e302894fbe13a8b1ea7db066425c53eb80de12c40a253e99512289419d8a8aa7cf09d41418b26a7cb17740614aab825e04b455553e3814203029f0c33b16bd4f7e6fe82131c454f762bb8204a78308cc9c14a178906285a59ecb3d05f227da972cb3f05f227e283ad3c104ea0a0c59745d78daa41d42eb4e0fa5ca383a9dfd3bf15794f6e4e089b504fa26ba9d7d3af27614f6614d8330a7af121c56f529d8daa4a7428f529b8aee4a6a54cc9b715660bdc54c53d581a22fda712ce25042638029e9d09b275f1f5c9d7520f80c2483a666cccb042633329e8ca8f156e09f456d53cf85924eac16047418f861d0270ac2c905b60b1a6e9c5611d3136966e98217043a36926e9cdd3042638529e6c55f1e894f2e2f88614a79339c42288d3ea78f00dc22c93529c1f36dc1098e0ea78b17bc30a53c384f227229e0cb8904f22c3a9dfcae904fa2a429dec0e7058d498e02192628a6b1b0c35d86a30a6a187483450338daa40ca9dcc62324b549ce1d9927527664ee42549272a7773d242228f3a8d93077436453b9a4ea4ecc00c843ca6ff18249bf53b78e06077a9dac6c30d760d949d1c6230d45296e9d18a5aa0631b5c818909c94b74d1c52d53b38d8a15d497a9340966f2cdc17b89e8a4af04bc2639256a7631b5c1c553af8dae175a3eac7d50ba94eb65a882f7143d4eae06d8106a7531f5c84d53a7a6a6182a922c303260e49129d2c235010a092a9d1d347036e06c44d453a181ce11b29cfc233026e0d4419a50b58cd204b485a539d84660d4c12444a18cce04bc26984a0a16b42d434a539b84660d2c1244fe3a1f23f8c8155399a2b6141a218c13d08614dee9bd82c8885f10bc2854ff186d23fc29c4c4db0a3d4dd6493897aa11b16541fa83d09e534e2414393749e4b13cc3504cfb837a42323f6ccfb1e4a1fb41f08f28a72f13c4843508d80f213748465395816e33a2683c3bf1a0d4e4e0ed8246a7234814125538fa2761eca9c6c1030305427e272909e924f249c494833f12c94e1e2d191c68df71bec8154927867a0d044935215a42a4e1c5c0538b836e06b44945389a6ea09ec598538784f62c9a9c2c973131a09f44a8538386960cd230fc2bf0582187c0835367a6ce25ea364c6c9004d4e0613e8922a6ff039c21e537d89de1a82993c357264d4d8e9b18248a6f70d2c7d4537984fe28fa9bbc6c30d8a0d2c996c29b265a0cca9bacb8b04fe2c4a9b9c36305814dc63689150a6df0054011808e8a57063c295536da3fe0eda9b5c3ad009d3f6e36186bb1fb54da658f827b16f14d9e4ad827d1331254e9b4936b12a54d969b39364a6d34db413f827b170d4d9e9b3828726d14db6585828716594d969b28996a6d725d413e8992a6cf2e2413d8b2e98b34d9c62c890f04fa24229b4c27f161d4d9e4fc891d04f6274a9b2c95704fa25da9b1c067011d00860098021011d47fe00691fea6c3022c9ac535f86c603f40bd535d86ca094211cc34b053608e29adc22b048d1b2636586c901be4b3a9acc36304a1461e8c3876ca6af1b5c1c35355867a293a9a9c0dd020d0b5e08782d6a6a309f459251818b464602218c43109794d3e2d1901487ff028c1ff534d94aa168c52f4431897610c4285534b813e013a9a4c6c3048a0ccc9a25347837e06cc0dc89a0a4df49bc8c853458b2e) (ReplayFast.packedGroup 6 0x10c6218850680fb017c03e4ea18a9a3a823f2c7e5239e458aa0bc8cd050a204a970c28516f149561408275129d48260c98270a39f09dc13a8978a2c725641408b10a08f0a747dd435986b2411a88bc08726553e861288067049127c69fe89f09d7f0484066924a8def483c37b874c9d7b1b9431e86609d6f028413845b18b620e9275ac4071f593abe37292d09d5b19249704ea1846e3f22255c59909560f5a6e0c585287936fe917906707a501ae03583f707a51ca63948ea307be3a846df83f31d3d36fe39483df1d4201d46a9c5ad0495354625594169a9f1114755473b8412413c022826e8e531ca41ef83e10e76353c1458ebf185e354a6a7cd4f185e3aba39dceb7185e3542145c28b07e61dfc006800f24120eda394c3e107be1cec394800f1b821104018877f0ace3ab46df828b1d823b246e14dbf888249547648dbe9d5b00c488b4dc18efe370422a8ead1d7a0a2c75a4dc1a2c63afa4e2c5670efd1ca639d83df07c21ca42a289c508aa3adc75f8fa11d5d2716394854507be27146e08eb51d5a3e868e78fa0a4ab3abc2308eb09b83049406987290e7611041ef8bf71b7e14f42a2877f1b82473e0068eb387e60eda4e2c73b08823af406991ce8e531ca439d89c508aa0f841ef8eb31d6a0f541f98eac938b0f841ef87291d66271475b472987be0f843948eb71d7e27161ea83f31d5d10964e284248e531cec06984410e52473e6e1812517ed1ca639d846107be473c3948ebb293a3ac28e7cdc1293a36fa8b1ceb705163aba88bcdc11d763b262f791d88e771cec762c01107491cee7628ec901d601d481c83a318460e9439d8ec29d933b2488b83df21b640e475c4ec987c240e47634ec5a22e0f7c1f08451088e3b1476490db18463aea764cc231d913b166118ec4a22f14fc1d14eb39d7e3acc9448ebca1b7129421e497b825a0cfc0ac415d89a6057229cc539128e0a1c560453985060a144bd41d38192074c2f880d10a721bbc0f792548f471e8c87f45198a32445a3d1d1630e351e3620585ac87df180c1544189877e19ac09890db09461e8c0c4878d07dd468e1a582468c671d7c26f8669025a40ac19f91cf238e3f848d186330c6a1d12a4fc07526b1526e1a59284a92f0dc40878722a8ab113c2268d4aa45b2fcc10a8c0e8667066419951658da604bc269922ca24f025c8e644a38a3e449c251509d867642740969164a8a70c3c9c354258dce4c9a9fec35727df1b9c187838ea70f1bac1c752ff8cee4bfa9a6c35f28a54b4e3679386a59f1bac95252bd81424a7c13781a90b924ad23eac7d520f5381605686012579329e10e8e0498ef188c32f4c738c7e1982634c4a7086d319645e88bb004d20fe41f883b004d06061b181808a5f0354297945498bf09d4a4b4c558b121792628c5830b0e1562625c6c1066530ee96981a8986330c45598b0704f22de2618d3fd27de2b2a381c0331f7e1c0c03d4c1383b650925edc379022a4b3c108c63f05d9083e83485e283d730ec5f98215041e07ac0a88249056e31cc609855f03d6092410781510422312c61885911876526c5f98c51059a078439682bd0e7a032463b822f00124952107d04d03d730ec0f58bdb016e315461d8bf3041e304a62ac1eb17b60dec1bb920518be31cc60993a3006601fe03f873483d731cc1bd8377240a317c2c7839718762fcc03a82450422315460981511896083c2af81e10e5a1cdc0648ca7269a0f6c634802f278e31942fb81eaa69b30ec5f9820f18e6157c0f087310f8e0ddc1ba85a70b5609f4340868f18d205d49a693e9867e2d52653cc3b17e6304c107824518aa31cc2af81e10e621f1c1bd8377240a317c2c793e9194e16aa9f4cc3b17e6304c107824518aa01d4639815106f60ddc9028c5f03ce0dd41ed8c6902ea478c9f441eb81aa07aca2a549d87e60f52a4dcbf304aa30c279dcd75088e3ceaa4cc1b70376246aa4bc2f503d23812a4ac5910b55524e5318b9509be2e42a48c5190a3651faa47c03323b149362b0924d27895236069844b084b17bc212548b8072023a09ec13d01d1522695980ad0af9521e09c81c509e205fa89bc4cd226d521631e84788c33189430c8558a9070dec2e486cc830307040458180a0934d7c824548185663eeaa3fc571076551ce2308c2282830504a395143a2861a4a871d0e3071151f6a368559079612ea81bd1c5006a034481b547b828619f41995479a75a2e2289fc4e5227e427a219c43308f951de214846aa8eb11446025473827a009aa2fc44d28bd51c6219864125e951be31e847c868b03ec31e8344a1cb43941c35439a2420e1a96ac6df287142263729088a1a7050c869452b8dbe13bc29592d4a8db19d433c8558a8d71584224868d278951a601d83a8a657003c995456f8ade19042ac5467807201a4047546588aa0e8aa31c44d18d551861d3846a8a4b1b94292545f88a230023ccc799083d164e289850f00c2164c1e447a984a6309a1e0c3c10f5213a2a2ec6e32305516e3729182a8b30064083505b88b2416a0f9c45903e513a6287850d09d1107e28785110bde107a274c68909d10f06289850f0b1e0f02a2bc441074913ae0a784ea8843143c28880d308411ea67cf87a8a8ab17dc14b54538dc20e3aa28c4df068243327efc1bf1fbd513e1bc863f0d99513631886c505b2079c138522f80e2)) (q (ReplayFast.packedGroup 6 0x139c028887f073e0e8445f851f0f661ed43c48fff0f9a445488988c721a6229c4bd83df29f120361ff88cb03661b4445e84e7028e1a04011839b002a0e7c1d08815011e1fb428f85070f6a434c7ff90ab114d155e1ff88cb036622f4273805110fe16d42d1929c87ff22f4028887f073a0e7c1d08557067e229c869880d117e0ff4467911d07fe2052406c8c7117a139c028887f077e4b9c8014557917a051c011839b002a0e7c2ab88cf101a3c84876808e901b22f40a38023073600541ce840d102a023c03c8cf287fb0e741cf85bf080e0ff22abc05110fe0e741cf911d102a155c45f83ff88120ffa2abc05110fe139c1cf83a12176231c86988a725a61fbc0e5c78f21a901461cd839d00a2155c8d088d10396233c45e866b8b463c7a2abc051234253ec02884818dbe072429484f9072b230c249883886d713bc25a41cb80a24684a1f94fa821b0e6c1cf87ed1179014608681cb00a20e540e1942500aa2152180c2e10411014608681cb072a12fc2ab830109020e741d0932300a22294480836b091623f2028c66b26460d5c40688a3060e0144438480d835e43e47f187b504563ffc126876580ea25ea335d095112e0c1c028886889030c0484a8395035e12fca7b801d0a920e7c1d082cb06e2043c1ab9323090219ac45688b50a26025c87c87b30dea04ac09788b1097a1adc361932707220824904466b897e53dc335849511d119ae096810f06e206bc28980970dea063438d876312f640ac03a935a89030d5c0d788ef117224042898097025a525c3df907b28a6240a180c39529ee0c0404b8840860353dc3359095072a06bc25f848110a620cc41a8669067e04b41ab932329da0c041c7884f10a21ae49c7907a890353dc3359095090204b441a466b8a262102240c4810f7e214c99190f9109d12061b882cb212a06bc2a9801d0a82153c2a4839d07421d943918109022619ac1048853106a211c815848104561b141364803873a0e8423d466b8aa615042a78549073a0e8442384810d724c9a31bcf9d20f5155e08686e106be4d341c881930c6e3e9c84182210602155a31bc14700460054047810d039642549928395097e53dc1cd839f082a3c840d78025003a008c00a839d0742237446988d9115220fc289809720f604b424587bf11ae525c1b5889a872b0e549918820872b00742a481c310060e5441286eb210618dc414934d06be443c0c98fa704420c241044637a12a20447f1822b20e60d5c0c9910e872b070c40181b329ee205c25f85b30daa147c7ee86e729ee205c289839d07424254408836f072a1f04318835729e20e4440681910c6e120440d4395873e0e8433286690cd620a440e86e106be4c4425e41cb821a0e540e588210ffe124442d8818872b04340e1810d00460054047839490b70e6c1d087fd8c5211a225ac39f074212d21cad4f707360e7c3f6885b072a425485388a911be1ff40e588d88ffb147426f8f12872b0e6c1cf87ed0ffa0e542e7932311b2425445490a70b6e237a853c35f04a13c4e19f841506ae3c4a3e9d0a722361f4a67ac815117a008c1cd8015073e13f42778859011e231c03c83bf19e942ae03c897a821b205408690ab0b12015443650ab821a3d5e37190829a0f0e747ab452b85360b020c4c233048d0436467881529ee22fc2d98097117a14ac46581bd0daa341c08688d109b64dc2086d4f7117e0e8428b810d118e229c26181889a0f1b5440a81bd117a16cc04b885909ba4542295c8bd117e233c1cd84130a5623442d18f328a5722f440a8023002a0e7c855852b10b2023c46380791a0d452e278914aa9f7232c24492f3118953e619f91c6a9ef172c1ce839f015a1012a7ac199032205fa979c63d25e5452e09c914a9f1302b47c454f385360842a78c309071d083e29d85470b02083aa77c5a30bad53b61ab8301270d4ade7ca91488bb70cf433485da9bc34adc1644ddb9bb63782a44d48904dd53ae2728a688e3b12cc0a283690e3953a624a89faa9cf125451154e5892a26aaa71c49513355386008800f02ce0512153c2a71595537e1438abca9bb12544db5275a29249d41385399a732142aa6dc2b304a11bee19f86faa9b3189c32f5255a4aa2c1c13b8970a9af180421e54c9a99224eaa6ac6e9210d0bc614d82f0a9a70cf48e354d189be06cc80a54cf8dca1982a66c49520e90c962cd83250485532e253867e89ab136c26a8adc90cb21cc432827d10d55326559827b1519531e9048390854f173c97082871275031617582ef054e0312a5ad4b5050a0a0c487499993320a045c551a38466468aa62c28312e5530e1408b88a96f52dc4e051b78c7e46da99ec6db0cc12db63138568950f0adc1284a53a67a2a1c529834116d92a1e19d8a86a4f705d493d498785060a044c352e192e24b8455942418482171484b54c1925e09ec52254bf86c60b1aa5ec12f174142a637290a8a97708dc12454b989222f12a5bc91d050227e2a5ac907136a0a1c4e054b3885a52c608b946ea95f17f421e53cda79a377aa56c98d295a2b6a785cd6508a23c2aa56c281170152ae1428287156d52a6216846ca94f045c23e54a58d8609b2a51cedb088a3b8aa50cd77089a35c29b4d369130d0eee2bc863d07754f9e9f38b0904f22e02a4ed49d04ee09d44b9549d96120a044a851cf8a16141c8b1c4a508d9) (ReplayFast.packedGroup 6 0x13662228f36888711342218f3c899b133427284d917991cbe0ee81db0cfa0cda386c7e512651bb6a5694ab298a24f2153d2e1130e0a9a352c6d7247d1a7ea5a94b68aaf06f488145538426329a2a7c7590e5d152631f82ee8a8319cc1a99060893f1b043524473a76a179a1fecf491e560f7c68043eb9e063c221d0d3b51d6d0e7e9da85e2873b16fc2f1439b8f261f649e2415d8382022c9f1405186960a6c15f402583ea4b6a011c33f20d900569798014803b0a0c3fc4015803a127c01188f9235e007442d802310c2153c2a485410aa6211c00e8025073600541d088f1020e03c46b884431add008e00e885b10110076979805109120074979870d00a1007600e815d21da008c1ce839e8047008c00a84fb011d0e7e979879100a10e769798051090a057487683fd003a008c00a808f028e452c3c4878b077e0e720aed2f30d3e0142084c46d0a1101460ae810900a20d7c0ae810900a21b8440b801d00460054812808e80a3205c028815d0212007403a84730aae02c41f588f911fa1b4443081b3097e0e7c1d088d70a0e168c86990b7115d155e40b936f003911ce0ae83570211014640b815d00a2221c084801d097e008c00a86ed11ae023c876916f204a23ec47e833906921b3c2d185b5115e471c3e785d282bb154c2a0854f0a92211c0ae880d0aad0576012839b002a0e840ae88fd08e623e427c876111e105762a785490a82154c423815d092a23e20aec86106821b4c2a785490a82154c42381b7003a05742abc49311e1057643080750046005427688d7011e23dc876855702b912d62fb84b48f4f103c20c82c38146101200ec7a70586007438647a789120b0a3d0c6d704fa176200ec01d05851e4624288d4873b0e6c1ce839f1e311e2e47084fb10bd1e2643184fb0f4100761ce839f0d3e0ff4876880909f613b400e848d1056212c42087ff077e01e4681469f8dca202427d84f909da007424688511056214c42585a30f220efc42094f725a220c488e87fe803b009400e8023002a123441f42c3a5e60b0c40845578b4623ea161c2c30aae23f419c84bf08e623e427d86e509da218446b88f70f1204bc47183bf2176400c47d87a721da1c848e1881a8aaf0ce425f839b07421a7c27f84f909e611b443088f911ee03ac0d9812f20d61b641ad810889fb03ac15f42c3901a218427e84bf073a0e7c40c81090aae23f427c84f311f223dc46b82c30db2238c3c5881b01464ed4202455785220d041cd83a10c5211b416080eb05e6155c89092c4903311cc81788f8902f203440848158dce41fa408c8f10aa615042a785490926211a406c1030c52418a404c48d090a21123d0c48511e51e461ce839f1e951e2e27988f7025e12fc03c8fc501d618b48314789a9ee4b441fe88871036447447d47618c46041c7de474f99f21114680473f8e52337a27ec4fd04a11c36246884e89470db4896877521f9127e24484738aa615042a78549092a211a1f5c8fb0e9e206a161c12f03660b0c2a98025003a1504011854f0a920054423883f077e11cc41880510db2147c25187b30d5e1e241f54473877e0dcc88a85b901361e2c83e87a108e6127a161c1b3025e143c1cd83a10916235c310846d01d60b0c0288109110e0c3c88a809b236e1e44a4b889e85870efc0d9812f0db2147c7e287b3058601e43c488af1036444c9da90c3110d1c2e1df90028e1318fc32e4557873e0e848378157115e434c47b4157836204bc0ab45178cce1b4c34944fd8736145c2ab82b11d56155c27e82b107360e846de8cdb1d4a00cc76445578a2e155a37cc7612359155e83184fd108a13f4979848d11e1145e159839b073a3a7a27ec39b074213f47de82b107360e846a78ea489fb0e6c1d082bd056635342238ea4833f067c36642eb8c7e0baa25ac0d5062e0a6439f903a893704dc19744818a22143c213441d83a2157c2c7919d1f7d0e3e373838e86670a6c17582e90d820cca1cac6c10d6e19721b5c6db2615044e1ab9386821b1b043514109a9f60e544688481072a234408488cb021a008c00a86f1011d04261ca88d1021212d4463810d00ea01442ab88cf10fe2054012801d004600548ab84c318c9042608680750aae233c40a805110fe12fc08491571195043640a839511a20434465811306d613f4406436b80a2155c404839b073e1072089c39511a20434465836b118e01442ab8809073e0e840898cd30936335a20ed10d1179044e08688cb021201442ab880919b104261ca88d106d6231c28780510aae2024467887f102a02541b984bf09fa13e442c88c3035e04bc05d870d0e121c2c08487470f3e3ffc462825f02b21074089822b0672229c9ec8898821b155c467881500a221fc08684bf22ae20541ca88d107421be4463851710191be640a88110932014443f8557119e205425f907b0f661d1c12f822b0a3a0e5446888bd0a061be488c88a690230e5446884ff101b22f403c88588aaf53ec2ab839511a20ff467a88be8aaf04341ca88d1102a008c00a808f06d2155c46184ff100718b43544557872a2344028887f07360e84a06862302ea491c8e4886d04ee41121ffc17708d90e56a7d83ff10b2155c27d83948aaf22f41ff885929aa233c2d183ff10b2452c46384cf1a0d0426084880287ff0e741ff880d1022155c7cb88ce9023232c0d986d1117a)))) (q (q (q (ReplayFast.packedGroup 6 0x220633886a290ff1b3c2d1915490f71b1435d865a90ef116482a487583a2480a439c4ed0a5206448ad487189b653ba0c1c369030521b62fe845b20a115d62b981d90ac619447d985f90b361562107c5752855005600a820e90d300548a64865802a3702431c0151d41218600a8c508c33005430c485f802a51f242ec01528d915be00a856e828300540a04135802a04d242dc01526bd0e1600a838490b30054a1e4857802a510a42ac01521ad214e00a94488d9300543644535802a14d2428c0152489213e00a933e909700549374847802a497a422c01524f1210600a913c907f00548d94839802a46f241ac015232120ce00a8fd690630054821482f802a4342415c01520d120a600a8fc88d5700543554827802a4072412c0151ff9208e00a8f98904300547cd4027802a009a2acc0150ab1207e30284a7087d14c63448530903b099c125481b806a20662f891d8902f07740ec830505d5204e31e9236833f06740cf41d78a7e075a0f7c6d303dd136622684d88e17133c38548118da6534a3d0c5b50f410c4e1898864901f0d4c880480d86824592405c54728e1201e3388f24900b019c9a445d78c82175a400c30529e51ffe37394f08ff7181463447f1a4c248b23d2c0330f491f960df94988fa706eca1b46d98db24efa3a2c01504a6002c83b47438aea49ca390c33f21691a560d9906a83af151c8a2410b83ae042a31ac1ad213d175e2a392f68aaf18e497e449b8aa6366c10b8daa88470ae440443f19d521ca466d434f8daa155a18dc31105810c662a1854b0b150c4e005827504f2233216ac6df220d0b4e0179408859f1ba47e841cfa2c2147a0a9c313071d002e00581d903b64a7c167800b039e054c2eb8414859f0c6424d800b05aa07740ec81db25da472c7f7826b100a1b142d786bb0d86208c048819b0326456419b92f10daa204c0df880f1016143431a82d306ca209c167836310010b3e33481bf06e2143409690f909be1ecc7ef875f0dea0b3c18f42d386e207740ec81db1d3a38cc1698e1685ab0b5424d800b03b2076c8e5826b0d76064c18d917110d50c6e188931c85ab0c64286849b0016073c0ec81db069e0c6c1f88691239609ac36285af0122456416a889c87e3002c24d8319069e0c6c14381dd03b6391c18b8e288637076c34a85d710e60c6c04b81d9239616bc1f882f304450fc621187750f1e0fc21a7c00b06320d3c0ee81d903b6472c7f7826b0d864ca445b4695839e07640ed8fef11d50d3e0e781dd050e18d4847869111560d3c47284c7098a217482988ec8d230a1c865463583b60c6e19c82488633054c00581cf11ce126c43785d711fe16cc28981dd03b2076c97691cb04d6207c36286bb0d8602440cd819322b20cdc45088b305aa4bc446442d586e207740ec81db050e1b5c0dd8e471c523824169c31906360b4c16a90108baf07640ed8fee8937002c0ec81db1fde002c0ed81d904d6064c8ca800b03b24bb424d8823119a0a047fc449b80164bb424d8283282d126e0ec8ff8881b137c8474331887e11aa14ac1bf0bad0a4e2d98247836e0bec35241ef867a507a0e7c0ad0b96304a0a9c00b25da472c0ec914903b63fbc13581930d7646a2062c3bf0fa5002e40488810672002c0e7802103de222c374840d06ca22541a58877002a19a4406887b0da6002c0a9885703620db400d85430aa207642a5933b1f5a179c03a88830d8a16bc87f85130e363ffc3af872b0ede46b41c382f305a2031443a41ef83de0d9444a41ef839e054c42b880d10f60d2c43b933b00ea43fc39087e48043054c01041cf82a6215c00584bf09ba222c8df802180424cea0a9c3631011002e005815310ae205c0a98857048e002c1b481dd058e20bc08184911109054e005833110ee091c406887b111e1b5c0ee81b1025a0cec1b282c7058203ac17983870eea1c7c0a9400b912a203443d849b10ae0d040d8824703ba206c96187750e3e002c16380eb039e21dc1a7888909a6055a0e7c80d10f60d040d8812d02a7054c03a93928017225424d88571036091c447834b10ee1fc4417800b060a21d2005c80d10f606c4961876d0ebe40ac8d68669025a1dbc3e687750e3e1dc43ab83410dae1fec0e78293052a043c34880ef0ffe056434a8fe100ba4a2c3a287430c6a002c0f782d88d23203443d81b125861dd438f86908fe3203443d81b125861dd438f81dd058a03ac348c7ff20dd126e12381dd09360bcc9b9449b912a126c43b8669101a21ec19e8247111e1b5c0ee836310220b1c081882f110a06dc3f0876f0f9a1a542708880848f203443d8623112a091c1a0833d10ae126c43b4247911e188c44a860d101a21ec36b81db1032215c24d836310ee204433486910fe21ddc40d87e10376201c04582469037203443d81dd03b20bcc41782f705d621d240cc88f0c462254306880d10f61b5c0d8881b111204bc26986671031206e406887b0362223c31188950c1a1b5c1a78877025a19a43ff88199032450a24dc1dd03b60d4424d481980ea4cea40bc6f1111520462d18880901b0d5c404c1db04911ffe27388808fcb06cc26f87bf21ed1cbe1a582c0869f050c397433183ba076c1a783308fb3072480647cf9db6111c6ab4791835a137c09393028f1700548244359861a0d623c4c069218d1d86a2a8d448eb3005433b867b2891) (ReplayFast.packedGroup 6 0x20aa608cbf3042630428dbc2a30ab146ce8f38fbea3570b1400883eea353079c102890197e6240220ec39708393ab630c8c22916722cc7564e1f8426387a8c1d18308b651ba8d3c1351875467626184dd1465458626d9160a32f43b42834b4195820be45a050d1a1a227da54fc9bf157a0bdc54f4a9b956e0bdc54d510da21a2af28c8cae11386122c575517d91ee041a8b8c1e904c1459657184d1146939668cb8e58a2c3139c51a43ff8a0e0ffc2804a818cb20ae495646fd805e1bf2260c4c11501456647b80e108d945562cf8864a2a3219442985f90cb9453618288170cb71b8c00a91b90bc6196c2dd88b6a2972b242448ac4a28b18a461151439336125451a513d9d5a19262be914e85e3047432482f0935b23144d6512d8c7a047a88dd1b9246d11ce36e84729ba7157c6e95119834216a41385115a30a26fa889c1a120e544460298920a21f167c2ac4da3843608546d1510d936a122c55c442f885e141a586caad0cd22baa583cb0d23562c1a883c0690809440e2b9899ea20317e4300846ca1ff1b9484550f78bfa3702878c267044523e636286bb0cb919162b886448cef0ddc36688f90ced435e15c846e9f5703fc0134fa39f463eaa86ac8590cb1434e19384af29c1434624489f2a19712345e250b5904206a2855c6dd0bc54286613909f9f76429283fc1e706062fcc4cf439f8dba0e7a83bc195034a03025e5c703179541b60cb83b88d3b41ac5d181448d331a6434e506b817e02f40d4506986f609b4137804512e5418e0228208a0b322dc04150558db6261a49ac935120d414e2e0825300160dec37188590d9941265158fe3154d24d617b8934a08b123456f504393861254575502985ee2a8a4b9c9010411257648682f712b925864b9891505ee258233bc6770ab1409615e93a6a03b27c45be848b16fd120e2418491090e2e12676c1b9121d10ae30580e10856047a675c67b0ab1339e6768ce707b633aa80bc85d2635404607090508d3b1a7436650099702284417b8b4c9deb11442278f429abf083c1db46479abe3be42258ef48c87191c3218558a007094c00585c90b8a18640414ffd8b321b327f9c8b705893f5e32686530d993f4e47b82c49f974cbc1384fc78d8a1aec7e34fc9901220947a54fc78b8a231a7d9c6bf0d96178a7d2c82124ed3e7695691c89f373d2c360933c9f3320240cd819310ae05ea180c57b06013e5e41f80c09f17079c5f981a91046267a7a5c6231e7b1b6c3514f378336064c0bf4f258d821adc32d4f1382de05940d44f098bf2180c1634f03a25e4bfa764c37b04ce15cc413c859104d1b8637094c69d530c0c6134ea581b6009a750d24f23893a7611d859e9c671ae436285e6810300c438b8705010138a606f811e8d1b1a3c3468f729c2f255c13a89769c1315849464e059f9614c203ec03300f9370631e92f49b7b18644754d9b850609e45894d71908a179a441c4950912231450c401b8032006c00b8581110535be2468bc6896712cc0cf4c5f90ba12ea4eec32d04851d661bb87590d9927464fb89dd137e317c4e84b2b891a12545958b4f15be317c5c2451580be14526a7c2ab04a104fe09f813b004d341e22d8c229a0717946d480c299f3102c7d64cf58dc616248414cdf814e027420b4cdba2aa4284814423f847e04fc8784cd784363a5a653c475094e12a4366819727fd31ee0248045035115de2bb94892565212e181884a98d302fc41948a188c240e20cbc197114115d60cb8574841f065c1074c65832e535a61dc19718750fbe0cb83ee98bb065c95e4c51832e520a5edc19717b5304e0cb92aa9747065c9984601832e18022fcc1970bf12b560cb942c933f065c7c54987832e513a499c197234d180e0cb86029067065c41940e1832e0382481c197222109a60cb82689203065c82c46ab832e1aaa47ec197202d209e0cb882691f7065c7d948f9832e3f4a47bc1971f491b360cb86cc8353065c0d448f383620ceca1c906e91e3065c30092a2890727dc24189f291df23bc4788ad909162b52478c49127ad23be4dc89bb090626fa475c8590cb923560cb88a1076d1c0e8be88d48d7b0d047ef451b829a1c0a28acfc3006647920d3c5470a7e162a0cbc1a70a2a065c28d86bd11d6524463d8da9249123b622380f691d71af4a488c5c91d3088491a48e7805e087492644c58ae6162a14cc4c5146508b6116829891cb15849e548e385ee2d12470c48d1731237e6d4865891bb2b342628ac691b340245008491171d235e9298a0291ab234c53684c514cd234e26384df1745234636291c8919f0e941d1800d1f8d232e26d87f89193172c28d837b1c09171e36286bb0b8e170c463c8b70cb9231691c899f067a2682461c2b9290122fe4188868917b123c2498a049173136c7ef48b78c4e186c2ac478b86c61e2a45ac27b05022a42459d2b3229d17663b987d10d9e16d42ec48b18c1a0b12457c4db211d22b631e865c915707641138655044522a60de80ba914f168c9d74753878e3e7c3a948a586ca2022451c5b50d4922860259270913f01e47f9489d828619f41a593089137136c81348999e220f6c78b489787ae166435348958c7e0daa447c0ab004d222e0468087104122260979029110f4afc9624885a56610042be407f816e00bc03f94068003000400380f6910716143ac885d0289)) (q (ReplayFast.packedGroup 6 0x102e6e3821b1c9d0f8e07181a882b7102c0458b410dc616042c2815b06f6170483890910bce17ec95a855120a5056e2a9840b221a02fc5a085dd16561b8c67c8da90b0a16040458015259e2a7c1f1880902b610c432586771e0607ac47d8a9910ba141c1f54431901236a4371865d072a1e0c31e863910ca452c11d8f0307d610c415482c082b7296c6d485850b0201d42d690050ef248ec781904302b607ac47d415b8da21b8c32e91db0c7a450c8a591610a3e3c343da91cf1ffe03ac0ad848914610f8e2a98b2b002a4b3c1f1886710d60bdc41643e3802a4b3c5a0840b01161b8c67c8b2b221a177405f855307c609148278783057a18a47d991431c7623ba3c1c6e30cba0e548aa43e38b0a160403a83bd0ef2410c1f188fb057a3eca1f1ca9f0da2296c371865d0c7a452c8b0851f0f6a1e0c1f149ad85f623144d645539682102c04586e319f244342ee80bf002a413c2a98da90fe237648a1c5810dc651fc91988d50c7a006c0cf510d8dc633e45a0840b1b52161400a8e330bce16ec32e8f1b263e4ecc2fe93faa093179c2dd88c696572d04827840b1b52022c00a92cf1b3a2cac124904904763c0c7674b2b8dc62d04205808b002a4b3c19c904f16562b24559849522f23f7a595d143221a2bac4df8b2b092618f49808ad8a21b125426e8fdf13692cae8868b2b11722742824c809118d3ea68248acc8f1b28144f28a091fc6268a205c0c3002a4b3c3c68b4126764f942ef907722a242442c2840b04a215341a59173228a1dfc1d380111f5145ce827824b0b361b3431e947f1bb2154c54f8b2b23091e3600a8b4101864cec9f285df20ee45443c69091846e42423c6c2511682161406185df27ca41dc00a834b0f1a45143bf83a723551e365a0904f01864cec00a93e50bbe41dc8a8824b0b361e346ce86cd0c7a452a54dca9b1371231e2c086e3118d443e4f682f513b1439645e89fe93b70bec17a89daa1a31b8c32e5059a9ba2b223c6ced90f1a4b32463c865118d3c0e82c8f029683005488d49eb968227ea4d6c2fb135a27aa814d02913854166a00834106762ac2781ca39280a28a2444c4e309ce2eea426c13b105d12ee0d884238da6439200ac311002a108c681442f8d522204281442386ca005621784230b0a193c00a808b0dc6092425d837b0b8241c488c82371f9a414c2fd8551803641aa25dc8091b52161404284bb0bba20ac78193448977202437187592422166c0f586cc885f43b42a8842f109a015c437442f884600541229091209e1b8c67c8da90b0a1954042808b21da154486885dd266644bc41586c305e60c3c15b82ab108a106c217846f09764164934901d09ce20dc55e888915c5434604586e321da179c05e80bf056e36a42c286550b021b8c7d988fd10ba141c2378b071f7a2b645dd8a711722139c41b4b8593ee12345c250cf9352123453c5059917a2e42470c8e114093c260a88f0888471b8c8dc85e30cb216ec2de8422802b094482c85850dc64cec00a8cf921da15441b1907727ca23f442e87790a0e23f42c2865526761b8c15b824b0b36214c300846b07461fb47de8b90a0b34cec3c54baf891a2eba80ec9a9092629c27d9c0751f6636a40a84e85904211f271dc089010a2084835934b08f603944174e0d9056443a28ac3df0a292a060dc89ec8aa30c442a88a811a07202446c4c6590120e1432a906095030d942a848d986ca188c1cf88c1870a418241bcda31c1a084c6da480b94620d0457045d78a3a45cc91c4551a326202c40483630672175c2a180130efe15542a881d90a3a0bcc15b82b90696236470787f10bba23f433f8a8108de49147ef883709222302540c50b094e11b246cc4951059202e8c9880b0f162a0492288d89503175c2ee864f0b0a1b8c00a880b08160dec8489071238e446447e85ad0bf6491c42e800d0036465c3bf906b0fd923662eb878b10161774371864f002a161433b88d91f42092412882431b52166c0f588fc91b3177432785850caa1b8c00a840b0a3a0bcc19c82b71fbe236403a80bf017a36a40a888fd10ba465c2378a81160f03846324a81a5ea3ef480e48d98c9e1614371801520ee092c47e85ad064a166c42e800f002e214c8cb877f2466492488087ed11b126b619d89ac94bf086c6fe485b89b6137452f480ba6860d8c42d4805864a092a3c5c6e320b2178a2ebd23f0bae150c98f80c31f623c6a2ebd193247e4934405878b0bca030c28e9347010a4ccc2c2882b0b821b0c2d7864f1a0644bc0638a810bae11f49cc90cf24ce1824935870326e220145838e3b04ae3a12540d47f1e35220e28e849521a1202e061808b225e031c91f82f3249a1b0c540880b03b64c7c9c1942f1105202e06185c10b7a16ec36186c51a06022c897837d10a6493c97a85d7101618249338703100a4e0c24a88c51fbd2a0636286e315024162927c883069644a492291971e5d493637185e6a4934bd4a1781a30c01491e24484951401220e1be924511063f7a922c49522f148fe3718cf8a47345e42489492a46b0a448d650c5a18a48ca324c64925950a7e14f882aa45b0e1447e52098dc600526cec5531b5608546ce45538436154a901c06f07a5479663d82068847108c45b51c78bba512c88c847e95032a0440451bf81fa040401350598b7616f482c4c1197e6085c60851bd8bfe) (ReplayFast.packedGroup 6 0x842824c01500422d7443188c696bb27441c9801516ba4cec4e89049080e4cf4a3f8ed4a67b101c2ee85810b0a1ba400a80210c7a37048da85fd10a6497c985933d10ba14a40ca88faa4bf18f4a1792dd0346497a99ec3b72616003400b84a509e2023c966533b93a21ba47e89049080e0e4c2c0801516ba3b541d983b70c7a21cc00b91ff07a64b32824c9d10dd20054010904896bb393c728456f94c62dc419d8b5c82b719142ac856f02b54cce00a8021227e41ca998c23b2705444e11d855893a30054010920913a2079c8de8bf30bba43dc97e864b0e760924159821122264c5290bc01126f5381e16092170591085e10f82171c0d4c9624d9044a37b161400a802124121b8ca208e330bce413c98a91bd0cb943de371801500420e5432e898710ca4c941024fad802a008490486e30bce3eb487b882a93a3005401088c710c64ff4371849b208a18f4965865d0c52274456c849513714ca64da827b135d1aae07e86aaa64b08dc39d531b8b8221a2988c56528d138162af8e0503c54c2e1d98a931b81479e8f381e2a59f00649675029824a357261dc06b24060f4c00b8c3a93d718a41d1454f85fe153c0f149e193d6278481440af88da443c05788f0a613166c33f530792024792980c10305910bbe2be82eea5fb076c95e88b6a5ef00542084cf98d8218e467c506d8ae241b297ac5fb09354bce20192f1815642b26cecdb3043a394a24dc49b043e367293bd3951ca515e631e930085df4b2c1d992770af20bba973c5cb25cd4bb61ca8986a5cf02b41395115a212156223ac46d08de11d49cc50418252410239dc5730e75411688a849520894b868bc908ea5b7005c00c93f7032d4b3e00b814518f54b0e98a904ea57b165c2cd88faa56f3d2c360836a8c2f037c154461191ee4bea299c6170a661842957c75b05fd4aae0db93b09f5704147d552a398f642b293ccf95256a50ba939d0a508f73ed47ca847908f615ec95a52718aca502a260c4cd09ae1302937c3fd08a2436a5c1c623281e15425b4c6530bf249ba5b1c5a329f129b65b18b7b067629b2528cb6914a22e0c19f8b5682f705ec1dc44bb868212ea5b4ca5106820cec5b44d2b888a11446954deb9bd60f7c6fa526f8cfe3f5a935cadd156e22bc56c417b8f76083a0b8c19902f5059e0b881670351499e24a8274a4c3533413a524f88de493c236525385e615244ed416d8c5211ba0b1c16d02c606a213ad3db24a6274c13a89f887c7009c06fc0df07c5497e42e86cca4ab400c75b4c738dca31ca4ddc493090a26ea929c2832785436e65d8d7507be35aa583d2890a9a436a259c4b3160d493e254843ea49b3ff41eb51ab89e246ba732d1ab1cc949262ca859911f9458e8b1846ea48b4c642fc4ffd8b2a3ff2628c43528dd10e62528438838307048b6426998a20b7c134523f930e25ca91dc0db27413a262cd85971fad39ee66a8e7b07be3a2291cc34b27214866552827d1511473e5b690d4a1d31abc87451cb8dca19628bbc50b22ee141a4f0c2fb05ea27828d5d1ab1cdd452e99983d507a619e47eb5143a56e459a512d14b22860a0c51251c7a66612ac36651ab87be333a814d02913d50ca61949219055144fe11b913ea1cb18fc41a4a178a8a14f42c548e1a48e238245ec8bd21ca12545c844838882120c47782832356285c50f51ab890e52e28cbc48f0926287c4df828313ed295e1428a56a3274f9c9e85185880a48bca3d9204a297452c52e4a9b95362b028b9c4df13492cee4d9833d13852a6e13e8a9493b72a6c4ed8b3b05f227c24e8c48f092627428aacaa9156e0cf456e5025956e2b741a08a2e95334eac812401b80362a62189d091062529d65d2828316ed295e141897694a3294453a833d14ad1d86a2a876108a23a4a8a9c83104e1454617182c4a29b4574420514b944a09d45225143944a09e451f514189be288a89fc2010ab1443e237846d09da10fa3c5c01500421e2a634c2b904a105ee0c8817a8eb31b8c3ac471d817a31a22ecc2870bb10c9e193871c9f4b4c7c7d2510d8abe5252469c4dd11a521fe267887e90d3472c43448638a7a218a876c6d728293bd62738ef483af15340eb4839a12220e2414d091105108fe052823ea1234bb40105071894a115429e83d7003e14fc21e490183ce2402251c4d3094540160d6913e8e3b039438e4c5d86f63172609c37b18253f3e00a92ae852b16cc14a4fa9850e508a75ac6e91d693c3619f91529deb0cfc8a04835a60e20d229ac8090a6922262eb888914e1393e92a94c89c77040c8634e0d9dea528267cc015004238325a5d49d16962ada40dce711c8a36b440d8d3e969724f413d8a8e96833ea45644015a1da005200dcfcf221d005600a801b023204545a08817105d2d06953801b802a006c595c3050421238e5bd84df14a90a7e17693071045006e14f88e3002a0de431f808b017a02140ee8089104602fc0d480e3105e453437185dd00361b32471c015229a0a7c00a863f0dc607741bc85dd0d9a180c429859b0495090e125832304850a7e37181dd002a17942f38585053d229610d8dce8647092c191825090ab4c1c42a486b897a115462f48679b5208a20adc60108f9005600a815b105b16247ce478391122a142708a708ef3238c502455385ee2d2a0adc15b114a23640ad455186ca3d2a218c3530485))) (q (q (ReplayFast.packedGroup 6 0x432e8658a1e886b10d428454078096047aa02c63d24b5500e8d689e89877180c61d86cca2c7458c9175401824a436a9a8d35117714fde35d86c30d45368610a8da0a7d719cc36f86a2a7cf083c1dc53e58436376a90cc28314a9277696c8e6c833f4864557406d80da067c2cd89dca6a34d445bf4347868e0aa299bc1d9009a009a990d33726414f86054935ea7bb3cc48ef8f1aa7b7398c8ef8e6ca18b431478d53d98c524dea901c4ad24054d061ef8f2684e7429413992e726814f5e68b8dfd1ef614547b253d1905e4a9a935c1a901be0ca24bec82f01811f963f2897c92ef1f9493581b512ed4f2e5748ac90b462baa9e1c93b128a168c4a3533b89a6137c5714877835a21da998c23b049149ae3f2897d13ed093611e824c885b007c2168e84a41307d48a44ced808607c24bec1bd19d9098613087eb12f909b6839906304d93c1678289a09b3b3674452c21f1149458668980b71d152a16480820a94ff27b45038287122115fe35c857e91a745849048a388e07234c3818a69150a133c53f520989ba2baa8aad11713a12cf6a018b3c969f2b0c8aa926a92df0bdc5a748d391a625ba194c06d0651439618290e4a2a742448a94feb8daa3faa7c5c04527853b2633d93308383022c0e04c51822e31422a5c54b2411218e84888629d4b077475248ff8042005447f48cd8042005446648db8042005446d48f58042005447a442b834210aa319c6d10c651a7605f869c94df0764764489783b23e2a265c069112d128e0d884a2898329bc26084ca82ff06640d0933a826705fc0998139087d21ae0dc886aa78b1d149bac83104dd4cd68ae81ff0d8a215213fc27f12c928762618a1c9c3f136444446438c86214211fc2a9047e082a5e6ce1f1bd925be99a8bcc92634dd4493896f067624c26fdca2313560d044fc4d2b9a5637ec2238d30a67f0e9c99f53799f723a0a4ccc28726f1223e7ca8f89111d14e629c899915d94f0e1328202a71f07dc9c753bf83ee210225ec141097911d623a850aa75f316424992148c1f17c430781e0a7571b7c8454ba5974a2dda9d3c02f00b14d9e95d8c26a68b08842624f299e524d9a95dd067257502a6a1480a9015a0ed295dd3450afa14ec95d4e139b76084c70953a1832614a25e6cba709a22f328bac0bd22e94e5666b8e029a0302dc68053938e8a09aa9c7c26710814e1e9a292b2a34f04048d34437886e3ef29b9c28716e14dc637290d4a6df07249f146ad8d5a17aa9b5d1491d6e104a9afd067245e3e22754cea9044d05860b0930a87c7079c5f981db04ca07dc11a83e2a6b7021c04680268d57079c5f986aaa6973aa495948e3a14a3ed4613485b90b6238a5d2cb1d04fa2e929a4ca531e0614e41428926a68b419c2be8829283609aa99fc4ff03054b5e2da85b31629467696b8e86a19f1d1413749a7a19e125424489a6911f4acc10193dd008a10123e0c5b50f81029e053888ea2cb47542994847908e104a67cd19d22c915fe35d857e893f1ae424f416ba4ba33e207ac5b501e905860b5816103514cf66ee82131c314cee0398820a66715843078fbe92d723cc4b544d989b213942718acc89b328e42708a2a8887110c26c5253a4a64ec27a1cb7f14e20d045dd44d989b23d0a25bc139096d132e54284cb14fd22264449492a6170034a2c53099bc6084c70e525f81ca4faa929c7d70ba946f635b8528a22b4b9c7ca8f88a2272ddc9f08a6882cf059c2855107802a43de1ce85e4897b217425e439d873a1042824ca2900f224e27d6c341211d3b5e2eb94eb174d1c0605b87009207240c8898ed69f4f20943514ee1832e06a446a80a7004d14d636e85350bcd3b5e481911487770eec3304e4f802a393a67cc3f703511de63bc8b7693af275c17d82f91665275e4f182f513ad30ee1959308970b18ec67c4935926a24e2055c11b01552d76031910693a305d486340ab81564daa441c93912420d044a3433186623b8243bc1af123521ae0de81b312090a6626f8298809f088c027480391062e12027c04f22351cfe158825088eb11b423b847489f30aa48f694a6872713e440143319dba0f6c76b42179746023a057cee11dba0f84672404f866216042c289d10dd2013c0f38bf3237a177487b864b0aea17e439d82490566084498a81a12665013e43589d10dd200541c9804f015e14a40c881930a92494c7d3801b281a278410b84e11cd6124c1e7d329120d02be057804f13a20e4c435873f236a18fc1e7473f815e013c43589d1002a008439f837905d617fc42992bd24411cfe1c983cf93b6085c4dd40af809e27442c085850dd20054010863d236a3eb4463861b0bba101c291925f261637040f58ca6809f27442c085850dd200540108dbd0a9a3ad42bc947f015e14a40c781910326013c314816d08d203740828027087e0f3c62f40af93a21ba42c2858110d60e4c00a80211b7a218c2bc854d09da18a48ed85bb0bce148c75a80af10ee46d431f947f1fa2110461d801b1e3e33e411e90c707fa376c12882b1005e476440c85ef0e7d21ae5ae833193a240e46d485850efe092c01d80110b021ba400a80211b7a15342dd8eb50b3a166c4c39049267614a40c7819510d64af4198533ba8e64dea824c63d1b82116c8da4b5d8b0216144e886e92092079c8de8bf30bba43dc2ba85f90e762d7499981a12442) (ReplayFast.packedGroup 6 0x86c3b1805901720632343c12705563bda0e8c03107b637f40e88dde89ef13fc27b937e83a330bc0188d2d07be332c0e8855b21be11546fc8c2b0fba380a0e8c3df1f62332a018c0310d0e34241f08f65268251cc32f40318d0e2a1c3438d0926820f847b28d811bda157c78c8f6308aa00c409294731ece11443d8884317ee1cd400480070e2e074400282ab029a3c4278cc5b108c23d9c75cd2270f6107466f681d11b023ae406891048d37148434d850a8d0f1a1c7934eeb80021bf2473c68b0a65036606c9417243d1a1e3438d811bda437c22e8f6308c63d942338f6708821a2401788e71dd60adc78881e523aa51aa343c6871bd9205e37e80071d411a1e09291c11ece437c22087b10fb61cd43998f630e2e1f0c22a80051eca139c29944b38d0e52320cec19d09651b1e3118ff88c83205c7cd43018d8e0c02216c011085915562aa86408e3b237438e483391ba20ca4bbc6df202d1f964bb851d0fc921de0d988768653038c194442b872e3c62101c2090a8e076429d93750405068e0d1842a8c671434319423f802e08fa754cea904510eee91983ba9207202448144b3831e12ca4d6c37d13593ece46e8fb2a17342449e2460f8ac2183a320c5470c81418e0ed913e86ab050c33e9382830b19cc27f83550309412e0e484ed284d405e338937c9ff30c441b288949fe3022c9144fe7916e4af41244f9b8c7e212a766c63b0cc1378626f8765a1f23f8c3da822b1ffe1d941254051860601426ccc8d10b120c4491b4d978b7e103a6c6c1ad035e06c44874d839716137c52e4d7ba0ce08ac84e4d77814220e26a5cd4b0dae1b4c5d44d4b96f21b3c5bd443184a210c41254d31858a37848f6443da3ee12942a6806b087a49fc0704d0398ee35da661c3e90829217e7f3885e98ef35ec6a58d9918ee330c698807f1b060a2c6c64c779aee00e46eb8d9698cb0eaca424a1d83ce2fcc8ff804500923c4a320c641202d0bb60d082ed20c509ce85292e7284209ca174c6892219046608c82e891af235c26d8a1c94db05d43544a6794ba266449448dfa41648349b448dd83d6237435f86c711bd298615d8c3691bb1f8c0f544c389862bac2678ac88987130c46e4a4f81be185c7f882e3174529068d3917c934340ac30a499789c24b4a495c2f91341081636086b912020812384c6e706121c223f3ca57132d15be82587e68a6b14d4495833b0ade27b2495c9e50adf15bc24a91128adf0ce4766856f14d914d64d18ff91d9a29b429a892b0fb2444c3d0c495134514d652a853514824fd414387a11d9a29b419c8c65256d1e867668a6d0c460ce4a0684cb0f4231da520cecd14da0ce468147a1897e472c17987f9222514d67668a6d067214d43d048c19012188c46047a186723b3453687a127e6188c188889591523e6a3d0ca551d9a29b43d082f305ea22523d0ca5527ea293c7668a6d06721f4c9208a610db6188c3b987d10eea1dac3d08a410802503444083bd097e42c45334c658162319485c841898cb3b34536833918c942e67668a6d0672268c2b7c493072615ba217c6230db610ba7fcc4930add225644a91e89d9b3b349aa8a549d9b0d049f44ecba172470a760d46108d13aee1bd8ff90152180423d4645a08a19143304eb19cb215cc24d4eab8442506a726c11d26cd37162b0802f043a078a671cecb1d623b047558e4d2426338c6e2828b1d7601fc76652139b523aaa7d3c4a5245d1dee3bd80048c5b19a419f94d082e311f4404888b02e110de0a88c7686d30da491485670c5a10da1b4c3691f4e0942855d3f72155418613282489f4f0da4a0990de82a305441b486231153202436d85830b0e3e9a05dc0bb115225da7f8c02703f60aa20a8c62302a1132e35c810c82a348a41b494130116132c0a886f106c2106473386a78dda19be249869e899740e46d48565267d10de04683a8882308dc8344151802a1bc40a8841106d214d20c1d2dd086d05461b482512852060c27f90390b7e0da403a8151099623ec83044cba852060c27f903900ea05440b78165010e16fc1b488090ce619bc25584cb03521014445906c899702b490941838b7e1b747f8836910121aa435381830ac6209426585711e6e1012a14c6dd06d22024a1483850d4d50a60ba9228a84705bc0b291e5009d50461c29410a83f014c49d51e78abe479aa0dc56509892e5e288850f172d3c963508f250cde19b4430541781ae41aa792cf250d415056220905108853fe68a494449b4336847fc53b7a99e536442c512d930e44b29d4c1750c2133ce78f8f1907be33ca97bc63d0d9a056c34b45278a4e14a43748412859f103c1678412881f4bdc20748a78b66229a356c6bb0d5912c61eb84b128dd08c62c88230a67709f49d487a08faf09f43d087d721252a065408b77036e2812540c1bf15014b7e00a94789d6715847714adf848a381a370c9ed0c3312345b9407b80664edc03d44c786be1b8214cc299146a2bac56f842926750a6614c84df098e2b842148ae6853328c451c842905310e7600a86190bca1b8c1ce4619802a186449f80210dd2178c2de85bb116e516a30cc0150dc6178c2dd854b2372008424286590c3224f2439c5711d65202e276842910e614a436092de85c3202c55c420585c208120aac1af00f20552180cc7b0601502e00a8c31280209d2a04c4290e05)) (q (ReplayFast.packedGroup 6 0x30dc1568c3503d617c4a47844d185e310a1bcc37905e6476a1bcc2f317e60ddc1bc837518221a6c09489b1136a188c1668b3b186a0acc61c469b85e64872331c5732585185674880b71a31140e02a80571221111e00a89c084b71a2c12d439d873a2512212c4510c290c5e1ef8fc084b70c5c12d92948733034c21242dd9ec23dcc1ef8d12842f00bc0168d2883db0c142a441d1874e0b220bbc06507c205dc0e894731ea90746018806502ee0f8414594731ed505de03283e100620b7410b81d103da0a2c7b5908508c641c46f98f690bde11147e1872d0e661e4c3e18f8302ee3c520f6c03107c20b7410b81d11eaa421423190711bce3d442228fc30bde0f847aa872d0e661e4c3e18f831e1e05de0bb82b10e5207b433188e4842f085c1f0803108a20494223828b1eaa3d4425284550732379a223c3e100623dac7b484a508aa37cc1ccd37f17ee034439442dd9ee20a2c7ad42178896034c018812517ee37cc1458de683a336241458d7880cb019468740f3a0e211541d4800f00222c1a05cc55f23fa1e6a032c03105163412018c03107be001c67e80b903a2157c2c78065185e3302032c06528e63472032c7b1244e1cb439a8d151f3e1c5c22a8fb700120344670937f09320f241f488cf1a09001e003802903a20e6401b8d7300ca3d1c0798f070abe3efc34587330f86114429940f3800e00a40e8855f00620e6401b8d731f7e1cd438b80651e8e31c463683db0672091473689dd1c6e407c12b84511f6e04940028ebf019e3bac0d78eca80cb0e644ee80310b1e07442af80b907323cc4003800d002200a401b8d731f7e111c39a871700ca00c40e880b90732001c01b8f31002200a400682dd1ae6157c7df87350e2e163c2238217024a03cc0a385030a161a048f385cf0831140e6b98fbf0e6a1c5c10b812501e6051c34d8c2d295e148c0f58ca71e39111e3968f9f03d600240698f3908ae52bc24c84a707920fa420785211abe3c7216ec089000d085e22081252495019679c812511d9001e1cc80651e8e3cc40f580b9000e085c6b9846501b2041a10bc00703a2157c0188399005e3efc39887c70e6a1bfc39680651e8e3cc405c82dd0abe00bc7df87310f8e1cd438b872d1f3e049492580d31e72115c10b80b113ba3baa16ecf9f00620e640328f471e6207ac05c81d10abe110409284471e72085c05880bf017a498c4ee80e11c364e9c0ec803f105d085e0f5808f243e016c61685030a46085c23b8f1c800f07442af8399005e3efc0328f31017205d46b98e6d1e8e1cd438b82dd0882051c37f821b024a111ca0e8f39000e032c9d394af0162123c27884191e3a26fc67a8ea885bb051c42140658732074437e8d7308a201940a390230e6a1c5c421406583a20e6437e8d7308a2157c3d887350e2e019405889dd03570494775406580620e6437e8d7303a202e479884511ae6300c3d8872d0e7a023c02d80671c6e08c418a901f00c6019439887c70e6a1c5c7cf860d03d6157c2c7846d024a3afc7db8005019e034475381d723da238c16e81a9035632841e484990a0e0d941244ca187d2481c20a87630b9e46b42d242dd85ba197a471c46d243e148c88788e3042d300e3d8872d0e7a023c02d80671c6e08c418a87310f8e1cd438b8f9f03d6157c2818523042e489c7db8f3901a23a9c21d91ed11c711dc8a745038b1e142c2818681093216941e485cf19851bf601883991e6202e40e881eb02ea03648fd845908823c740178f390bde157c2c78e6d13ba078c39687330e7a1f0c7c18f07048a38dc95d8061045e238c12a8e1a873302e40e8855f073230ac61790df18ee115437e8f789133036497d46fd824a111c37e4715843a478237ec0d323c230ac66b4399873202e437e871521be11547a84843824a001238ac68703a11bf61cc81d1007202e42af8fb121be14ec22a8715214a0ee401f8017008e012c75c8ca11c423c4c0928213011e02c437e47158172437c22a8fb10a7e0e6401c81d10abe00c47da8687024a1c54058943b1f2a498c7104715824a11443d8872d0e6a1cf438b8fb7000a032c06881471d86023c1548067062a40ec71f46878abe3ae21ccc1d10abe02e461787151f62437c29f844108aa363c42184711f6a1a1c2f7872d0e661e4c3e191dd07323e0c6aa80cb1ace0d2c15448439f6214ec6018039214a0ee41d98d37002e011c02582131e26023ca1d8eaf20891c5605c8c2f1af11a1e0178f4103c502e601883db03a23cfc05c87e31efa00bc34381291dee0adc44c868b055a3b1c2f893328d0f00c41ed8f3f017207447b583df1a2e00e42af8715005e1f8c7be80390abe3ec486f8f550a7614fc220845d0d0e3dd40f185ef0e5a1ccc39e87930f863e0c78b8173048a487c04791ff1c82016c1dc823108e23ed418a91dd05523b1a38accab016202fc05e926311ee388c04293371ea91a1e106927327bd02e601883db1e7e0f7c68b80391b221a1c1d485671efa114405c468780620f6c1ef8d171e7e1a1c8e08f7c8d0f110401883db01723642341c7150e661ec205cc03107b6074405c88430abe00d48b281e28173074401883df07b6345c34586831e2e1ec439a87171d7e3edc0048007019e034476386870171210e10d8e8e81731ec439a86ff0e5a1cf478b8035195232b41228e41203e08c47478257063e) (ReplayFast.packedGroup 6 0xd641839327212a0d5c7c9917f218e487ca0c435f8d6629fc1538495130a124c246835f0f4a260238dc2a703961af6848802503ea4be443188608d6b1b1c15346b380a629fa324c6610b0e36f2318c2a7039618c4324836324460afc11485ff0ac6418441c464984460a9a318c2a70b4f088c2b3c6ab26b112865af8a6920562e9a1afcb9326e625fa168c1b106da19a498284e511e641bc16886b486ab4efc43442d989be1af2153c1cb09420b649fe82a70b820d7c1aa915d0ace48cc4db914f091a2b121aac19506aa4ff41af8ab30da60b6449d81bb09420a9c2c085850dc6072c2e0909104da08ac97e8237046621948298aa710ba0cf456390b30ebe1db41c382f30cb90d7e1aa84a105b24ff415385810b0a072c2e0909106be25c436985a704da257c115823704660bd4829896710ba0cf44c190b30ebe1db41c381b71221169e16c84a127fa0a9c1af81cb0b8245742b39233229e2444246898086bf12849fe828105b20a9c1af81cb0b8245742b39233229e1b822b3c5852122160437185c1130e2174833914926be3aec831435fa7fa0a040e582d9054e1704250858104da424411b885310ca1b8c4f688c722323aec23f861886ab4ff416c835f16f626241408acc85b346840e580a1002a0d7c8488d4b2686159c2d3877b00ea02240428649097e18c480d81c90dca0d544f681ad05b225ec9cd8b5485b3065438d879f091a2dcc31e88211d0a11fc20d8ca705b10d5600a81cb21220d040d887a306aa1c6c7ff875f0ede1acc1c3882300350d560d88341039625ec0ac9435025e08cc1aa8ac68f4706540d883410396028400a90910506281c17d92c50eea1c7c2468159173604ac85a46318c9212fc00a877b010a02241af85a7039602849a185671a9618c43ff87a28c9300543bd808501120d7c2d381cb01424d0c2b38d4b0fe243fc31886490fff06c41a081cb212243e47ef87b30f7e006c3af877710461aca3f8d0ff0f4700540e580a12686159c4f681ad16f20d7c2d38d4b04a618c432487412736072a3bdc35f002a169c0e580a12686159c6a5825326de4a649538a810c62192428f87b30f7e1d7c3bb86b316f227b43a090c30d864f023a0c51f0f6a1f347ff87b30ebe14d45aa8669025a18b47f191ad12f63f8481e863525161d048e946b3802a0d041c382f3003608444008291235a50d22d3c5a716f519263188567098e137c2d345678ace28aa318ca751591169e5d482831599131e42d8b7686bf131c1af840b93da015c559435f89420d7c26381510396102c51593b5212e203c1158535154e04b4a0684bf0aa24d7433280750f45102e9da835f002a0a0c50382fb0942131c0a881cb101e14d42d383650815169e0ca828306be005425081cb21223adc2b984c7212e08dc41381510ace203c5b0812d0a6a08ac50388fd18de1994190875f0eda12348408b9b14ea3abc89e9278898f45bc1afc4c706c20d7a263c4a10396424415385c10b0a16041c2905320aa08dc136435f8942072c9a686551fb60d7c3ff84c70bf647fc8534567a43229aa250cb830942159c00a8057140e0a0c8d089ec8acf12840e580a1159a4d0c515856726de3abc2d3900324aa425c860857d048a2a9c19f8f0e8b4f26dc2498ac28acf12844db8ac90b4e159c2488ac28b4f072c0509343212e43041158b408acf400c0e544a189423d5c0e544a1a7fa0a9a21ad3e1081d072e9fe81ca885b10b421a847c85b312845ba4257861619220e5c2570ef622ec16c88df0d8e2dec6a585a713da2de43f886b316aa19a424a8ba51d5e2dbc28981cb0ace18c4987849316e11ace0ca85870b060d2c9988fe7236e0c6a2d3d43b0ef50b666cc877a84af1dec18887f104fa095c41688df26c229aa12bc7f104fa1dec12b8d99140d095e3f8827b0ef60c4412b882d2415095e3f88843068206c43bd827d11b60c44106801511c64b143b887750eda1d5c3b5875f109a2d1c08782d916c20d2c6278dc704ae38c411d8ed30b4e163c8518ed1174244a4430425786e608ac12b8355297a063216cc373025a40ac12a825705b21acc0c6484d862218fc46e884d16c1238e3f8827d0ef60054421834103620c4417b8b470c7e12545d2930f172603c427288dd16c2008c426871a91bb0c441a581fc909b1d7c096902b235a19a412b829122763eec2888b9a90871fc413e88db04f61dec421920b11b22622421c0150d8e2ea23f8c77b13961fc424a8b1c8fe3272c249848d162e2c643d2c63d261d1dee7278c30829b05343bd87a48f83153446347298b7e459c97946fd9ace1afc6b246cb809e1c3235fc5651f620942295c629260107f6404863f066614ac99681fd0c4e186c6754189846609bc13581f70d86062442683348d370a1c87e456f86a64faa062c4d10189159e1b987c0865f08cc197819b0add0dee0038e0086f307dc9c942f1a29e4b8c9a582f086ef157c74a43759b2e10620f5c4410a6506560ca8bf303ce478a0d2cd8d27163c120cac19506f20dd41bd870d1f661fc41e781eb06ee1b2c35f85e3049648049028379024a2fbc5e98c0700fe2fea0cac1eb034a065483b92431b52159c8e8437986f230dc34d8c470caa311234dcc0f0d362fd42b084510fe2382439992270f8631048f791d318691a6e37e869b188d1bf61bc8a608d37303c46e8bd906f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e40db801515b61b5c1be84dd204e1ed43df87cd0eee0e1c4ed87ed15ba168c43f862d15ae227455447ed86ca10ba3bcca2f06fa409419d939d155118ae0df81b7141d18762468bb0887b171445b4189948605741be843d06720624050936114a209441d080890c3a4f3c110943a8c3b18ac30e88388d671fb40e5443d8d8e290c00a800b0d6610f45088553892a2ee221ec15d1486002c359831126c2128421e80a10ef2154c9348a710b0e20e430d88f9212e08ac24a89a51fc6279a57ad1731425154e2a98a0e8ef34d841be8a5b09421de438e88bc94e30c44a6c865f0c3620e23bcd36111111c7636b93570eea1dbc7ee87cd204e29c45dd8b6316c91ace05081c906221acc11b871d21e2037c38d87791d6d290e3638b35164a27340ae8b2916720bdc57a8015164e1b5c0db936111ba2c5c5218aff0b46139c0918720967300545938eaf164616cc0ae86d726c22c5c52185a3224a4b1259ac49513992c26367919e933f02842be92bb1d6e49d4119899f2765057600591a1161227c40ae849516fd05764f881c90dca509c968848d16fa18f40508fcf02ba022404288211d0a463c0d484a90afa0e84284443d814207d41818eb721e209aa0cac195087903660ca80d88c2f065430b4a41832a290258cc19522f9293e0ca8a4e960f06549d44ad5832a508a562c19525ed2a9e0ca93e68c2306543084a9b832a30ea545c19523c929fe0ca926a82c306540b04167832a059a0b5c19502d5056e0ca815a94eb06547894a6b832a3b82530c195260d29560ca92a282f706540bd4a4b832a2da24ecc19520d926c60ca92ce933f065496d4985832a4bf24c1c195257925ce0ca924c92e306548ac40df832a037a4afc195249124ce0ca8e8891fb06548084163832a058a47dc1951ff923de0ca91c691e7065492248f1832a452a476c195247d238e0ca922c8d33065434c48df832a440234ec1950d39236e0ca910291ab065483548bb832a357a44cc19512e521360ca8fd6909306546534827832a209a421c19518f520f60ca88f0901f065446a4197832a065a2bac1950ae9083e0ca820e87df06541f74519832a14623ffc195174518060ca86008bf306542fc47f1832a2b523dec195133d1e8e0ca88488f3f06544994603832a180a070c19501c11e360ca88fc8e83065447d471b832a23da366c1950d9906a60ca81a88d931b242498bae8d9328542428a0e8d6b456c21493ec8c8b2c3c266c49513910e3e24a89b4865726d42498ab683b706540af91bf02d2065a083c229032a041c0ed92bd0b0622da083c5631f0e065412281db071e133495e86510c964844322861b116e231c2b8893306560cb433e82bf25ba00dc083930b01ae4f6c78d906b0e1919160ca808b048a0e3c26692bd03b622dc46385710e1a398a266c195099a08dc119824503b61944325863309361ac447d92fd0bf209c433f81a110ae521c32246b18ada22da319c1950c65133611b8233048a0654266849b0c67099c2ba44cd83b63c0c45b85711e011306260918b099a2edc26f8bb28367137c0d990f9200225ea318d051032a4c6430042579d5e095a263d11d21ba2a2a082c011020a4f621afc6730aa10d666cd8a9a866f065444c431b801e007c1aa430786a20a9e119824883970a9c1888631060e1ad418d871b14962ce45a48337258a1db43af81ca866f0d6400a82f306bd072e18d871b03961dd419b939b16690cde38f86b506361c6c5a4835914960cdc3c681cb054e04b4815863504562d0c84b86c5092a4c3c5a2433786361c6c4ec431b860e0d6418d89a3061a1ad4504883d13da0054503878d1a960a9c0e5825309422794188835f26ae1dd43b6876f0e3e1d7c19b87cd20561ac411586330f3e072450244a18696062219bc75f039640ac1159067212e27f42d792b086370c6c1838a55035a1ad45bd8359002a2de46a582a70396094c9cd83110d9207245bb84c70e810c6e0e5831b046e08d411582a706b20bdc00a83070d6a352c0db878d070e1dc43ab83370eda1d7c84883110d92072425090f11d6e079c0fb81f905ae22dc14882c51f56142c61285d71db90c6e0e58359212e4a7c40e82f706b2005418386b51a9606dc3c683870ee21d5c0e5929f03ce0b5c14882a703ee425c2e285c90d860284087944d212202240428311116e4aa47f9831b1aee3eac54c479f86221aca19bd0910466430c94f86c303ce07dc16b8291066e04ec41792988f1b0d6418382a703960ce40c4853486b31e34153831106b11e361538cf503950c360d889ec860f46840e582a7061a0c1a0c4c0a121220622364c19503960d6405082a70d921c7447b80df057e0914060471da7c643c404483548d930a9c1ac81cb0d670654050826b03ee425c2e285c9212222dc12593a5011220bc3648fd286bf06541af81cb06b2028415390910d66072438e909704d61b142e485c503ee22dc987824b274a022430886c905891c76359835903921c723bcc1f91fe51c760e582a727c63fec0448245044607dc1f1871d057d1ace0e58359054e1acc90481f50f7a103c7fd46b38d661de41ac477b8c5223e23bcd1a1092a1de2359c35f06b2072c3598eb7253e08ac11993b50f191ace1af8359054e072c84881f90d663f1c84b46b3854e072c11582330d8e1e321afd36106b30d7c15381cb060f) (ReplayFast.packedGroup 6 0x318456b8c150a260f143c087370e0e4e8c02a807c82cb31d41f08a7e81a71f8c62d405f8012017c5ea87e317b902e62fb80d50901017e5ee805f0882002422d8be501a610843cd8719005a47d202fcbdd1846002602f800902ca02e481c8be88173017c0b28beb001207cc4e6844103ca2f9422a8be701722f841458bde83cb017c0b281e517aa273428783c283cb017c0b2800924022fa20b2c0090072515c0048039074a00240b2845503e600246d489cd196232b405c8c8d051632020b2c165001236a44e6850f180a328c0168125073105960048da9139a05946588c1f088a107c3cd87372045059600486f3001236a465140b987b60f02004c0b918ea27340048c6b0d1214cc3ef873718ea27348118c1481730024a3189cc801307cc4e6850f0a22143405c81e517f21144004812502ca283c50d842914290596289850f081228342768a0a801330540b281f3087247fc4e681e517f231d4289850f0f621cb439a8f9f0e2e3edc0048c7118b621cc630858f0791079605c93c7087102e64e68a5118ce107c63a8c15005e02e20b2c9cd18ea157421c850f02ea05e45fc8c5708a21a2c0b28c67073652320b2c9cd087205e462b817517f231d40a3845103ca30cc12d8c4d011a021c404816502de039c013819718b5079634585130a1e305401a81e51f721cb439a873318ce3e7c38b87c31f4e03e47c18c610012486a21cc05f17b90f0e2598bd683e7318c02f8be31f62159464b405f80be273464d81f3192a3064226851883e7017c4e68c9b18c607cc64980f3190e0f0c60c41f3888a107c3cd87371f86306202fc4f509d610e40f9805f139a181437984e917e2300428cca8f24561eba274c9cd00be07cc21c84eb09ea1814379877d09d20a2c63e44e983e6017c4e685110a1a1a241f08a8f0f5e1eb439b87c90f6231fc606922f0a3225dc274477d982e322c5fe8a8f13ce1ec2379c45d1849181607984552072323227ac4eb087207cc02f89cd09ea322420f879b0f2a1cdc3d58a8f191630bc5fe87b1182d13d6275805f0a22143414586f313021df4a428b9907c231f4288850d09ea13cc302477d85161e643be4981a07216c46514799a2f61ae4405477d92ee07cc02f8075139a354c288840708121df43cc8981132a168c4c947998a22263c5ce8b8f0d1213b402a8c9f183a1e649d1498f80f229f42d18a7a8efb13c40e291bd24f91bce289850f0a2214343798b97177e2eb420384091782263c2d1807917860da453b46f385165212302cbc714f2168c03c8bc5002a264228ccb9508522e72274c4e9172113ae4e68c1500be07cc21c8c6114fe13ac63383e118d601d47d3824a89d700cc05c841e887307cc4e6805f07be10e453f44e98a1e14442868b9908522e7a21cc513078a1df4379841f0f021cdc21c8fc31836115481c8c1e88730f7c28983c50efa1eb42748c1d0787144c57f41f3939a11041e181f328be309463541f38882017c4e684eb15ea30bc06e8b1718c212940f98439211a153430285192512148400793530a020d9c7a54b178a26305457fc3c524561e0257ac44108a22fe481c947489d729442208c2f08a213aa56bc3df18c113ae2d88bfe878711344e6405f98ea0f0c02f8c8287872734228844d181230bc657405f98ea0a2c647805f18ea2734289850f1962159456b83c30efa1bcc3d6841f194a2b3c2758c0895af32c42b2802b139a143c1ee83a3074e32bc6048455024a0e6465244eb89d651946574acf88ba51a2547c3e109d1164e619859318c129fe0e58c3c89d7143c28683dd09d529c6092881694a311146334a138ac2489a4f3c7370f5d22d637288ac84ef22d455e8277161d273665a8c21139a31e24efc21b03c527364e68bed1b5232ca4e6cc85193a0a2c648807f18910bd600a92e5002a0bec17a89de934b01240fd8a7e91cb1a2422688e492a34f8c46d487f97b6213c417433186621fb60e58e508f770ed41d987f1026e1eea1fec3fd07be111479147798dd2178a3b7c1cb1cd91c76679862b8396398a1dac197076909ae8c986ed04a609aa308cb4b0b1248521f5c30f26990e860ae895100a627321c3c1a70c72434216ac861207d0a4e0cb92328313045c417415d84d60a4c592815d06fa062400a826b23260e1c4e682fb164e4aac3b987d10dca4b448768b2285272cd4135c00b028209ac1d0939d06ca02849a181c926de0b5430889b1105e037c31182c684d702849a187ec82b312fc9d54141814206249a1838702ba0054005814102b2091c14184951426269457a8fac848f125450841598c560df400a8bb9141e3d0c14182fb1722142c4448e6106961c720a0c37d002a3abc0ac814103962e4c4ff82931719056605081c926860ce4528928521ea1de20a0c0a1268600540ac826f028216bc53989a50506091a0acd36f21be3abc05081c9268616b412283eb133e3c020a0c0a103924dbc044808500ea09bc13586bb10fe422c25f8159104607fc0a081a882b306c41be801513b6317409581591ffe1dbc9ab87e1177921fe050826f0d7607249a187798a1214a21c3c18902ba00545478adb1372028436b81b7268628bc3bc838715b23abc9b78ac3159e01d443f8add0b46139c85d90b715ae526c554487f81424d0c9b790df0ef23abc1b283a10afa3c021c3cac30a3a02849a18779145e)) (q (ReplayFast.packedGroup 6 0x5744b8910e84c7110447e8fbc845b02640e484090d761b1400a93e3264205b6188865c81331b0c35d86c5002a0f14987809881c333cc0e540998812072400a86bb0a52195436183c5089e02f407080890032026487883788133005432a86c30d760f1498e856d0812072429483b30312113c05e80e1003230b401f8fed160e12fc952860d0b5e17342c685970c46088c12482b303ce0ce4215820d0162398c6b48f1f1d3e37640b681cb01a221d42af81e30e5a1cc4064874b0f8e12d41b98099097a169414786d30bea1a4c3f4874706c2098c2f9822c897b00542d1827d1932124c4fd44b5841a02c4521828d0f9e168c09489d481c3005432a86c30d760f1498e856d0ac6113c04586c50966004400f88f701c212f43638508889f15b400a844e89670054417844fa7c64ce42e64189a85e4a9c08d818887671aec1db83b32766006422b8849295d0fee9fc831107f510162b686bb0d8a192481c43fba84e228447c43cd91f60f34372840e87ef136c5714047808e16247ce8311008d05b66ec80351ad1011e1fd80470dc60054010854b0cb616142ee816d118e1f0402783ef11f616641fb905f0c7e09bc8d443ef880a3e24978416d802a00841fd865b081e17742c288d90a9605b437183ef130a1d0442e844f010e02348438ad5009e0e14136444f881e177400a91ff0a12149c0278193087309bc85643ef802a008432d91b50c7e0fbc2d6873b009d05b61fd80470dc6005431484391b5217740b6840f236246d490f8387115a0fbc3c4910e82db013c00a8b5d1c7618a4371816d0cba0e5450e863f113110e688d83fb87f61e2a151c34b05460b1a1fdc30f060a011c3718015004216042c28da90bba1e34327865511c619dc42e83fb0872113c1b182450a1209b470686111cc5113e1248a9b058d10e601b82b7066e445c07e82490d564c6c88543fb8b0a0054010864f0dc6160433b86550f1a0c141fd8037056e040c9b143fb8882005401086e311be11b442991ed0b361cec74f8dd91ad2367c21b43ef8b0a0054010863910ca18fc3278b8504762b7a1c2c1ff21c9096e31f91a882c7113c69f4047802a011c01b83850b1217740b1825b075f10e4047425b870a00540238581004205a40af825b101e0fec38d935a870b1b8c00a8047070a196415d9236870b008431d84f504b647fa069c3ef058d011e2a58047002a034c8d8840726d9034e2a580470dc600540108375081e43dc8e483fb0b0a36a40b1865511c61e34237846d10ba50c406941638dc6013c259804d0d8223b2023c015008e487c00c83630f16477c27493bd2961011e02386e309ea058c1c28659057248da1c2c0470dc613d49ff86cd02c6091486f8015004216242c0858524661d641c2885d09664aec9c38eb50a020c3c32a8e0d1696367c5a74163808e1b8c27a93ff002a00840b18759096612d41f78655058d058e371804727fe178a023c04b002a47fc0238a750dc6058c02690df009e421c182802100ea0dd42078f09075e13dc16383ef026e3b2448188530ad113de02786e3002a195487b44e98dc613a400a80210b0a1954325882b096513d6360863d154d13ae2c08985049513a62fc85fd0b7e4eca25ac63f060a12ce2c285890dc6013c32e84a38aea4e1a05cc3b7265e046c05c44679b5e39e473b84671a81127e04b84a289030da43b644759aba3bcc77886871ddd119e3438e7288bf32dc69783df1a4d116e0928ea0889b3ad423a4439856e3e8221bc125206d10864fa89e3227227ba20fcf7f1bfe18546c9856114e110562078f1a8487090c12543dd811a00f2121d05f0b3a090c3054045808a26921e4c9992701085610d82151a3d0a9e153870c878b158c3cf858a8787240410343c185ca15ec104801907dd0e6e00a802110550b46129800b1061002600482d087330024392418d801206321b4c0090de90d9e004872286c3002439542ff8bba1052166c5631f0d0a5e6d680351a7d035631180d5086d079636d8f2481ab0c4406a416fa822261a06ad22901aa0d9c0a890aa81ab0d9c06a82c71fca13dc0b784ff03ca3fc41b086f10d02051c1b48151010e092496382cd1e7a19cc30b910b1f16452420a82971f7a1bb2166c5471f910a5e6d98d4326f23a2a0f2c3671fe200840f28297060a0b24031836702ea46fc24f804510a90a5e0f281a106ce00dc70a81ec83cb3fc40108087011a3f944118a7481ab05cc53640d394ea141a05cca7523fd019e2b185f90ab1017e84f93668013079461e81e5182a00246388067024a1954629821d005a318c02f85110a1a471439687350e663e7c38b879d0eb647cc24b82ff18ce1104227837f18d6315c0ca82450b25019e02f800900ce47045fc406780be02e4043805f00ce01a401b80092656034c23382b5057a319c6308c33189a12d462b40b980120e643f1800900be00dc0698c67056a0aec62680b918a5034e22f93528173318c069805f006e03542fb80b90f361d5414b82cd01b24cdc614439981a6017c0b9880903b5034e069800884b7012c00c803702be05a4535407d90161ae403e41f3a40635442918521032e22ea02fc05f03cb4514004416587ba072a03ec6b70d69017e02f807d02ca31aa03ecc7500be01f46388c63162e31849018d51081e148c290879f101e316a03ec05f00fa318c1f98c5a80fb) (ReplayFast.packedGroup 6 0x7960ec857305ce1b34033859b0092068421c41e18b52012406b807b03ca15cc104811d03c200dc9ed824b03964b3476c91f91da9078606b80490b5201ec856884103c2158c47c41e1a15a07640f041e5a15a07642b2803b03c3009c11a82ce80f701ec90085a91daa16a40f28ee280f7012406b85a92402076403d8027006e3394306857303c250c4a518edb0bde523c6e441e18b523b5203dd201009216a40d0819100f620cc76a8e4d214901ee2d4820d24023394116805b0ae602dc6e4807b028e3b5499594310882035c2b081e10e661f0c30991d30bda17bc74d82e3056208fa116c20d0b5236ac0178e510aca1f8c9888acf1cb6118c72a85611cae078c8ea83f883cb01242b991df28623ed421a411f8ac601240d081f51072047c21a85fd29090596168826e800f001c6ca410593da281c488912713f901f6276807c80b3140ca0f89b68003016400085df0bba162426185650efe003c1d18da901221afc1258325130e0e1c0824059800217742b2877f001e36a43a08091100a1afa000c05900021b942b283a309861dfc0098da90b0636f42a681e502ca08b40e4908b25322544a3992ec845b15943bf80130986000437283a30b0636f42a681e502ca0034209822d072a1974233898709ea417c7c4820a845b15944f541e58aca1dfc009822d108d0596261822280b3130c2b283a300021dfc0098a1710b24c32000c4c30aca1dfc009800f0832103c131800124e2285c26282c310b201641eb407f8db6201a02cc3a322f64c92000c419081e028c1f482630162130c2b283a308821dfc0148013001a0e9c6d4820d0b064d0c11192a72532092c4c2807f10be0794381922f0f4e477c9898d7704160b2c20f80591cae00046a2405983960164000816519ce145477440599afe1c0465f4001824e0bf43ae87170dfe000402c407f8832092c11592a7081e028c9a1918d074611043bf80290026003c006845528de0e541dc82c320be16742f686390c16209c12191350646135420c88e1134e143c03f91d91b95143e401850f092a12344b7450f8912168c96f8fe313d1122650c8489144113560148de923b23d72261c5650efe003c6d482510496130c3c685dd06224fe2261c6c3064a02449a2936a88cf106420991b50dca419c31f8a84886b309c319936682fb46fc0be44218d56215c13843f789862b1c1fb8ae6875300c47bd439189aa2bac2708ad886e304549e8430980724d8a167c5fb215a453497790b884db3aac42291690f190486852822281d30bbc427409181d20244287863f0c524342048cf570b0216242e0878d01224c8c184826d0b360ea2048cf570b02161400a80210b821e3442e86650c9e1d6432a88e3223203a42209441008e162437182cf049608ac2cd885302b617b430080a9060a06941288339056e0ea446f846b1f0a3ad4917877f097e148c8698c130122119c0e5839106da0dc42108121086a1444140848d14b11446246892c884310841408913123244e44864435831a10d42468421050224320c6c12d031a1d8c190443596b20a044b44371886a144c54e851086db0dc41b6836f1665144e5168a332272289a288caab031a0e643b18079064224da21ac99b120e270c77a89b2859f3d5c2e0878d01d2510400a91b10752166c83382ce87533d5c2c08585002a00842e0878d10ba4464a2086e302b610d2074c511061e3d5c2c286e30b820054010851122321e342c085890a2609b42cd88530c02193c3ac88e310ba2a6ca239441008e4d6412882b70a3203a4104800d13620ea44b981cd0a461aca28cc5111eae510402385c1002a008432785810b12144c136878d0b36094415b85850dc64464429860111c6217454d86550a3217ec074c271033603a43a290390079146600683a91f7a206a289c3050a233d5c2c085890a1e18fc868898520e63fbc91082ec8a1f3d5c2c285810b1217041368985072a08dc829450da2f24a0446b447d9386466c4e0411b88fa11e408d92328a0f129c257829308f114068a78fb510924dfc45988c9227910361a0840c82cb37446628dcd02ca36aa03fcefd1dfe36a46778dd51cb601fc776828b1dcd13de6b18d231a7a355c6b08da9197201fc6ad8d5905163572274c5a3039512f632588fb00cd12d679081ca88bf00dc38d9336889f0d8c9ac8fa1011a212a224cf6d0d163dba215cb3d153d04660fd8118873344ac1cc44058f42268c02b8a691456268c249848d14c61e9453243fb885a20ba13bc2771c2e250a1fcc44924490fd605b9262878b08648e243b3816e3eba1c8c1cb18ee476422f42038406383a131c1c7017e00540b691e3232a026420785cb24c2026420783f9045a398a0e3c16d04c608b400a9299254e0e442e183f50b961e8c0e391e3034e07b48f882510696007c15488f9056e502c9e4881a86c326cc17b8a9682db0d84131816c87230264207436181324a8400a856d24ca076450b85c70b99098e04c82630b86103a131c0150d861aec1e288ab0d6108b604c801527f208b432a88ab27f2103c2e18404845b00549fc816d8d761b140b64099802a07241fd81c908121aec00a822d011602642be91e32642267c2944099813223e411680bd0812022c04c81c90d7600541888319034e4c840c4825304c60adc1c893f704924e6c94d8d9f1e063c02131c1c904c6))) (q (q (ReplayFast.packedGroup 6 0x280424f89fc83a308b481c92010002159414683230d6e194436d81cb03ae28144f681d10672423c28688e08647451445688e0851b08b4144cdd7002240e490085650dce45143bd82c503a21c243018346845b451432f42118ac2157c7b941f387e607cc20741c78b462c2208fc2532159045e20b80b280270e9c00980370e7d004e08b80370496003c009859721e247c2009c117044600dc125811f046e08a4009858710c229bc0098859001215d401d800f001a3eac8df91b527b6155438185051cd5047e08b8229044615cc004803b001a082c7dd93da822f00dc12882b1022e396424d800d0bf63eec006800900764f6a08bc037049608ac1288339001200ec009800f001a03ac7d591bf22fe4d741a582b1057a394408b92a70422047c45a93da822f06940b681c7022e07d649e80531371071e4e18053128d05b6888899a822f045c49b80531365059e116804e8283165c2cd878c823f0d8421589e113b63f8c26b908f149224ac5144009874e0034009800f1f5600ec01b800904a20ac415e92a7071a005408f814104d6124c13a4141844608a42b982110415047e128836501864a9c12980a126de0504108811f044608a40b69097046e071c0b38322838f08a42c3885908fe123c364411f8142030c32f85fb038e09c2014c1a504d6047c29c4009806e003400780131f560e9c1dc800904a20d5c3538029275d047e03d8117145228dc1438920822f1394786407b926e2a941438aae805307d4111400987720e9c0068013001e46fc01b801127fa0ccc8d18009023e08dc0149277051202a431e8117039a105c05691491f2a08a42c3807b107206a42198144851300dc00683a707724ff419991a3001200ec76a4029801a0e9c1dc93fd0666047c01b91a30012004c00791bf1f5600ec0148ed5046e02a431e811706d649b480e926909ca262a014c00d074e0ee49fe8333006e468c004803b00523b8c009803b074e0ee401b800d27fa0ccc8d18009001e46fc31182bd12623b3a08bc013001a1b941dd88b5075622da014c60d001a0e9c08b803707724ff419991a30012094c009800f237e3eac01d802901d637247598fbf0e621d2c14682890dae3b5405488b524da25ac80e411f801a0e9c01b83b927fa0ccc8d1800900764aec76a4117841a0e1a004c00d07724ff4009800f237e06947d5803701d60f5c08b8009050e40249ae838105ee293408f8b52870326ac08f8a2280130e049fe81a512c20fe4485891d120a4d7448f84e50012174439043f9a7fa069417b892526ba258c08fc4e5215e3c3208bc011001a004c0078fab074e0ee49fe8333007600dc1fc86a7022e0034009800f1f5627c42c193fd074e123424a8b7d16fe22d445b82bd2975045e9fe833307f21a9c2c38223091e124c24289f713e6155c45a82d1023e10d408b948487f308a435343d7a7fa0f5c5ab849313c50f5e59b828712b90d864eb836115490c8e19188730d650ee61d3800d002600dc027882d04a20af41dc85fb0cb50ee631f90d0874f00dc5434387a5ea4baa199c70d0452088c2b9820a866310d445a43259aea11447a4402b805e00ac66343238fee072a173c63f06964ddc14d8333265a430c331903e859f0bcc166d2590cbe40fc611840f1e3a3af437287f0821b0dac36d862306ca0432161c63f10a909be22090eb0ec1090e42e9280847f20cc06042098da6438c28b41e5839602ce0598e86829b049c8f040b383ca350c733802d029a394c0598e8b1b6636748e287350e2e47cc6838e82829b02cc32a8e8a8167399c0f28d43029a394c0938db30ac200d42288c3f1b3a205c6e287150a9e3a1c39a8733019e03340dd8da90e2e1f0c66a80050a6602cc24090fc829b082472382ab1cbe07946a18db308a204947438da9029a3352104cdb303ca350c068868303ca3edc6a141e583ca3a1a103c04d11d107969008e6683c315848eb8dc483af04a481441a3848a0b2208bc57303b210d432884bd0e8250bc3fd86b2822b045c08a81e1009216a40d0819103320b1416482e301be38a41b1834b06ca4dec8f685ed0c0e22d428581a30c8e12e426041a389ee142c25c81a3098200d46e841a3897213046e891d91df1045e08a81e1009216a42b9811722a2082208bc11503c216a42b9811703ca161c08a81e1009216a40d0819103ea20e431c81d7034507962c381150b5207840d08573022e07d441c81e50c12000423a8dce83cb18e40c880490b52068e1ca81a2822f06440cc91510f7904563148049034206440cc811505c6037c11f4115822e16a40f084f7009206840c881990ae607943de82070596047408a820d0b1221b412182cd0182462462c848d12a5090e7218dab1caa00b429781de83cb06842b981d90c6610f41374117809206440cc81e5023a045c11fc5fb023e236a0f2c191009207942fd819911b6158c0d088390a9a15cc0ec88b683cb158c0cc857303b204540f2823f0b52064435d80491fea04540f0857303b21f3c12185c7116e171425986111ca1090e2d4877a847f17f46168457087e15642ca8c5e83cb19440f2422d812242b20f2c1e505ce1b342b981d900ce166c08a804926b6092a0f2c2e70d9a15cc0ec80670b3623ec2b1882510ba17e408a80490b5206840c881e51072092c7fa882f045a11042848330845b162472886292429) (ReplayFast.packedGroup 6 0x7fe006801703fe21521c8ca670792530213dcf8d160609ec4b6435b8b124acc1ad40d7856e035c12842d5802a00843278758847319d433c82d4840734c49b341f589da3abc1e9406580ca346a0f7c4e7113d076e99580090c8107462eb878303a105d60d7817380f2071a0b6c0311eed05a60ac80d502b205a41c884bf235d05a60ac84bf02d20fdc081862928ee41120b4d1b102b305cc0ac88d302d228e4267816d146505a60b9815909ce13440b48ae682e7056426c8a2f09ce2b720b4c15911a605a40b6c99b093212340b9416982b2139c469849902d212344e1415982ea05b4271815919f201fc56c415982b205b427181f502da12fc26881db0ce21b7c31086a083b7250402989bc82db05d451a816d145e1324519862312ed05b60ba8a350fb205b20bac4dd29c505ce518807d146505a6573807d15c1057e95f90a2823318fc31483052369045e106820280a30d2c14d80510472046401b813f189620d207ec4e7258a0d0489140d7814e00dc1d740a78116029c0238175235e1062053c103014e05cc40a40a782e620241e081db014e035c1828da9280e3c6a053c311077605a40af81a924f605cc404803701fa215c053883f0e1a045a0edc2bb006e05cc404815f02d20f5c29d854521aa0fb41fc87ff03b605a40af8173101207bc2bf43f98342035c1828a41280e210c2bf43ed82e620241e0c88b02e620240b483c087af05cc404816907ae222c1e0c3c1285d0f5e0b4815f062249ec1eb8a8b1c1e23ba1ebc2bb010605a40af831102e6202442b81a905be09c21ddc3bb02e6202401b863d222e076c8c743c18ffe076a1ddc2bb02be05a42f08da913b23c6a180d37f058d009e01381f710d109a6180826887030d2c1c043b98cf63a721bcc6b907810dae006933486b71624394434f801a0de20cec19b033901fe310807e868f00bc4ef430d835a0c321a2c6db158907760ee8a4e80df01bc25841838882060a199c01522e90a6689686cc852b0a6470f426984d2298207ac27d01e9085610a8d32849f424445f42438b461384112d0e927a507be42191be8383136c9a7418b8da24e220c0c9c100a6251209cc61b0c4e20e2082d0fd0682448431a40bb83960ccc504817d140a4ff44f680bb080a45e47d640bb866628249fe89ed0272041419e89e50466272c05d817d150228141218a07204e40d49b08910827302ec9fe89ed02fa28140e5908e81770ccc504817d140a135c4ff84bf017601d40f740bb866628240e086850d1e05f450288d7027212fc0c081cb27fa27b40be8a0521261db43af87750e1e041411583331412090c5038911017617640c5824f1395070608293fd13da05f450283331412090c50381c112220a5419e822513ca01d4119834f13950a560be81c112220ccc50288d7052a01d40be8a050666282426b89ff097e07ba14ad3fd13da05f450283331412090c50381cb212617644e5876d0ebe3ea4357810504561b3c84c818b049f0c8494389e48383072c9fe89ed02fa28141998a0909ae27fc0e090930ee61f4412185d5140d08961998a0902fa281426b89ff097e0ce49c64105820a05f40e5840f016504169b08105044a0ce4127422582fa090c48883331412281c9fe89ed140a072c84985d906b507be1b1938c820b4ff44f68243140e0ccc50486cf00ea07bc0458911020a0894864835a844b01d40f783331412090c503808b020a24440be8a050d1e455c1ad410592224ff40be8a05066628241218a07039627f4082911f0d1e18da0f7c07502fa4ff454089ed140a0ccc5048243140e072c0f789fd0b660a5438893d309ae24440e089fe83df01d40be8a050486281c83389cb069e022c488417da6460ee4488836b080a0eec0be89cb03de079c4f68243140e0d1c4f681bb0486281c41d81cb21361f4c1798345044a04dc1a68ec910c107be1218a070b6a27b40e587eb0e921c3ca4f90fa82fb0eec1b58405038a090c1dc81cb140e24440598413264627b41998a09107644cc8a4906704ce27940fb822b046a19a419e81ef0eda1d7c85985db21c2280c8e684f100ea05f21ddc3b900b10dae12183b9039624440598413264627b40e583331412090c50390fd07760dac1a389ca8777072c1998a090682090c50386af20610ee6757932313da0ccc5048243140e072c4fe85b326c210141a09030874f39b44678e74870304dc14d87f486d7090c50381cb226635ec4f241c18666282419e834113ca101408181c086b7419c4e543338db60ccc1b286231e96503444086731406279408682f306b614d437884ff11790d6e4f68243140e072c91e876d0ebe1d9c85943478ee61f4436b91ba86670d6c12181cb0e4e40bc191c4190165090e12186eb06464c8c50243238a3a491c45e830f0af1090e1998a05064627b400a89111076072c1a38fd90ff21dd492388bd097e1e3ca2e863d0c4a50cc121917911ae10a425b8c65077a0fb44fe43478666281419182f31026491a1a2c9ed0396279429a81ef01aa2822199c01512220ccc02a88d1136d0cce00a833306220162199c6e906461982121c8d7048645e2191c589002a0162146c5b5036e1a92130c1cb04c1074676b888881f7072c11680011bae480481c800d03a2149496a852d22d6422407d845508c213b42028193068a23e48ef840303ae27b450489111406)) (q (ReplayFast.packedGroup 6 0x3c6c067933701963cc46ee8571018e00842e5823707ae08346b681cf08c23a82067cf1b1e6215c40638021032a09542e59067046e0f5c79a823508020bcc6ee8589016600246b681cf0fb63cb49448525019d095678d82f30afa088a0cad3fd0166031c78d819505e609541118c270596377410c81eb068e1ccc3ad82fd0252065212ad2b30d9506560ca83111db1065676c8ddd032a04946b6802f1e62195479a849310320ab475141959e364acc70c8ddd01663cc432a900b07ea33dc0598f1b25664cf470c80c7135e0f3c12a8e35048a4fba063c1950622030c0428195018e07240c890d9002a08a41118f1b02424cdc1349047086909a676c8129019e0374a3740c7832a031c89787a304d20c440ca4269a18a08a20cad0891e6237740ca81eb8abe3cca0cac1951db202cc06181cb0116377410d81591e5e00540c080c727fa0d1c39987c31e66168c0d58549098a158c08e8f3503d6142a0d5c10d13c1065600a80b31bba086c0c081cb1e663cc42af85a3068e1cd438b86551e6a3ccc2af80b10c1e3a8c1568d6d08c206aa0aec6e305aa3fda030c31102ba018432a82b9049209447d088090ca6188c31e86270c361e2c9fe89330ab23cc4337808926c220848c783b10756103c1fd908a82bb0574030865525b20c4422082b9061e0924404865505e623bc0ca86530c46189c30d878b0c9a24cc29c93fb054e1a7c0c08a4b0d9a121ca438665039613645188ab90b4612ea0cac01509063abc82e8e0f1375057603086551e3901860ae84611c1a3ef4220819500c1039e69284511bc501861888061058e3ef4073860905a611446f1900f006a3efc396873905520c940e58f2b08c2163c706844126fe129c785815d060a09a42d1821b008e0602154c25327360aa416582db261233b470e42d39f7a0184163860901ce0c946b5858f05a64e6c18282a885a73ef419282c71e16340c69283110d163834220937f094e0c14134c2c723da0c54807802f20420e34399876906860df47a5835880c30c947068fbd201e11040ae82f306720aac0bc8365048a142c28484a9094e01846818d4d1ad61d4469d85f120421184017872d0a46148420e873d0ad61d3412982551a6a41fc13440619c1a3ef4220815d02f20d9428484a70952142c12282ab201e11447958ce31bc638e41cb80d120420184230872d0a461484169873d1c3a1d34134890104a641fa0aec1cb02ba094412582b91f7a38347d3926e82bb11fc1f881cb05e609448bf935926ba0d2c12582b9240a458c129815d062228bc55b8add155224f40d880fd825a03f223fc3f1041a09448bf834b04960ae4902916308e7024413543f183964f940e58ddb21b610dc6a783f088cf139c112427f8dfa436c29a427b84f62bec13f827b16b502be67280af1db23e3c0f98ed488c33cd42288d6c888f168c26d87d4887f19541df443d9ad2048c76a443984721d021dfc12509ed0e662c48655009e0244331438d8abe46ca1c5c1bb036224ba178c02d1a4907660e58f2909ce0e420e7c1231ad905462b185710b161774251804e827f505422180dd1c1904761b2813f0a7e14f49fb84cb023a088412882491f42073c908411d823a1aa412882490a7a04fc90882651f42132c9fb853f02a2073c2d48c6f058e004c06c89d110821a742798160839f381c8ae81cf002620d209fc57305e20d4c44986a90a7a4fdc2b7854103b2047487a8251083202fc05e8089112e497409f804d0f4d0bc633983530d45095e31f904e823b091c08e86c72835047608e83650442225208ec2471e3642947ca8885023a0d9450b86a928de47dc128424782de11ca0e7c3651c2905be2ee801500421b742c4816f0122238c0c6d04f009d043e26e810e829b161ca6c409b9422026c029898c821f06f40e7409b94221874508814d0aa623d404d8311116a3af40c484350445026e0a693fd1702043c04d8bbd06064d847dd92e314e60a445b386f9258905361fc809b177a043c9fe8b8104d6232c5dc81c9030228440db86d3071612345d8876d0e8e057437290891d5e2eac84591710a022d32087c2f3021e0e345c0410f94220df417d90090302091c0878bb8822304b40c690570731043e50882570c39026e508916f170206dc06a8a73092a2ee436d9089211605742048bab013616e41fc837304a6284425f84ef176a04bc1df92e920fa2d9c0878111169a0bc45d840fd80f203f2067c2170176377476c8f351ada371410e856108a21cd439988170a9e053438b87c3019e001429990dd0da60d0467d8a1e8867122424a8d6e883f297c74740f5957a03d45484417a522392a0cdc88f256a05aa071c19b031e1c6c07182c687f302ec1fc805312fd0fe620f841716e20fe45ca9361068210121fcc6c707f1107e20b8b71017606dc0ae841f26762e4a20fc01512fe014c05d441787f20fb49648b908807514420243f995860fde02b80ba87db125405d43d78ca2019a1e4c19b1f21058e0b18e6a87831b8c88343bb811a021c872418183020eec56d8493088d0eee1dd91a1157d0eee314837d07822ba437283bb0232422445a865f25a20e5455080010fe23b521e0c495088d0eee7578ad315960bcc22383bb0dca46c43f983c1146e221c57643c18dca46c43f9904b146e2bb43858ae48777124c56d415f82be43f21d7c6390c15) (ReplayFast.packedGroup 6 0xc440e49427002a022c0d3801f0c7a102408d80990f1a141c82d8319142e1954035809d201a1a64180409d8392018482d809d007a1424a548f96813b1bc48b6867e81170724a13801f00d618f4372808b00c24ff4204801528b63c74479931f03e6027422b884908ee1d0ca57905b15264e141a2819d085a0ae494b409d9e3a4c7c67e863d01623704a37820f033218a49dc82bb05724a5c01e93cd1bbe3c1c2848e850cfa016c28d827e80d70004a39945a803f0724a13808b00c20054035809d0132285c3c6881f003e47c204ec40903921b94a13806b01820054045809d1e3903063f883b501ca207a04ec4551d8a18c2035c1c9284e1b940308409013a110482580c100d6038c074947301b63d6c6828de7291e17bc0188f5281b7022c06086e50392509c07494730cb208149fe82f31c1e036a074c0e301823c72071c0610392102494c83b480d7354490183d3211a01ac0d48017003e0a62060c09d2096102400a8a17000251fc1e891b105e6022c03093fd0812005467980bb080a0c34060848d1735030696b81cb0d4a186204ec1c9284e1b940308409013a0fe4060809900021e34a3f8d5119e503060608f1d074616c41d2853d1ea6003c1ea803081831fc41da8697095e1eec284409d83920184071809d0181038e0308409002a038c32a8a1700020f540748109892602ea074c74f07fa4eea071c40901c603a447889bb081203a415d8f3b00620fda074c6e5281e1fc478e40e38dca022c0308409184630941d183a5281e14f400683c307aa038c4dd40db802a036c05d40e3816233347128d2b0a2a2f3206dc1cb03022acc1468a8c811701849b74067836e229a030c0612382019c08480e280cf01847d8853b00ce03a486f87d927fa470406d811d0116072c03a8409002a09d451281ad0dca516ca0792650fe2383c0c08359038e067c1a5848d05c23c3a071c0611f6214ec07480672382437c042808b017a3adc860909705be091446a80e320960512030c089010a018446a84091f4a036c78e406181b6019c08e8085011600549fe831301d202f40e4840900c20adc38d82bb066e18bc12485ad20964dc404183b90289018606d80bd039201840a881890dca516c46f8971249d0626314806082a3036c0e484090212509c22b93b31e39042635d86c501b61962030c015023a4ff4033826b00c203a206dc067023a0224042808b002a4ff418980e9017a072420480990caa195c50b81a7000214a43c6864f01b606240a888d5095e20f40368249056e1a6408441518132019c08e80e927fa005488c82750926000400a840927fa072403380e90132195c3c6864f023a021404480db22320bcc08a81cb04d61f646cf8181039e0d6208ec0e900ce0724204801502a2026432b80010f1a193c042808901b6398a036c32d00da19fc75b811d14dd036e18c8a17052651fc2be8fa50236056c9b5832701b5054673a8409011202147d286e502a239b47d89183228d054620483a681d303a40ca81511d2a00c407d8e6c82a30654033840900020544731419580ce10240ca800102a23b54204806703560546a3f8151116906ae00a8067011202140d582c30c7e4b0426241ab8002005403381cb27fa06ac10f81cf8cd606020cac6e51d7a40fc32f87f123823c72074c0670812005403483d507a614f450b904b1f0e0b3c76f40678622019a06dc06d0491019e1148099044615cc0e780d906ca4c74044808b017a0724a13855700ce065421c850881b30b244c2824880cf148404c8867263a022c05e81c9081215cc033882f01b225c446f85631aee036c10540678ae6102404281f509da148404c931d011602f40e4801901d226c41dc8067039e0a8c9bd41cf84464c74042808b03920cdc7d5884321fe13b40e793f1056209220e7c4ed08ca1cbc4d8419585920b141a581dc81b70bbc43f403b82c200fc02587e301b60c4401d8dd7032a1f8ca078f3d184a118c78a90430d1a11220cacc2f0a49036e01d80da82cb20bc1284161807e1f8c01d82b701b503768328dd72865036e6eb865e819f00ec22e856726a5012e02580cf056e3672067c04b007e36848ce8d9d10120ab432a8565159e09b2063c64b0c3618cc1768164815337d42ae87dc8097012c106803f233a36842b28573019d012e025805d843602ca025c20d1a5237cc6ce8da1042e19548278df705960b6c09287131b85010e02e9131251500fe0598f1b008606541298f310ae24aec0548233019e156c29f85631e6a3ccc6ee802f04360d1c39687330e721f0c31e80c70afa0edc9978e19007e012c0f882cb09f23a8c47288191e5e11040b08460818f010c0598f1b1e6215c40ca80cf1bba086c06d81811e66158c063914322921c2408e84e90a71036e0488194819f02442c540b980263a92021cf31019e3b6411081951e3615c48a4932f04e24aec11983b70096036c70c804304a608340598655201637741a3872d0e7207c416587330f863cd479980c7276647b475188e51e5e03741fa80b919ed03760928d6d08b2058206dc1951e62033c76c82211e364524a3f40cf9e360bcc090819504aa419c11a82370802172c78d8f3101660bcc1118ddd03d60d1c39687930ae2031c010847107ae3cd406793370196073c06d80dd1d463cb42f88427093236fa0e7c2f30446065412a9067046a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d9459b4051803a00540c093611012094405e80bf0112021412480e50452088c2b9806f09424cc4028889702760ca430f886080df007400a818101ca46349b08a53044608a42b98251010a02fc05e806101b2117c780404980ce005400e8181231a4d8400f8a5b171629744668d830eca2d6c188834b04a2092405f80750942019c00a918d0db208a4111805111b604ac19484fd1f8900760339361002a01248d0801d00de2e2c4fc8a5d21f21edc3d987570ebe022c04c8b5b069608cc197929f05220a6c0f382d7167d02667f190570365022e8d09091002a0bcc17a863f03fe0dc45958801052246b45ad406f8132007403380150092468436c9361003e296c037851f1fbe1ecc3af808a8133007402491a126c2007c00a8a532542430a045d1a12122005417982f505f618fc0ff89ab14460dc459588010522500a037c01d00ce4d8400a806f003a468400a9361003e12fc04c806700c2027c2458491013618a423481cb0116136c5e44099803a019c00a804923421b649b0801f14b6018404c84bf1796526c529838922f207443ba848b1fba18a4234808b1792062c5cd409981461fe200ec049003e103c8a480dd23420834033936101ea037c00e80990e060744214847a81bf007c06e8067002a468436c936114b6216c28f87b90fa2175406f80e881eb012400f840f0b96430c06e8067002a468436c936114b6045442d851f0f721f442ea80e90b4603d208ac2fb135a4b8206ec28301ba03a603391a129d103761419361003e01248d08a5b00ce072c42d85a3253a1abc2d790152186015c46240498092019c9b080dd01d20a0c17d811513aa10344ce411581ba03a417d804905060bcc9b0801f2342296c10680670b6a02ec8bc8871211e278417389ac81eb2d5420280f5017503a608a80e9234201240339361003e296c42d811d8b6a40ca08ac0dd05e64d8400f91a114b601241068067147e2c4c4e482f915e203d41738afa81eb43e43da87cd1ffe137c07a40e981ba0bcc9b0801f2342296c024820d00ce005413c835904ea289407482f921f22bc43da8fff0f9a0b9c57d80f5867e18b4334812d0f22008c81e85a10c6a00b47ea40dda6c2007c8d08a5b00ce012436a80dd0a3e1ee43e88115050603d208ac7f901eb3fac26640dd81ba005410680e9003e296c24a89fb11462752074c35909be2892051c015211e0bec6fd406f85f645044d5404980ce46841068061002a01249338e6280934d8403391a10092064410692b303da0bd4051404981ca3964072820d26c2018400f8015034e285c13180e9209e4acc2628573215a295431f93150c4e012494c829b081e0ccc037816b24be04fc234809a81d3126c072c2f32342019c9b080a3892a027e00a89ab14460b644fc4067a7fa007c04f8067157a015c4fb4067813e007c0338aeb003e015c5104067813e03949b0801f002a03a451a83410146019c9e580f480cf045404f9361003e03a451a834100c2019c1a58e5c80cf0454051801f013e03a49b08a3501ca2c34556909d0456419c0338ac8822b027c9b0801f01d228d405192c50eda1d7c0728a5b002a41d49cd8aad205608ac1258075038e2b22051c09f003e03a44378061002a0bcc215863f022a41d40ff837103da2cac100829d105e02ac0078241229a22dc0514115813e007c9b080e9146a039400a90fd0ee61f449e585d481d303949b0801f14b60a0c074811505f626a405d834108cd0456141925281d3039406fc5a307ed02862d180ba802307dc008409f862250ec98e822300e6027c0cc81910342012446d897d0e36037c09c82c4813f50ec131831104464c742c1858726c2007c008800d0032027c0fb804d0142235419980e906964cc40a18fe881d3235405f826300c2007c00a869d24be217425687411d82110c58c8a0f26a24102050c25106960c441118011009a07dca1d824b04c6007c00a92050f4d0046039943b04c60c44111931d0b06161c9b0820b014220e409c863901d2004415282c1058a03fc1ca8a9881d301841aa882f002600f2039c31104464c74a1d858700c2007c00a863f03f601ca072c061003e005447f8bcf171203a41888229044603949d6863f03f6161c039c3711656214414e882f253202ac11e83cd00e5039600f801517124d8454183410622088c0f3822900c24b143b8876d0eae1d7c08a80e516a246945e2811d16d60d2c767411da05608ac9b3942e81cb23740728b2a81d3005400f8a1f00ae0602072d23516d5038e0e0840481bb137c26d840481b70c4492c40c193c20cf41b0407399be01ca055d0e5017200f2051c26310f5027617b8af880cf05a43fc89bf00ce2b42030d14500c1026600f88e10866007c40188cb002a296c4d3809909ce0d0411290ca811750240e8406181160184188801f081e028c00080b125264a9c04e904508e2501431e942f28de4e641f9829527ad027604592a7003e103c051929300c20c14000831127fa0bcc70791991f2a50bc4708803134e02649ae84328133007c00a85a305b2432a045c061060a0c4400f840f000202fc86f80391f6214ec29e854301164e54707919924f2066c06e84330d12107a045c01f081e4114a599279015620ba030c0010459007e03084091aa607240308409003e4a6414980010e39007e00f8409059901ae0bb8efa803f) (ReplayFast.packedGroup 6 0x849db422d80921f92110c04910ed087602493c282ff00840bf42178042190a108c0491e51083e0109370840b00847d5420180924d220ffc04910d5056e010815a83eb012482441f1809224d20f6c04911050166024805883d7012452b41e780423ab20f2c021116d078601085c683bb008444541cf8092431a0e6c04929390726024869e838f008443041b38092519a0d8c02110b904d60108134835b008442c41ab80921c320cfc049124d067602491fe8337012462c419780924d920cac02110950646024921e811f0124047418b809207320c4c049122905e6024891c82e701244a5416b809224fa0b2c04912750586024892082bf012449c415d809225b20a8c04912c9053e0248936828b0124486413f8042156209dc04912a904e60248922824f01244a441158092256a089c049129d0446024894c821b01244ab40f58092244a079c049123d03a6024893c81cf01244c940e5809225e206fc04912850376024890681b3012448440cd8092246a063c049122d030e024890a817f01244a340bd809224a205ac049120902c602489588157012448740a9809225d2051c0490825027e0248966813b01244c4409b8092250204cc049123100860248020811717c47d19290810b394410e8dac810301fc2b980c680ff095c33140718dc648dc81f908304b50146123839e8017002c20c4045836220340af834107be439a00ac40f0007000c2f286bf007d001600a80210282214a001c5e50b9e00140198073010a000c6fa80451be237dc29887cb0e0a01441d980b280071794019808500e63154108804b251e1cd4382807102d201440a7800322c2114c0404071806601cc02585e5010a084494787310f8e00142e78f6d062e3d7c0198091247101460b08217009600142e78d871a52362c7028d02800b0014019c0510bc9001603880050bca173c0398091010a00cc108803f009605840f18d8b1a061cc43e383171afa03cc6c284450bde078423a824b240a16b42df815c80e300140b08d288083010406686ee800b07942f2807100fe01cc0428df51ee608443d8804b0e6a1c5c0928451000a01e4775407180e201fe2f280eb002a05e48ff807f0caa022c1238f1b27ba15c41db8eb522ed022e6d485e480ff02cc62a8015114a075c048807e811311548f540718bca01cc042803f00e237dc6f580f3015237ba038c04b005a173c2af81e30e661f0c04491e70a6e16342c884250bca02140488c55002a38f48b082dd00e210c44a340898abe01cc025802d03c61cc43a585e5007e1594042809101d60ce462a80150042173c05980b7051e0df404482f3117209dc81c86e908aa0aac6b8408983ae0f3a042c251056638cc1cc407f920e044c9944073807632f40928d11007632f40398d130096332470487350e2e114492580d119ba00140a387330f861e745098d0b19ee14cc34086891a1a115421d84712462125a039ccc9007632f403f8cf7007632f40398441184501fe02580d119ba0acc67881251a1e195467480b306fe0f14957873280e7012c22d406f8736179a036c173039501a605a814f0221019e11994a5273d018619d82f304964d5c115918680bb039c10d93c88093002c061800b00a2002c6f9800b00ba012400580508093002c04480b10092002c79840499f620e9401d804880a336a401f40498ab636242208a70808b33246fa83e11be1009e7de846d04d5007ea0081ca803b3834135401183e63c72005c00b0c46002c1b2801126ba002a008c0110492002c05f80bd003a132c40493b526c2018400f80150db610bc7a5925b00fe05044b887a70cda01b40cb882e803b002c354825100d212ac7a54011821a002e005801104a202140448249017e02f4404801f081e01148f18263044215cc06c871b047e117c013801c808b50ec008401d808a4612008d361003a00444cd849500cd00468d0801d00222b049b0801f14b6012403782f300e64e6c781805080e72b0454a8359114501be8d0801d00222b049b0801f14b601240378f0327362a541ac85b50d4a0b9c4f0406f803a00444e191a11582002c024806726c2018400f87d7152a01bc4f084911fbe122c56e84bf052a1ff2037c8090c7e07fc1b88b2b053a0592008c06709be00441a0908f0396019c008834121f21ee43e89361003e468452d80490daa168c0e086af0ba500468d0801d071e019a005c00b06ae019ca74804900224d8400f835714b60ce4033866903823784202401186ae0d2c033849513c5002e9b0801f06ae296c1a583390092019c037808b05b2137c179908f04fa1d940058073044600444e382f715dd002e033833900de022c26f908f26c2007c1ab8a5b0eca012413e800b05b20bcc1a5801d00c22a241b0863f03fe0dc4595829d105e4e94055408b80de4d8400f835714b60d2c19c8067009200740458a270cd2038a045c3390092019c9b08311044600443eb8495133901be19c8049003a019c9b0806f14720c4411180110fae291a037c3390092019c02882f300de01cc11187d7002201d604e89d480df0ce4028834b06ae019c02486d5003a4d8400f89e1156204b44e181272322122c7da82950d29014600e80671fbe1374566806106221fb2024c01d00ce4d8400f80150302463452d804900a20d2c039807500de539a03ac01529c901be00a82d909be)) (q (ReplayFast.packedGroup 6 0x1154135806d090e022a034c003000a00442b2934500d101b6036818080d300140088029223250bc261865704e2064c2f5804b208900460148f4f00064ff40e4800300220604249848d04d618a4034945b001501a655c828702d500460018493092a12341358011011618a4a2d4029a7fa000c9388f951c1e001403480eb00122e0c9cd82bb056e020c124825110d208ac05380ff005101a67ca9149000649c405180031b1204940e44005800a4ab404080690dca31cc208823c80d301a4314800327fa465c1354081800a40fa036c02901e200aa034c0050cbd003e16080b905910016002800f05620924002800f05620ad40018235046602e41b581a71c0d01462b38294801f4ff4001800f00a208dc12282c90c5207948f581c90ae210f2028d3fd001e36a400192bb00a1016ea6f80de801f000c9fe800f05920d9412383392446468c0028291034a0724034824b103a08ac1bc805b00da02041408b5b14ba4ff48da8de1002102060ae80e50cd20c7417d8bd080db000c1428283017a05447f191b50021016e9fe81a50006060402d802a80d3003c91193fd034a000c1648365048e0ce48d180050936060401590af00b74ff4001807b025a19a40e48291063a1d8c3af871f0eda3f8c31a826b00b6057c06f87e1023207c202dd3fd000601ec0368180801f536c002d3fd000602a400282c5057e158c328861b010218a419c834b06c60b448a9882910c60bac3a081a1045609141b681a5039219940ad805b087e33fc0c0807b00522a740f88069001d001605493fd0006002400280cf0ac6186c15e808105a2093c414832f05d609e41158094819f02a400282c1048a0d8c0c8800911f2433a054c62306ca0b02002d1a300124ff4001824b04a24d64002822b046a08dc15e8565035a23e41ca829f012a21a42b980cf075e04fa04ac0eb003203fc1c38028800b094415e824b04564d648d1800901d64ff40018005093600a407f88f910d1001612882bd049608d49ac800927fa0e14002408b811602a414180e681170a041428b8680570584007c287145100167ca85fb00564c2c2208dd91d3e3b5440c82191a0207c2001c0910006011c1258003008e1e2c04585dd0f1a0b5412885850a9606c432784eb02de1b8c00292050c02003c08d8eb500020ffc359400f8f16000c2ee808b05aa1e348858017001e48142c2854b0362011c0b786e302f61dfc070408b808e177427586e3072a261c0c64089a47609aa031c373012a0d9a02dc655093618cc125404184ca20e2016c02f05e1004611f81eb2985001e1b18311000e36a41ab8245008200b40088051853a3c6a016c011008e3c6a008c0070caa010401682b7048a06746d4923323be4aec008835703550046028844c800f01040e580071e3a06cc0188f58800f01040e5802d056e016c0038d890516004202dc04100b600b40e580631e623d140f9803080c7072c0d9803924a2437c7d884550ab6018c1bd928d142605b2031c0311f01016e02082451c1e15dc10d8de68083018c736805b00c60ddc020802d056e00e492890df08aa351c9468e9714263a32031cda90082016c15b8d3f0caa4f2421b82ab1c89016e02d8db6808301046db804100b736a46d64041805a0adc1228191033a010402d828f0116018c10a80891a8d022e9ca8e130113022407b406380c61ec439680c90116022407b8a130426382a07bc565007242b4474928321721b0c1d7408b9c1e045c16582db082d016e0ce82b7005a01049e48d3f1ba6408439a8717052e04944ee8d9f01ee23a40688e44808319546158e6c805b0adc122819d067203f40ac808b03660a3c02d802d05720104109814b029235220a5c031023f00040594041880a374c0178213023e35240208d44823f374c0a480411c56107c41b8e7d023e3a4a0a4ce991c5a466473f8e11023f047c80f40419f7e1cb47cf80410d12134c71783c71d0101067df87310f8e302ca4a8e26805b36e46da8da71a4236c43cb81d5005a0e5c1ed8405029605240b18dbb0aba1a243a985ab093a1f1439e8f9f008208c4117920f07d2481c2dc87490ec609840e9831e82c719546db408b82c627746cf865511d211bc04583f882b303f415b81af1cd6058c0ac90d7158506be07e82b7048a06bc0ac82b903a2073469041d19ba600bc0f187310f8e07346a48d0305d234e20e6c125017506be15b80fd007209bc6a28db5086e0aac72440fd8396073407e81b31b520ea207ec2b9039a072c15b819d08de383407e841f1b4642b49fe847281fb11bc7068a2f01d206bc179834b06ae42f45548ab701fa2b720e6c1cb02b2073432a919925b206cc01841cd86ae072c0ac8245056e42f40e681b31b5200c48cc41cd8396056402e846f04d607440e690730dd24e8214ec0a320ce06aa045ce6f1ce234fc73581591b3e277472285fb0596022a024c049064500860108fc6853701241c542998092455214ac04926c50a4e02482fe84f7012413d428f8092522a0ecc04903b108e6010823881af012406b407b809201ea130c04904c100a60248028851b00848e7427f804223aa13ec049061109e6010842084ef008425e427580920a9a136c021089d09a60108ff2834b01240d2426380920dd212dc021237d095e024839c84ab01241c84247809214e2120c0490a4d08fe02487e6847b) (ReplayFast.packedGroup 6 0x1a60528067016a02ec27380a70b4601a406686cf0df608ac056807d09da09cc83380651e9902b603380b5067e139c05392d30fde1e1c36785a30df608ac0c4904d07cd0296a4d8144811b172c05680a70d9e019c05a9067218208ac37d814480d3019c0ff80b5293637840a2406780ce03540794067838602ec03380cd09b6029c2d18363015603bc3da87cd102205140528189020618a403487f9011a02e2034c2f32445019e1b180bb014e01ec07985a3262e1b948d88189018e138403480a50c7a05149cb8669132e02643f787e900ce04c43b5875f08360c84858946f02e208ac1de81dd020205fa063c485018d02961838069014e036405c85b5014a02ec270810f205a0262087c35109e23982052c0a701b216d405c80cd045a21c405d406981560cf40a280a7017601a4085408d826e457c36187f5054208cc87990cf011a3e62034d39b0171019e05386cf0156043c05a866719b6061c095813121ce108c0a280b9017a0bcc119806721e60d44034910903f202940f2825b2445043e1a0812f19b503be05380cd045a226a076d0dd0175010e02180ed0d29010e83d87b51ffe06f402180ef004501e603c810e8237000c7314017802e0eec9ac410786220d8c12480d504464d642b381070345045e833806481f700e407d410b8b4600c200ac0150535042600a827a81ff00540ec40fd802a060207bc01508f9039e00a927081cb005412a40e1802a3aaa06fc0152795034e00a821c819f005410840c5802a285a05ec015039102e600a819a816300540cb40a9802a162a053c01502f1028e00a8b10813f00544e9409d802a2cb2049c0150161024600a8b0281170054597407f802a2912038c01515ed01be00a889080d700544464065802a028a005c0150015013e00a8b1e808f00545984039806200e408f8047009b30ac0244047823e05da01cc11f008e00e44e28048808f011c66c80b307b6334c1458cd08093197c00a803900920e943bf8093000e14f429f827d09f63cdca7a81c51fa211ac12081a902661aec09a83ad0791011e01883e11d1d00ce00a804880633a5408f8e6e802b005402380331b3201fc01891b9009a1ba43bc85bd0b76022a026c3c10063005402380331b3200c40008070806300cc00a804701210056018803304a20ce4125822b0102072c00a82f31b324d649ae834b080a0c341c1876d0ebe43bc02a809d2056027a018c03322fd005603780470062013c6cc8065002a098c07d81cb009a0fbc736404d8062013407d876e809b013c0268d9902cd019603784070062013c2be80fb0c5500c6023803100de00cc966800100d500c60378047006636642e780a7000200c40328e95043e02dc12b40a7806602466cc807f80063992038c0031cf5011e03880471b320244001807f06b64acc0008e6280ff01fc027407180fe011c6cc85e900e23694409904480e301fc6cc807080ff011c2df807f0dc6178a04ac15f00ae02aa03fc0470b7e00cc16a80912721011e6a98033808e00ca037c04f0dc636647e680710b0a413c03f863f0cba17fc0374093814e00dc15b82948117079c32c40898b86167a041c5831d99020637080810c7a01dc987840a810304241fc4077817612545bb4063812e0312021c4df20f61ed43e68fff0f661d7c3df86d106de53e48d6812d12f619a47f180770d2617c4085806306d2024c021407b86ca01b631184cb00da22a492d406da57201b406a86230db61aa495b835f060a094414c819101a501b6001862300f642ac036407b80062304036c393009100461a5801080b707ac02d404589a2011200bc01706d501a600c834e80c300e4137402b861607f2013c1230e2900863288276803f1724010401d9f4202e2008d2ff1d9204fa004ce15209d00160ce82508007000c00293fd0355001600280090022029c9ac4011803e007400493fd002200140018305297e47b4013401f80124ff4001801e803b00249fe8003003a007e1a88274803b001432a800901aa0044182935906c60aec5b6861b0c520abc78e808d04920b447ca8237109a292c138886903423cdc62887fb02790026002806118d2004400f940f0106002436d905520d208dc1464009a7fa000c123801f000600449fe8009003a12fc0308005060a4e6c1258569034a3c7411b820f1f2a383c0c0802b00f61d9402d401f80c200249fe8011000a000c0348081003e11049cd824b00ba0724115806c81030504125401f800a000c00893fd00120074135846d00d20204044808b00c2007c125408b894e13b4149878c803f000c9fe800500d2072411a801100120074135846d011201841ec801e8113195c2e590670f1a237c11b823329950206002865700c2002400884b512be12946a985cb20ce1e3446f82330cfd01a6030935c803b11bc00e406180120184034800327fa072409286fc80d3001c0024061800a4e6c182800927fa0044001833904021b6c3118b830aa2132c9fb88810cda0b1c0348183011241e2004c00500120182034cf950ae245247e54061856e00a614a82508023001418280050022130c02580290006004400293fd030208b49cd8da926ba4d6403d824b048e00ac030822b1fc62af2014c0110aca01a416880030d860014261864f0caa195c01485eb0a5a1ab48548525031e07249e08da926ba353c125860b0456))) (q (q (ReplayFast.packedGroup 6 0x1ec0018068807f03f40b490270f7e1ddc0318003276100ee03d80fd01be016c0184023807e03f4033803b137e02341f589c30086266c87c80231366425481a800a8087070c01f403b807640bc01fc07b017a03dc018403b80f60ce401d8063017a019c0dd89c301fa03dc05d8169044900ee03d89c300ce03f41ae8349133626cc0ba80ba8017029c005803b00aa0204021849307424c3c31e803e8087002c4e4403f891a2c2a01dc047007600fc1a58042808f00ec00580a70222028c36a803f067203541a98a3f012204b467d8076807f015404081530016191201dc00b014e2c3a005c04700aa020401f806b0a3a002c01d804780d601bc1af807100ea011c03f804f148d01fe035806f06be01c403a804728a213745904075822a137c09c407180d601bc1af8055010201c403a8115027204ec16c82f302860d2c7649129038e08a203ac06b037e011c81387bf0eee01bc02a80810fa6237403a8a3b05ee267203ac06f00aa020446e804700d60d7ca28807480e301ac0df8047204e01bc1af834b00d61ed47ff8071091e0e82038c05501020c4403580470c520b240758071092a2754a28899c80e3045492b813880df01ac03d804280d701c458e807102fa01ac8d8806e80d701c458e807f008e01ac03884050d361db43af83410dca0154040831100f6155c0a68083027e022481580910696237411d8af31c620bdc04b408980aa02041888083029a04fc038807f008e01ac1a08691162a1a6c3ba876b04561bdc8518b1b04720f2c044407f822601c6038810d00aa0204188807f074218a408c80db116a049c000806702420bdc76a407f80e2124c0334071808e0a1c0388032807f0c4405a403b80aa020401f803b18460c449114071808e01ac86e82870376168c03d807100fe0e8404b811914760bdc929407f80d601c402390dd09262672038c047050e06ec02a808123620e84121833d01220c4409b834d1d92071c75e806f090a273a037c493074101ae03d811500a62752027c4db0805011e027807b008d013e027807f00d646c41d08493013d01ae04f808b0142013c03f868100860d4402a80ad0101013e04f804f00e20bdc03582d9011501ae04f805501021234249809d0f4a0e82027c06f00d6022c0278341028e027c36980930376015404081190742139407888dd03b60244334812d2606401414888b080df0154181808080d71a0402a808111ba010a027d0fd0eea0d0404981ef009d010e021849513a9010e04880ab0086024c035806f0149010e0539347012202cc060887910fa28fc19f804313910306334833d28a2038a059c0a7268e0244334819f016502ae0488669014e02ac0498111011a0cf4059c1c1022502ae05380910156028c19e80b30742013c45c82f3016b0d8c29540b38882015408380808157024405380ab0742135c0598491139102ce19e90cc815706f404886690a3a029c02a8081015601dc0e08339015b0c4429540ab867a0a1c45783ec814f0154a128080814b16dc03f409181222c0424a89c6812301ec5829323012228f48d883a10926271a048cafb012205cc86e8afc814312441d04055841a015204ad323012902360de81b900cd015604080550119025e4ea80ed133902360018113012601ec0858114810301ec54a80fd0006042c546401b80c610ac00d80c1115e2782039c983034501664c18248809743f43ba876b0e3e0d0427286670412055c2259136800301cc00086550119000604b8073240201646d480011f0a0294911818b0096075c05085492596029c0cc89d9010102860008059240201cc16280a500960b241a580a10d7247b405584790446039a055c2232089029e165854925960bf40cc89d90eb609646f240a180b201cc2b280a0814b016447c839524020b143728dd70c06261c90b40a184fe088c06240598622000c01c8058813304a41df4097861e0a2204ac00300650236111800301f501ce000920101c202cc0eb80671b5202dc039408180163b9203cc07b0232033c6f080b080af015402b806680d3034c018406380c6015404a4063800600cc07e807b1582057c0318aa5156605d451491b10655010e09686cf09be010a031c06306be2b02031c063071e2af48d58a2901fa057c03484c7010101a6a4d806395760cac0af80fd011a2ad40348abd00f646c45608a290cce018c040406981fa023455a815f012e000c36a806900f228a2034c0fd02be023455a89b5000616cc0da818500d1023600180fd1566023455e8099145206140858ac08133057c4da81b501fa05a481387b51ffe04bc0928154811b057c07e8ab302d201ec8d88ac1145207d42d184c70466046488a83bd07ca1e14851407980f20202034cab310e22b02033c0a5014e02ec05080cd00ce02d41108069013202348c0833927dd028603d80f32646023605d80a70b460284034809900ce02d40558341008a42ec05c808d01e90286034809900ce02d426980a480d3029c03d80f300d2036403380b5015a033499180ab0682028485f40ad80d201ec07980ad014e019c05a81ff004605141a4867d02860cd411590f90f661d1c44e80c3284a029c06c85b501ba000c0f4825c804743e43da87cd1ffe1ecc3af84df0cd20cfc8d68023207a0a44075860d06ae0b1a056c067016a02ac05c840c80d301a4052c07b01e5) (ReplayFast.packedGroup 5 0x351c94a8451134100460028016801b000c02e8d3f1c8a333c80993d48013015c00b400586220014004800d044600dc028400d84a20026004831100060034122822300be3c6c08b8009062200341118003048a017c73182290ae6001401b834b06c60d5c0728109011e067488b820b034a01e2006c34b06c60d5c0028009062208a41118013049600341338265046e0d5438d818b0aae071a006c003240a428438e40058622000c16282bf0132003400483570622088c114857300ca00140f08e6300423e2405c400d8622000c162822300123cc478d8005800642947dd84348007003400c800500220034000800300910066157802c8023003400280011a9e396400b400d800a0026000943a800b004401180050012003415782ad00ba403c81087330f860834001811b040e0062008c023000a0024006820d1c1e401c78e400d841a396424d80111f4209441248633039e0b22004c017062200240028023044607e400685ff0ac652ec09f400d80460b240118005044607dc00e4009802e00149cd8229055a0abc002802523da3ef49e690210e661f0c2b482270046092402085ed1e0e3d1c7c18f44800b001401182af055a403c81087330f86003400193c91cda002400cc0311cba005c4738e12801b0c44002c00500460034008c02d002e0b242b3849a801b00142d3822900460b242b182230ae600141ee800d00220ca4124400d85ca0b8c0ca8217010e0932002c00d0046001400e400d801a008c01682c8801b003415a8229044615cc2ff8563027e008c12880730491003611482230ae60064105800d004600a200cc0230592088c0fd801c8023082c00880192831008e15882b3004500b600b8e591d62158c05440238046001c013802d03be1ccc3ad803b2032008c122835701724aec83380651e35008e1558022804f086c04240238046403c01e802d03c6005c39982230eb600ec0e580af2032019c05b8d0122fe092c65d84510172009c065938e8077005c11190411ca234fc73887db05fa398c73482cb0405008e10680030109006e52d80b1019e03943b28108802b0e0c91e8014802f025401180530046005c00d91b1092603a200dc06300f603f40f681610036002c06990be8037008c031807b017e05840db8003007603a4082804b025a006a01dc02300c6005c03d80bf02c2000c01d809b008a059201dc07d091a05aa00dc09b2936053a00bd0590076008c03181b701fa01ec0b490270f661d1c001908f0672005c78181ed049208ac119825f0015005e0118063036e00ec0b4807b007e000c07e8043023a002c17b82f3008e005c00d404781fa0e042238aa28087)) (q (ReplayFast.packedGroup 3 0x88c01080238f52000a010c001004204840014021918622d200ec363069601ec00dc033003a094c00d400b8d7a002a00fc01f0015007612980fe80330c6c005401787c6002a001c0031bb10056833800a802307dc005400d84ca002a003c2370015001611a800a8007001400b8003000e0004013400780060014016865f0007000c10d8010800700c42af800301ae001c12882c70caa392c6a3803501a23efc39a87171cda09f4026814700c203e2003c0d70062157c00882f3000a0ce400382b906c60d5c017824b00c63efc11580150e5a1ccc3b680c90f861d7c00c80010019006600193951c9639b42f88039080a) (q (ReplayFast.packedGroup 2 0x142ab813f000e18fc02c91b4800b08a40018001000a001e0118222800b01b4015863f04da006a001c2290002007400282230016000c1988120800b0d8c000818b0446002c0029367002a1052002c22300220d8c122800d000a001c00982051631001e00382230b06000401e801704d100761148001003a) (ReplayFast.packedGroup 1 0x241889425000208a4001801f0032160c12489850446004400740018452000c2c385830002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28212 : (runProg 6 (evenMask 217) (s28212,get4 s28212 0) p28212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h118 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u34 := (R u44 (R u36 (R u4 Z1833 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3978,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R (R Z5023 u76 76) u102 102),Z961,Z961⟩,⟨Z2027,Z6155,Z2027,Z2027⟩,⟨(R u113 Z2952 113),(R (R (R Z7290 u52 52) u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4334 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1199,Z5186,Z1199,Z1199⟩,⟨Z2241,(R (R Z6591 u35 35) u52 52),Z2241,Z2241⟩,⟨Z3177,(R Z7545 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z502 90),Z4720,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1421 90),Z5450,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2395 u102 102),(R Z7000 u34 34),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3372,(R (R Z7688 u34 34) u35 35),Z3372,Z3372⟩⟩,⟨⟨Z721,(R Z4870 u102 102),Z721,Z721⟩,⟨Z1624,Z5735,Z1624,Z1624⟩,⟨(R u124 Z2678 124),(R Z7149 u52 52),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3670,(R (R Z7852 u52 52) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R Z5053 u76 76),Z1005,Z1005⟩,⟨Z2105,(R Z6231 u82 82),Z2105,Z2105⟩,⟨(R u124 Z3003 124),(R Z7385 u52 52),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4454,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1267 90),Z5244,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2318,(R Z6662 u52 52),Z2318,Z2318⟩,⟨(R Z3224 u118 118),(R Z7589 u34 34),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u44 Z569 44),Z4751,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1471,(R Z5480 u102 102),Z1471,Z1471⟩,⟨Z2494,(R (R Z7039 u82 82) u88 88),Z2494,Z2494⟩,⟨Z3458,(R (R Z7741 u34 34) u40 40),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),(R Z4910 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5808 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,(R (R Z7181 u40 40) u82 82),Z2764,Z2764⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4092 u76 76),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1065,(R Z5093 u102 102),Z1065,Z1065⟩,⟨Z2136,(R Z6378 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R Z7483 u52 52),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4526,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5267,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2349,(R Z6898 u52 52),Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R Z7617 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4779,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,Z5607,Z1516,Z1516⟩,⟨(R u113 Z2528 113),(R (R Z7086 u35 35) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3522,(R (R Z7764 u34 34) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z786 79),(R Z4934 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1892,Z5854,Z1892,Z1892⟩,⟨(R u127 Z2841 127),(R Z7219 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4168,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1154,(R Z5157 u102 102),Z1154,Z1154⟩,⟨Z2179,(R Z6539 u34 34),Z2179,Z2179⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z7518 u88 88),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4624,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨Z2365,(R Z6968 u52 52),Z2365,Z2365⟩,⟨(R u127 Z3294 127),(R (R Z7650 u34 34) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,Z4831,Z704,Z704⟩,⟨Z1542,(R Z5677 u102 102),Z1542,Z1542⟩,⟨(R u49 Z2550 49),(R Z7115 u52 52),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3591,(R Z7802 u40 40),Z3591,Z3591⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4990 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1944,Z6071,Z1944,Z1944⟩,⟨(R Z2906 u118 118),(R (R (R Z7255 u34 34) u82 82) u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3992,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,(R (R Z5028 u76 76) u102 102),Z967,Z967⟩,⟨Z2065,(R Z6163 u118 118),Z2065,Z2065⟩,⟨(R u113 Z2958 113),(R (R Z7313 u40 40) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4350,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1203 u22 22),Z5210,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6607,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3194,(R (R (R Z7550 u40 40) u88 88) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z512,(R Z4736 u76 76),Z512,Z512⟩,⟨(R u124 Z1427 124),Z5457,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2399 u102 102),(R Z7013 u52 52),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3392,(R (R Z7695 u34 34) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),(R Z4875 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1630,Z5747,Z1630,Z1630⟩,⟨(R u124 Z2691 124),(R (R Z7155 u40 40) u52 52),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3680⟩⟩,⟨⟨⟨Z35,Z4048,Z35,Z35⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5062,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z2110,(R Z6255 u34 34),Z2110,Z2110⟩,⟨(R u124 (R u90 Z3007 90) 124),(R (R Z7404 u40 40) u88 88),(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4480 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,Z5251,Z1287,Z1287⟩,⟨Z2328,(R Z6689 u52 52),Z2328,Z2328⟩,⟨(R Z3228 u118 118),(R (R Z7595 u34 34) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u44 (R u4 Z585 4) 44),Z4757,(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨Z1490,Z5493,Z1490,Z1490⟩,⟨(R Z2503 u108 108),(R (R Z7046 u40 40) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3465,(R (R Z7746 u34 34) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z757 79),(R Z4917 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1763 u102 102),(R Z5815 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2777 u22 22),(R Z7194 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4100 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5116,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2142,(R Z6399 u88 88),Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z7497 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4538,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5281 u102 102),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2353,(R (R Z6910 u40 40) u82 82),Z2353,Z2353⟩,⟨(R u127 Z3260 127),Z7629,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z678,Z4800,Z678,Z678⟩,⟨(R u86 Z1528 86),(R Z5624 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2532 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,(R (R Z7768 u34 34) u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z793 79),(R Z4955 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1897,Z5861,Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R (R Z7228 u34 34) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4208,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1174,(R Z5161 u102 102),Z1174,Z1174⟩,⟨(R Z2183 u108 108),(R Z6554 u34 34),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z7525 u34 34) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4636,Z455,Z455⟩,⟨Z1388,Z5307,Z1388,Z1388⟩,⟨Z2369,(R Z6975 u40 40),Z2369,Z2369⟩,⟨(R u127 Z3298 127),Z7663,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z708,Z4843,Z708,Z708⟩,⟨(R u86 Z1546 86),Z5692,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7128 u34 34) u35 35),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3602,(R (R Z7820 u40 40) u52 52),Z3602,Z3602⟩⟩,⟨⟨Z922,(R Z4999 u76 76),Z922,Z922⟩,⟨Z1977,(R Z6091 u52 52),Z1977,Z1977⟩,⟨(R Z2910 u88 88),(R (R (R Z7263 u35 35) u82 82) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R Z5039 u76 76),Z972,Z972⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6186 u82 82),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R Z7318 u88 88) u118 118),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨Z300,Z4359,Z300,Z300⟩,⟨Z1235,Z5218,Z1235,Z1235⟩,⟨(R u44 Z2255 44),Z6627,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3199,(R (R Z7562 u88 88) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4742 u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5461,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7020 u40 40) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7709 u52 52),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),Z4890,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),(R Z5798 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2707 49),(R Z7167 u52 52),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4064 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),Z5067,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2116,(R Z6310 u34 34),Z2116,Z2116⟩,⟨Z3018,Z7423,Z3018,Z3018⟩⟩,⟨⟨Z353,Z4496,Z353,Z353⟩,⟨(R u90 Z1320 90),Z5257,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2339,(R (R Z6703 u52 52) u118 118),Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z7604 u35 35),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4767,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,Z5507,Z1495,Z1495⟩,⟨(R u49 Z2510 49),(R Z7052 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3491,(R (R (R Z7751 u34 34) u40 40) u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z761 15),(R Z4924 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1811,Z5840,Z1811,Z1811⟩,⟨(R u63 Z2811 63),(R (R Z7207 u82 82) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4112 u76 76),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5131,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 Z2152 44),(R Z6454 u34 34),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3108 124),(R (R Z7502 u34 34) u88 88),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4552,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1345,Z5288,Z1345,Z1345⟩,⟨Z2357,(R (R Z6950 u35 35) u88 88),Z2357,Z2357⟩,⟨(R u63 Z3267 63),(R Z7640 u52 52),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z690,Z4806,Z690,Z690⟩,⟨(R u86 Z1534 86),Z5647,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2536 113),Z7099,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3557,(R (R Z7784 u35 35) u52 52),Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4962 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5915 u34 34),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2863,(R Z7234 u82 82),Z2863,Z2863⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4240,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),Z5174,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R (R Z6559 u34 34) u52 52),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R (R Z7530 u34 34) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z472,Z4652,Z472,Z472⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨Z2378,(R Z6985 u40 40),Z2378,Z2378⟩,⟨Z3323,(R (R Z7671 u40 40) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z713,(R Z4850 u102 102),Z713,Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5718 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R Z7133 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3616,(R (R Z7831 u40 40) u52 52),Z3616,Z3616⟩⟩,⟨⟨Z938,(R Z5005 u76 76),Z938,Z938⟩,⟨(R (R Z2002 u35 35) u40 40),(R Z6103 u82 82),(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z7274 u40 40) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,(R Z5046 u76 76),Z981,Z981⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6207 u40 40) u82 82),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u124 Z2994 124),(R (R Z7355 u34 34) u40 40),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u15 Z314 15),Z4428,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1260 u26 26),(R Z5238 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R (R Z6644 u40 40) u52 52),Z2295,Z2295⟩,⟨Z3213,(R (R Z7566 u88 88) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z555 79),(R Z4746 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,(R Z5475 u102 102),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7032 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R (R Z7733 u34 34) u35 35),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),Z4902,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R Z7172 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4080 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1057 86),Z5072,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2131,(R Z6358 u88 88),Z2131,Z2131⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7452 u34 34),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u4 Z370 4),Z4512,(R u4 Z370 4),(R u4 Z370 4)⟩,⟨(R u90 Z1327 90),Z5262,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2344,Z6889,Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z7609 u52 52),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4773,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,(R Z5599 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z7068 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R (R Z7756 u34 34) u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z765 15),(R Z4930 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1815 u100 100),Z5847,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2826 63),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z162 4),Z4148,(R u4 Z162 4),(R u4 Z162 4)⟩,⟨Z1135,Z5142,Z1135,Z1135⟩,⟨Z2169,(R (R Z6534 u34 34) u35 35),Z2169,Z2169⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z7509 u52 52) u88 88),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4608 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5294,Z1366,Z1366⟩,⟨Z2361,(R Z6955 u88 88),Z2361,Z2361⟩,⟨(R u63 Z3274 63),(R (R Z7645 u34 34) u40 40),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,Z4810,Z695,Z695⟩,⟨(R u90 Z1538 90),Z5657,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2540 113),(R Z7109 u35 35),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3582,(R (R (R Z7794 u35 35) u52 52) u118 118),Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4982 u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R Z6046 u88 88),Z1923,Z1923⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R (R Z7248 u34 34) u35 35) u82 82),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3842⟩⟩,⟨⟨⟨Z262,Z4325,Z262,Z262⟩,⟨Z1189,Z5179,Z1189,Z1189⟩,⟨(R Z2236 u108 108),(R Z6567 u34 34),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7538 u35 35) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4680,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1402,Z5442,Z1402,Z1402⟩,⟨Z2386,(R Z6995 u34 34),Z2386,Z2386⟩,⟨Z3335,Z7684,Z3335,Z3335⟩⟩,⟨⟨Z717,Z4856,Z717,Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5722 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z7142 u35 35) u52 52),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R Z7841 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z950,(R Z5009 u76 76),Z950,Z950⟩,⟨Z2009,(R Z6131 u34 34),Z2009,Z2009⟩,⟨(R u113 Z2940 113),(R (R Z7280 u52 52) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3980,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z964,(R (R Z5024 u76 76) u102 102),Z964,Z964⟩,⟨Z2028,(R Z6158 u52 52),Z2028,Z2028⟩,⟨(R u113 Z2953 113),(R (R Z7291 u52 52) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z273 u22 22),Z4338,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1200,Z5187,Z1200,Z1200⟩,⟨(R u44 Z2243 44),(R (R Z6595 u35 35) u118 118),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3182,(R (R Z7546 u40 40) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u90 Z504 90),Z4728,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1422 90),Z5451,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2396 u102 102),(R Z7001 u35 35),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3375,(R Z7689 u34 34),Z3375,Z3375⟩⟩,⟨⟨Z722,(R Z4871 u102 102),Z722,Z722⟩,⟨Z1627,Z5737,Z1627,Z1627⟩,⟨(R u124 Z2682 124),Z7151,(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5055 u76 76),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2107,(R Z6238 u88 88),Z2107,Z2107⟩,⟨(R u124 (R u90 Z3004 90) 124),(R Z7392 u52 52),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4456,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1268 90),Z5246,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2319,(R Z6663 u52 52),Z2319,Z2319⟩,⟨(R Z3225 u118 118),(R (R Z7590 u34 34) u40 40),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u4 Z579 4),Z4753,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1478,Z5481,Z1478,Z1478⟩,⟨Z2495,(R Z7041 u82 82),Z2495,Z2495⟩,⟨Z3460,(R Z7742 u34 34),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4912 u76 76) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5810 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2767,(R Z7184 u82 82),Z2767,Z2767⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4095 u76 76),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1075,Z5095,Z1075,Z1075⟩,⟨(R u44 Z2137 44),(R Z6386 u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3057 127),(R Z7489 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4528,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1337 90),(R Z5278 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2350,Z6900,Z2350,Z2350⟩,⟨(R u127 Z3254 127),(R Z7620 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4780,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5618 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),(R (R Z7088 u40 40) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3524,(R Z7765 u34 34),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z787 79),(R Z4936 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1893,Z5856,Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R (R Z7220 u40 40) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4172,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,(R Z5158 u102 102),Z1155,Z1155⟩,⟨Z2180,(R (R Z6543 u34 34) u40 40),Z2180,Z2180⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R (R Z7522 u34 34) u35 35) u88 88),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4628,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,Z5303,Z1381,Z1381⟩,⟨Z2366,Z6970,Z2366,Z2366⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7651 u34 34),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z705,Z4837,Z705,Z705⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5679 u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2569 113),(R Z7116 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3595,(R Z7805 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R Z887 u22 22),(R Z4991 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z6075 u40 40),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7256 u34 34) u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5029 u76 76),Z969,Z969⟩,⟨Z2066,(R Z6170 u82 82),Z2066,Z2066⟩,⟨Z2961,(R Z7314 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z287 86),Z4354,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1204 u22 22),Z5211,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2249 44),Z6615,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3195,(R (R Z7551 u40 40) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z513 15),(R Z4738 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u124 Z1429 124),Z5458,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2400 u102 102),(R Z7016 u40 40),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3393,(R Z7696 u34 34),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z732 15),Z4885,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1631,Z5751,Z1631,Z1631⟩,⟨(R Z2696 u100 100),(R (R Z7156 u40 40) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4052 u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z5064 u102 102),Z1023,Z1023⟩,⟨Z2112,Z6270,Z2112,Z2112⟩,⟨(R u90 Z3009 90),(R Z7407 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z344 79),Z4482,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1315 90),Z5253,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2329,(R Z6690 u52 52),Z2329,Z2329⟩,⟨(R Z3229 u118 118),(R Z7596 u34 34),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z618,(R Z4759 u102 102),Z618,Z618⟩,⟨Z1491,Z5495,Z1491,Z1491⟩,⟨Z2504,(R Z7047 u82 82),Z2504,Z2504⟩,⟨Z3467,(R Z7747 u34 34),Z3467,Z3467⟩⟩,⟨⟨Z758,(R Z4918 u76 76),Z758,Z758⟩,⟨Z1808,Z5820,Z1808,Z1808⟩,⟨(R Z2778 u22 22),(R (R Z7203 u82 82) u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4104 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5118 u102 102),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2146,(R Z6410 u34 34),Z2146,Z2146⟩,⟨(R u124 Z3099 124),(R (R Z7498 u52 52) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z406,Z4540,Z406,Z406⟩,⟨Z1341,(R Z5282 u102 102),Z1341,Z1341⟩,⟨Z2354,(R (R Z6914 u52 52) u82 82),Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z7631 u52 52),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z684,Z4801,Z684,Z684⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5634,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2533 113),(R Z7094 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3547,(R (R Z7774 u35 35) u118 118),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4957 u76 76) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1911,Z5863,Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R (R Z7229 u35 35) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z5162 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2185 u108 108),(R Z6555 u34 34),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7527 u34 34) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,Z4638,Z459,Z459⟩,⟨Z1389,Z5309,Z1389,Z1389⟩,⟨Z2370,Z6978,Z2370,Z2370⟩,⟨(R u127 Z3299 127),(R Z7664 u52 52),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,Z4845,Z710,Z710⟩,⟨Z1553,Z5702,Z1553,Z1553⟩,⟨Z2594,(R Z7129 u34 34),Z2594,Z2594⟩,⟨Z3613,(R (R Z7827 u40 40) u52 52),Z3613,Z3613⟩⟩,⟨⟨Z934,(R Z5001 u76 76),Z934,Z934⟩,⟨(R (R Z1998 u35 35) u40 40),(R Z6095 u118 118),(R (R Z1998 u35 35) u40 40),(R (R Z1998 u35 35) u40 40)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7265 u40 40) u82 82),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z5041 u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6194 u34 34) u82 82),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7319 u88 88),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z305 15),Z4360,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1247,Z5219,Z1247,Z1247⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6631 u40 40),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3200,(R Z7563 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R Z4743 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u124 Z1438 124),Z5463,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7021 u40 40),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R Z7714 u40 40),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),Z4891,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),(R Z5799 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),(R Z7168 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4072 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1051 86),Z5068,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,(R Z6311 u34 34),Z2121,Z2121⟩,⟨(R u63 Z3031 63),(R Z7437 u40 40),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u4 Z354 4),Z4498,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u90 Z1321 90),(R Z5259 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2340,(R Z6707 u52 52),Z2340,Z2340⟩,⟨(R u63 Z3242 63),(R Z7605 u40 40),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4769,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨(R u49 Z2511 49),(R Z7054 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3493,(R (R (R Z7752 u34 34) u40 40) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z762 15),(R Z4925 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),Z5843,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R (R (R Z7208 u40 40) u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),(R Z4120 u76 76),(R u36 (R u4 Z159 4) 36),(R u36 (R u4 Z159 4) 36)⟩,⟨Z1129,Z5135,Z1129,Z1129⟩,⟨Z2155,(R Z6455 u34 34),Z2155,Z2155⟩,⟨(R u124 Z3110 124),(R (R Z7505 u40 40) u88 88),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4592 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5289,Z1355,Z1355⟩,⟨Z2358,(R Z6951 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R Z7641 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z692,Z4807,Z692,Z692⟩,⟨(R u86 Z1535 86),Z5651,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2537 113),(R Z7100 u40 40),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3559,(R (R Z7785 u35 35) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4963 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),Z6030,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z7235 u52 52) u82 82),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3830⟩⟩,⟨⟨⟨Z244,Z4242,Z244,Z244⟩,⟨Z1181,Z5175,Z1181,Z1181⟩,⟨(R u44 Z2193 44),(R (R Z6562 u34 34) u118 118),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3154 127),(R (R Z7533 u35 35) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4656,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1394,(R Z5434 u102 102),Z1394,Z1394⟩,⟨Z2380,(R (R Z6992 u34 34) u35 35),Z2380,Z2380⟩,⟨Z3324,(R Z7672 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z714,Z4852,Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5719 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z7134 u34 34) u52 52),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3617,(R (R Z7832 u40 40) u118 118),Z3617,Z3617⟩⟩,⟨⟨Z939,(R Z5006 u76 76),Z939,Z939⟩,⟨Z2004,Z6106,Z2004,Z2004⟩,⟨(R u49 Z2927 49),(R (R (R Z7275 u40 40) u52 52) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z5047 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2083,(R Z6211 u82 82),Z2083,Z2083⟩,⟨(R u124 (R u90 Z2995 90) 124),(R (R Z7359 u34 34) u52 52),(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4436 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1262 90),Z5240,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,(R (R Z6647 u40 40) u118 118),Z2300,Z2300⟩,⟨Z3215,Z7572,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),(R Z4747 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,(R Z5476 u102 102),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7034 u52 52) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,(R (R (R Z7734 u34 34) u35 35) u40 40),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),(R Z4904 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5804 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4086 u76 76) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1058 86),Z5089,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2133,(R (R Z6362 u34 34) u88 88),Z2133,Z2133⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7470 u40 40),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4518 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1330 90),Z5263,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2345,(R Z6891 u34 34),Z2345,Z2345⟩,⟨(R u127 Z3250 127),Z7611,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4775 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,Z5601,Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R Z7072 u34 34),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,(R (R Z7757 u34 34) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z766 15),(R Z4931 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z5849,Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R (R Z7214 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3762⟩⟩,⟨⟨⟨Z194,(R Z4156 u102 102),Z194,Z194⟩,⟨Z1136,Z5144,Z1136,Z1136⟩,⟨Z2170,(R (R Z6535 u34 34) u35 35),Z2170,Z2170⟩,⟨(R u124 Z3119 124),(R Z7511 u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4610 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5295,Z1369,Z1369⟩,⟨Z2362,(R Z6961 u34 34),Z2362,Z2362⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7646 u34 34),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z696,Z4812,Z696,Z696⟩,⟨(R u90 Z1539 90),Z5660,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2541,Z7110,Z2541,Z2541⟩,⟨Z3585,(R (R Z7795 u35 35) u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4984 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,(R Z6062 u34 34),Z1932,Z1932⟩,⟨(R (R Z2885 u40 40) u52 52),(R (R Z7249 u34 34) u82 82),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,Z3847⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4326,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1190,Z5180,Z1190,Z1190⟩,⟨(R Z2237 u108 108),(R (R Z6576 u35 35) u40 40),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7539 u40 40) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4684,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1411,Z5443,Z1411,Z1411⟩,⟨Z2387,(R Z6997 u34 34),Z2387,Z2387⟩,⟨Z3341,(R (R Z7685 u52 52) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z718,Z4858,Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5724 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7144 u35 35),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3661,(R (R Z7849 u52 52) u118 118),Z3661,Z3661⟩⟩,⟨⟨Z951,(R Z5011 u76 76),Z951,Z951⟩,⟨Z2010,Z6138,Z2010,Z2010⟩,⟨(R u113 Z2943 113),(R Z7282 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z965,(R (R Z5025 u76 76) u102 102),Z965,Z965⟩,⟨Z2029,(R Z6159 u52 52),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R Z7308 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4342,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1201,Z5189,Z1201,Z1201⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6599 u35 35),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3185,(R (R Z7548 u40 40) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u90 Z505 90),(R Z4733 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5453,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2397,(R (R Z7006 u35 35) u52 52),Z2397,Z2397⟩,⟨Z3378,(R Z7693 u34 34),Z3378,Z3378⟩⟩,⟨⟨Z723,(R Z4872 u102 102),Z723,Z723⟩,⟨Z1628,Z5739,Z1628,Z1628⟩,⟨(R u124 Z2684 124),(R Z7152 u40 40),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5058,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2108,Z6242,Z2108,Z2108⟩,⟨(R u124 Z3005 124),(R (R Z7395 u52 52) u118 118),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4468,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1271 90),Z5247,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2326,(R Z6667 u118 118),Z2326,Z2326⟩,⟨Z3226,(R Z7591 u34 34),Z3226,Z3226⟩⟩,⟨⟨(R u44 (R u4 Z580 4) 44),Z4755,(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,⟨Z1482,Z5490,Z1482,Z1482⟩,⟨(R Z2501 u108 108),(R (R Z7043 u34 34) u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3462,(R Z7744 u34 34),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z754 79),(R Z4914 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5811 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2775 u22 22),(R (R Z7185 u52 52) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4096 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1110 86),Z5099,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2139 44),(R (R Z6390 u52 52) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3061 127),(R (R Z7491 u34 34) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4532,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5279 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2351,(R Z6905 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3257 127),Z7622,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,Z4781,Z669,Z669⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5621 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),(R Z7091 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3525,(R (R (R Z7766 u34 34) u52 52) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z788 79),(R Z4953 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1894,Z5857,Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z7226 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4194,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R Z5159 u102 102),Z1167,Z1167⟩,⟨Z2181,(R Z6546 u34 34),Z2181,Z2181⟩,⟨Z3124,(R (R Z7523 u34 34) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4630,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,Z5304,Z1382,Z1382⟩,⟨Z2367,(R Z6972 u34 34),Z2367,Z2367⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7653 u35 35) u40 40),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z706,Z4838,Z706,Z706⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5689,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2570 113),(R Z7118 u34 34),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3596,(R Z7812 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4993 u76 76) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1948 u40 40),Z6079,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R Z7258 u35 35) u40 40) u82 82),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,(R Z5031 u76 76),Z970,Z970⟩,⟨Z2076,(R Z6175 u82 82),Z2076,Z2076⟩,⟨Z2965,(R Z7316 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z290 86),Z4357,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1205 u22 22),(R Z5213 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6619 u52 52),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3196,(R (R Z7554 u52 52) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z517 15),(R Z4739 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1431 90),Z5459,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7018 u40 40),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R Z7701 u35 35),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),Z4886,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),(R Z5789 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2700,(R Z7157 u40 40),Z2700,Z2700⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4054 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1037,Z5065,Z1037,Z1037⟩,⟨Z2113,(R Z6282 u52 52),Z2113,Z2113⟩,⟨(R u90 Z3010 90),(R (R Z7409 u88 88) u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4484,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1317 90),Z5254,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2330,(R Z6691 u52 52),Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R Z7599 u35 35),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4762,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,Z5496,Z1493,Z1493⟩,⟨(R Z2505 u108 108),(R (R Z7050 u52 52) u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3488,(R (R Z7748 u34 34) u40 40),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z759 15),(R Z4920 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,Z5823,Z1809,Z1809⟩,⟨(R Z2779 u22 22),(R (R (R Z7205 u34 34) u82 82) u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4106 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5124,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u44 Z2148 44),(R Z6411 u34 34),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u124 Z3101 124),(R Z7500 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4542,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R Z5284 u102 102),Z1343,Z1343⟩,⟨Z2355,(R Z6929 u52 52),Z2355,Z2355⟩,⟨(R u127 Z3263 127),(R Z7632 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,Z4802,Z688,Z688⟩,⟨(R u90 Z1532 90),Z5635,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),(R Z7097 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,(R (R Z7778 u35 35) u40 40),Z3553,Z3553⟩⟩,⟨⟨(R Z810 u76 76),(R Z4959 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1913,Z5865,Z1913,Z1913⟩,⟨Z2855,(R Z7230 u82 82),Z2855,Z2855⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4212,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z5164 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2186 u108 108),(R (R Z6557 u34 34) u52 52),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z7528 u34 34) u52 52) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z460,Z4646,Z460,Z460⟩,⟨Z1390,Z5311,Z1390,Z1390⟩,⟨Z2375,(R Z6980 u118 118),Z2375,Z2375⟩,⟨(R u127 Z3300 127),Z7666,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z711,Z4846,Z711,Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5706,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z7130 u34 34) u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3614,(R (R Z7828 u40 40) u118 118),Z3614,Z3614⟩⟩,⟨⟨Z935,(R (R Z5003 u76 76) u102 102),Z935,Z935⟩,⟨(R (R Z1999 u35 35) u40 40),Z6099,(R (R Z1999 u35 35) u40 40),(R (R Z1999 u35 35) u40 40)⟩,⟨Z2912,(R (R Z7269 u52 52) u82 82),Z2912,Z2912⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z5043 u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2080 u102 102),(R (R Z6195 u34 34) u82 82),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2990 u26 26),(R Z7340 u52 52),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4366,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1248,Z5221,Z1248,Z1248⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6639 u40 40),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3201,(R (R (R Z7564 u52 52) u88 88) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R Z4744 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R Z5473 u102 102),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7024 u52 52),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R (R Z7715 u40 40) u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),Z4893,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,(R Z5801 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2738 113),(R (R Z7170 u52 52) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4076 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1052 86),Z5069,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,(R Z6350 u88 88),Z2122,Z2122⟩,⟨(R u63 Z3036 63),(R (R Z7446 u34 34) u40 40),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z356,Z4500,Z356,Z356⟩,⟨(R u90 Z1324 90),Z5260,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2342,(R Z6711 u118 118),Z2342,Z2342⟩,⟨(R u63 Z3247 63),Z7606,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4771,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,(R Z5589 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R Z7058 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R (R Z7753 u34 34) u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z763 15),(R Z4926 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),Z5844,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),(R (R Z7211 u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z4124,(R u36 (R u4 Z160 4) 36),(R u36 (R u4 Z160 4) 36)⟩,⟨Z1130,(R Z5139 u102 102),Z1130,Z1130⟩,⟨Z2167,(R Z6494 u34 34),Z2167,Z2167⟩,⟨(R u124 Z3112 124),(R Z7506 u88 88),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4596 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,Z5292,Z1356,Z1356⟩,⟨Z2359,(R (R Z6952 u40 40) u88 88),Z2359,Z2359⟩,⟨(R u63 Z3272 63),(R (R Z7643 u34 34) u35 35),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,Z4808,Z693,Z693⟩,⟨Z1536,(R Z5654 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2538 113),(R Z7104 u52 52),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3561,(R (R Z7791 u35 35) u52 52),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),Z6031,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2882 u40 40) u52 52),(R Z7237 u82 82),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,Z3831⟩⟩,⟨⟨⟨Z247,Z4318,Z247,Z247⟩,⟨Z1187,Z5177,Z1187,Z1187⟩,⟨Z2229,(R (R Z6563 u34 34) u118 118),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R (R Z7536 u35 35) u52 52) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4662,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1399,Z5436,Z1399,Z1399⟩,⟨Z2381,(R Z6993 u34 34),Z2381,Z2381⟩,⟨Z3325,Z7674,Z3325,Z3325⟩⟩,⟨⟨Z715,Z4853,Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5720 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z7135 u34 34) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,(R Z7837 u52 52),Z3618,Z3618⟩⟩,⟨⟨Z948,(R Z5007 u76 76),Z948,Z948⟩,⟨Z2006,(R Z6114 u88 88),Z2006,Z2006⟩,⟨(R u49 Z2930 49),(R (R (R Z7276 u40 40) u82 82) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z5050 u76 76),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2084,(R Z6219 u82 82),Z2084,Z2084⟩,⟨(R u90 Z2998 90),(R Z7361 u34 34),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z328 79),Z4438,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1264 90),Z5241,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2303,(R Z6651 u40 40),Z2303,Z2303⟩,⟨Z3219,(R Z7581 u40 40),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z557 79),(R Z4748 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1469,(R Z5477 u102 102),Z1469,Z1469⟩,⟨Z2454,(R Z7035 u52 52),Z2454,Z2454⟩,⟨Z3452,(R (R (R Z7738 u34 34) u35 35) u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),(R Z4906 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5806 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7176 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3730⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4087 u76 76) u102 102),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u86 Z1059 86),Z5090,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2134,(R (R Z6363 u34 34) u88 88),Z2134,Z2134⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7473 u40 40),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z383,(R Z4520 u102 102),Z383,Z383⟩,⟨(R u90 Z1333 90),Z5264,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2347,(R Z6894 u40 40),Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z7612 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4777,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,Z5604,Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R Z7083 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,(R Z7758 u34 34),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z767 15),(R Z4932 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z5851,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z7217 u34 34) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4158,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1151,Z5145,Z1151,Z1151⟩,⟨Z2171,(R (R Z6536 u34 34) u35 35),Z2171,Z2171⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z7512 u34 34) u88 88),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4612 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5297,Z1370,Z1370⟩,⟨Z2363,(R Z6964 u40 40),Z2363,Z2363⟩,⟨(R u127 Z3292 127),(R Z7648 u34 34),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z697,Z4826,Z697,Z697⟩,⟨(R u86 Z1540 86),(R Z5673 u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2546 49),(R Z7111 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3586,(R (R Z7796 u35 35) u118 118),Z3586,Z3586⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4987 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,(R Z6063 u34 34),Z1933,Z1933⟩,⟨Z2891,(R (R (R Z7250 u34 34) u40 40) u82 82),Z2891,Z2891⟩,Z3848⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4327,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1191,Z5182,Z1191,Z1191⟩,⟨(R Z2238 u108 108),(R Z6587 u35 35),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7542 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4692,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5445 u102 102),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2390,(R (R Z6998 u34 34) u52 52),Z2390,Z2390⟩,⟨Z3352,(R Z7686 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z719,(R Z4868 u102 102),Z719,Z719⟩,⟨Z1606,Z5732,Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R Z7145 u40 40),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3666,(R Z7850 u52 52),Z3666,Z3666⟩⟩,⟨⟨Z952,(R (R Z5021 u76 76) u102 102),Z952,Z952⟩,⟨Z2024,Z6139,Z2024,Z2024⟩,⟨(R u113 Z2946 113),(R (R Z7287 u52 52) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z3938 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R (R Z5026 u76 76) u102 102),Z966,Z966⟩,⟨Z2064,(R Z6162 u118 118),Z2064,Z2064⟩,⟨(R u113 Z2956 113),(R (R Z7310 u34 34) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4348,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1202,Z5191,Z1202,Z1202⟩,⟨(R u44 Z2246 44),(R Z6603 u40 40),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3188,(R (R (R Z7549 u40 40) u52 52) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R Z507 u76 76),(R Z4734 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1425,(R Z5455 u102 102),Z1425,Z1425⟩,⟨(R Z2398 u102 102),(R Z7009 u40 40),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3380,(R (R Z7694 u34 34) u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z726 15),(R Z4873 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1629,Z5740,Z1629,Z1629⟩,⟨(R u124 Z2688 124),(R Z7154 u40 40),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4046,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z5061,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z2109,(R Z6254 u34 34),Z2109,Z2109⟩,⟨(R u124 (R u90 Z3006 90) 124),(R Z7403 u88 88),(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4472,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,(R Z5249 u102 102),Z1277,Z1277⟩,⟨Z2327,Z6670,Z2327,Z2327⟩,⟨(R Z3227 u118 118),(R (R Z7594 u34 34) u52 52),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u44 Z581 44),Z4756,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1483,Z5491,Z1483,Z1483⟩,⟨(R Z2502 u108 108),(R Z7045 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3464,(R (R Z7745 u34 34) u52 52),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z755 79),(R Z4915 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5813 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2776 u22 22),(R (R Z7188 u82 82) u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4098 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5101,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2140 44),(R Z6398 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3062 127),(R (R Z7494 u40 40) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4536,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5280 u102 102),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2352,(R (R Z6907 u34 34) u82 82),Z2352,Z2352⟩,⟨(R u127 Z3259 127),(R Z7627 u52 52),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4783,Z671,Z671⟩,⟨(R u90 Z1527 90),(R Z5622 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2531 113),(R (R Z7092 u52 52) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,(R (R Z7767 u34 34) u52 52),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z792 79),(R Z4954 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1896,Z5859,Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R Z7227 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4202,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R Z5160 u102 102),Z1168,Z1168⟩,⟨Z2182,(R Z6547 u34 34),Z2182,Z2182⟩,⟨(R u63 Z3127 63),(R (R (R Z7524 u34 34) u40 40) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4634,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,Z5306,Z1387,Z1387⟩,⟨Z2368,Z6974,Z2368,Z2368⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7659 u35 35),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z707,(R Z4840 u102 102),Z707,Z707⟩,⟨(R u90 Z1545 90),Z5690,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2575 113),(R Z7125 u52 52),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3598,(R Z7816 u52 52),Z3598,Z3598⟩⟩,⟨⟨Z917,(R Z4995 u76 76),Z917,Z917⟩,⟨(R (R Z1950 u34 34) u40 40),Z6087,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R (R Z7262 u35 35) u52 52) u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z5038 u76 76),Z971,Z971⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z6178 u82 82) u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2987 u26 26) u60 60),(R (R Z7317 u52 52) u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R Z295 u102 102),Z4358,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1208 u22 22),Z5215,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6623 u118 118),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3197,(R (R Z7561 u52 52) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R Z4740 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u124 (R u90 Z1433 90) 124),Z5460,(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7019 u40 40) u52 52),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R (R Z7702 u35 35) u52 52),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4889,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),(R Z5796 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),(R Z7160 u52 52),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4062 u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1046 u22 22),Z5066,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2115,Z6290,Z2115,Z2115⟩,⟨(R u90 Z3011 90),(R Z7410 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z349,Z4492,Z349,Z349⟩,⟨(R u90 Z1318 90),Z5255,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2331,(R Z6695 u118 118),Z2331,Z2331⟩,⟨(R u63 Z3238 63),(R Z7601 u35 35),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4765,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,Z5503,Z1494,Z1494⟩,⟨(R u49 Z2509 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3489,(R (R Z7750 u34 34) u40 40),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z760 15),(R Z4922 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1810,Z5839,Z1810,Z1810⟩,⟨Z2806,(R (R (R Z7206 u35 35) u82 82) u88 88),Z2806,Z2806⟩,Z3749⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4108 u76 76),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5129 u102 102),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u44 Z2149 44),Z6451,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u124 Z3106 124),(R Z7501 u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u1 Z411 1),Z4544,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1344,Z5285,Z1344,Z1344⟩,⟨Z2356,(R (R Z6949 u34 34) u88 88),Z2356,Z2356⟩,⟨(R u63 Z3266 63),(R Z7633 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R Z4804 u102 102),Z689,Z689⟩,⟨(R u90 Z1533 90),Z5639,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),(R Z7098 u35 35),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3555,(R (R (R Z7779 u35 35) u40 40) u52 52),Z3555,Z3555⟩⟩,⟨⟨Z811,(R Z4960 u76 76),Z811,Z811⟩,⟨Z1917,Z5870,Z1917,Z1917⟩,⟨Z2859,(R (R Z7231 u40 40) u82 82),Z2859,Z2859⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4238,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),Z5173,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2188 u108 108),(R (R Z6558 u34 34) u52 52),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z7529 u34 34) u88 88) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z470,Z4648,Z470,Z470⟩,⟨Z1392,Z5431,Z1392,Z1392⟩,⟨Z2377,Z6981,Z2377,Z2377⟩,⟨Z3317,(R Z7667 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z712,Z4848,Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5717 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R Z7131 u34 34),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3615,(R Z7829 u40 40),Z3615,Z3615⟩⟩,⟨⟨Z937,(R Z5004 u76 76),Z937,Z937⟩,⟨(R Z2001 u40 40),(R Z6102 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z7272 u40 40) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4020,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z5044 u76 76),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2081 u100 100),(R Z6203 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z7346 u40 40),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z309 15),Z4424,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1259 u26 26),Z5235,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z6643 u40 40) u52 52),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3209,(R (R Z7565 u52 52) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R Z4745 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R Z5474 u102 102),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7031 u52 52),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R Z7727 u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),Z4898,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7171 u52 52),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4078 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1053 86),Z5070,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2130,(R Z6354 u88 88),Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R (R Z7450 u34 34) u52 52),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u4 Z365 4),Z4502,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨(R u90 Z1326 90),Z5261,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2343,(R Z6884 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3248 127),Z7608,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4772,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z5595,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z7065 u52 52),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,(R Z7755 u34 34),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4928 u76 76) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1814 u100 100),Z5846,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2824 63),(R (R (R Z7212 u52 52) u82 82) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z4130,(R u36 (R u4 Z161 4) 36),(R u36 (R u4 Z161 4) 36)⟩,⟨Z1132,Z5141,Z1132,Z1132⟩,⟨Z2168,(R Z6495 u34 34),Z2168,Z2168⟩,⟨(R u124 Z3115 124),(R Z7508 u88 88),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4600 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z5293,Z1362,Z1362⟩,⟨Z2360,(R Z6953 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3273 63),(R Z7644 u34 34),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,Z4809,Z694,Z694⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5656,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2539 113),(R Z7108 u34 34),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3575,(R (R Z7792 u35 35) u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4979 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),(R Z6035 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2883 u40 40),(R (R Z7238 u34 34) u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3832⟩⟩,⟨⟨⟨Z249,Z4322,Z249,Z249⟩,⟨Z1188,Z5178,Z1188,Z1188⟩,⟨Z2230,(R Z6566 u34 34),Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R (R (R Z7537 u35 35) u88 88) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4676,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1400,Z5440,Z1400,Z1400⟩,⟨Z2384,(R (R Z6994 u34 34) u40 40),Z2384,Z2384⟩,⟨Z3326,(R Z7682 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z716,Z4855,Z716,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5721 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7136 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3619,(R (R Z7840 u52 52) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z949,(R Z5008 u76 76),Z949,Z949⟩,⟨Z2007,(R Z6130 u34 34),Z2007,Z2007⟩,⟨(R u49 Z2932 49),(R (R Z7277 u40 40) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z5051 u76 76),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2104,(R (R Z6223 u52 52) u82 82),Z2104,Z2104⟩,⟨(R u90 Z3001 90),(R Z7374 u52 52),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4448,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1265 90),Z5243,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2317,Z6659,Z2317,Z2317⟩,⟨Z3222,(R (R Z7588 u34 34) u35 35),Z3222,Z3222⟩⟩,⟨⟨(R Z562 u76 76),(R Z4750 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,(R Z5478 u102 102),Z1470,Z1470⟩,⟨(R Z2478 u40 40),(R Z7037 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3456,(R (R (R Z7739 u34 34) u35 35) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z750 79),(R Z4909 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2750 u118 118),(R (R Z7178 u34 34) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R (R Z4088 u76 76) u102 102),Z88,Z88⟩,⟨Z1063,Z5091,Z1063,Z1063⟩,⟨Z2135,(R (R Z6373 u40 40) u88 88),Z2135,Z2135⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7476 u52 52),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z394,Z4524,Z394,Z394⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5265,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2348,Z6897,Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z7614 u40 40),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4778,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,Z5605,Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R (R Z7085 u34 34) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R (R Z7763 u34 34) u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z768 15),(R Z4933 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1873,Z5853,Z1873,Z1873⟩,⟨(R u127 Z2840 127),(R (R Z7218 u35 35) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4160,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1153,Z5147,Z1153,Z1153⟩,⟨Z2172,(R Z6538 u34 34),Z2172,Z2172⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R Z7515 u40 40) u88 88),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4620 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5299,Z1375,Z1375⟩,⟨Z2364,Z6965,Z2364,Z2364⟩,⟨(R u127 Z3293 127),(R (R Z7649 u34 34) u52 52),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,(R Z4829 u102 102),Z702,Z702⟩,⟨(R u86 Z1541 86),(R Z5676 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2548 49),Z7114,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,(R Z7799 u40 40),Z3589,Z3589⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4988 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1934,(R Z6067 u35 35),Z1934,Z1934⟩,⟨Z2902,(R (R (R Z7254 u34 34) u52 52) u82 82),Z2902,Z2902⟩,Z3849⟩⟩,⟨⟨⟨(R Z271 u22 22),Z4328,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1192,Z5183,Z1192,Z1192⟩,⟨(R Z2240 u108 108),(R (R Z6590 u35 35) u52 52),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R (R Z7544 u88 88) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u90 Z495 90),Z4710,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1420 u26 26) u60 60),Z5447,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2393,(R (R Z6999 u34 34) u118 118),Z2393,Z2393⟩,⟨Z3357,(R Z7687 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z720,(R Z4869 u102 102),Z720,Z720⟩,⟨Z1617,Z5734,Z1617,Z1617⟩,⟨Z2645,Z7148,Z2645,Z2645⟩,⟨Z3668,(R Z7851 u118 118),Z3668,Z3668⟩⟩,⟨⟨Z960,(R (R Z5022 u76 76) u102 102),Z960,Z960⟩,⟨Z2025,Z6147,Z2025,Z2025⟩,⟨(R u113 Z2947 113),(R (R Z7288 u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3976 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28212 ok28212)
