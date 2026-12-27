import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s17245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135007169977434136) (lf 90117) (lf 90117)) (node (lf 129205167022219) (lf 1044946171204460618) (lf 129205167022219) (lf 129205167022219)) (lf 1810589) (lf 3244363)) (node (node (lf 5033517067) (lf 9297978760649094119464) (lf 5033517067) (lf 5033517067)) (node (lf 7010609527555859234970) (lf 7969660049559096819724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1925227) (lf 4496490512)) (node (node (lf 14429642899) (lf 954858784151945262) (lf 14429642899) (lf 14429642899)) (node (lf 5973270597) (lf 127550328602660) (lf 5973270597) (lf 5973270597)) (lf 16577781943) (lf 1135002774548742190)) (node (node (lf 4362346525) (lf 105013292859412) (lf 4362346525) (lf 4362346525)) (node (lf 64327403610133) (lf 14764900444) (lf 64327403610133) (lf 64327403610133)) (lf 3178765) (lf 783718697226534928))) (node (node (node (lf 1335435) (lf 6420223628153316507676) (lf 1335435) (lf 1335435)) (node (lf 131403384971431) (lf 7748299118475156291592) (lf 131403384971431) (lf 131403384971431)) (lf 942187) (lf 3391835)) (node (node (lf 10537246853) (lf 1134999473396236328) (lf 10537246853) (lf 10537246853)) (node (lf 139100906021037) (lf 120955675049996) (lf 139100906021037) (lf 139100906021037)) (lf 1639378441399517284) (lf 10939662352)) (node (node (lf 6107389979) (lf 1135012667535769664) (lf 6107389979) (lf 6107389979)) (node (lf 12175328519691862294538) (lf 11141021734) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16980598971) (lf 981886984287633466)) (node (node (lf 1315106069458231330) (lf 108864469516324) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 48934106488855) (lf 1062957271984472132) (lf 48934106488855) (lf 48934106488855)) (lf 3440925) (lf 138550008840208))) (node (node (node (lf 10000343173) (lf 94568469889052) (lf 10000343173) (lf 10000343173)) (node (lf 12685041813) (lf 107761266884616) (lf 12685041813) (lf 12685041813)) (lf 8929278100447367282850) (lf 3178861)) (node (node (lf 1224988445433233416) (lf 1135007173199233078) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1581247) (lf 9933062164) (lf 1581247) (lf 1581247)) (lf 131407344877742) (lf 89620667285532)) (node (node (lf 86322065875085) (lf 105012487553032) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906611341) (lf 118759872987196) (lf 15906611341) (lf 15906611341)) (lf 114852675792889672121417788) (lf 117658683621454)) (node (node (lf 8486322021408760414342) (lf 13289119814) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5973401625) (lf 3162411) (lf 116555749425168))) (node (node (node (lf 7305658333200028598407) (lf 954848890426392604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107989974220161190) (lf 7748515291257270468616) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16040927463) (lf 3187075)) (node (node (lf 46730922074117) (lf 1135024765385277526) (lf 46730922074117) (lf 46730922074117)) (node (lf 680003) (lf 990883183660941348) (lf 680003) (lf 680003)) (lf 1126035163082014898) (lf 11544059982)) (node (node (lf 270351) (lf 666609717040283660) (lf 270351) (lf 270351)) (node (lf 1744981) (lf 129755660517446) (lf 1744981) (lf 1744981)) (lf 115457138689183988937637950) (lf 11542921232)) (node (node (lf 15570641062) (lf 891820484734795844) (lf 15570641062) (lf 15570641062)) (lf 1126020867820175514) (lf 3408193) (lf 100067101294616)))) (node (node (node (node (lf 286739) (lf 963875879145439256) (lf 286739) (lf 286739)) (node (lf 8633913990596238000266) (lf 990910671653404760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 16980353181) (lf 3359055)) (node (node (lf 11476885643) (lf 837761897184313384) (lf 11476885643) (lf 11476885643)) (node (lf 9224227823600260169882) (lf 945832893064970252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040960235) (lf 13087637520)) (node (node (lf 963870385950048390) (lf 954858786031042606) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5973270537) (lf 1062957271447273508) (lf 5973270537) (lf 5973270537)) (lf 2015464) (lf 100066497511478)) (node (node (lf 12953329821) (lf 882810540257738772) (lf 12953329821) (lf 12953329821)) (node (lf 64327135043605) (lf 891820483057057848) (lf 64327135043605) (lf 64327135043605)) (lf 3440913) (lf 92364211552272))) (node (node (node (lf 1089541) (lf 756690504540028956) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 9127100424) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1990885) (lf 3178845)) (node (node (lf 1171471) (lf 9298122875837170237480) (lf 1171471) (lf 1171471)) (node (lf 16980123837) (lf 9932406804) (lf 16980123837) (lf 16980123837)) (lf 16980484325) (lf 95668450738200)) (node (node (lf 14698127515) (lf 9298113881832055013440) (lf 14698127515) (lf 14698127515)) (node (lf 1810635) (lf 12616958008) (lf 1810635) (lf 1810635)) (lf 16846250171) (lf 105564055650368)) (node (node (lf 1368103) (lf 118753631862820) (lf 1368103) (lf 1368103)) (node (lf 103367511432038939215052822) (lf 8560280150977884684358) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3359007) (lf 95662746484752))) (node (node (node (lf 882786900221427845) (lf 7084333436405832597532) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1540244) (lf 118756383326216) (lf 1540244) (lf 1540244)) (lf 7852630117) (lf 3375473)) (node (node (lf 3422724115) (lf 105564659630144) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 7748515297854340235284) (lf 1581121) (lf 1581121)) (lf 1657395039200723052) (lf 981874339434151964)) (node (node (lf 88521223348365) (lf 882810539452432392) (lf 88521223348365) (lf 88521223348365)) (node (lf 12322920488879339913230) (lf 108864805060676) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 139105000063196) (lf 138549404860494)) (node (node (lf 22542605918217) (lf 14765514844) (lf 22542605918217) (lf 22542605918217)) (lf 1777879) (lf 3359023) (lf 756690501989793816))) (node (node (node (lf 1677860873) (lf 819749701456150568) (lf 1677860873) (lf 1677860873)) (node (lf 35737953558569) (lf 882780301540491272) (lf 35737953558569) (lf 35737953558569)) (lf 16040911047) (lf 3416479)) (node (node (lf 10182981046451145187332) (lf 9297978763947629002798) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1728707) (lf 12616957988) (lf 1728707) (lf 1728707)) (lf 1675407238955417684) (lf 11544060016)) (node (node (lf 778255) (lf 105012756152332) (lf 778255) (lf 778255)) (node (lf 48933972369429) (lf 129755928952906) (lf 48933972369429) (lf 48933972369429)) (lf 2023615) (lf 105557411430416)) (node (node (lf 15570641032) (lf 990899676537126980) (lf 15570641032) (lf 15570641032)) (lf 68725718605853) (lf 3522881) (lf 117659287601176)))) (node (node (node (node (lf 1204357) (lf 7516831768) (lf 1204357) (lf 1204357)) (node (lf 103365704237196) (lf 1062977062656868447) (lf 103365704237196) (lf 103365704237196)) (lf 1810649) (lf 3162451)) (node (node (lf 1155085) (lf 7896071247040891846696) (lf 1155085) (lf 1155085)) (node (lf 68723570860061) (lf 1062926485121433612) (lf 68723570860061) (lf 68723570860061)) (lf 16040943787) (lf 107214597963792)) (node (node (lf 48932092846089) (lf 9298023804341949300790) (lf 48932092846089) (lf 48932092846089)) (node (lf 7046995977) (lf 120954064437284) (lf 7046995977) (lf 7046995977)) (lf 2056315) (lf 981884785264377910)) (node (node (lf 303139) (lf 990873288258060308) (lf 303139) (lf 303139)) (node (lf 121510599237829) (lf 972886377069330488) (lf 121510599237829) (lf 121510599237829)) (lf 3178773) (lf 92366493253648))) (node (node (node (lf 4630585349) (lf 756690506821730332) (lf 4630585349) (lf 4630585349)) (node (lf 32439284424723) (lf 1044909887320260616) (lf 32439284424723) (lf 32439284424723)) (lf 1990887) (lf 3342685)) (node (node (lf 5301739535) (lf 819750801236213806) (lf 5301739535) (lf 5301739535)) (node (lf 16980091053) (lf 81371645378580) (lf 16980091053) (lf 16980091053)) (lf 1135037413930598572) (lf 117658683621400)) (node (node (lf 8043618171440365453450) (lf 116555749425230) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1810629) (lf 14093533240) (lf 1810629) (lf 1810629)) (lf 68727732084845) (lf 963875884313002048)) (node (node (lf 96218610196615) (lf 12819152934) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311441748119) (lf 8560280160873489334360) (lf 119311441748119) (lf 119311441748119)) (lf 3178789) (lf 95665028186128))) (node (node (node (lf 10134560903) (lf 9297942725255005323292) (lf 10134560903) (lf 10134560903)) (node (lf 65424633258023) (lf 9127755784) (lf 65424633258023) (lf 65424633258023)) (lf 7852564517) (lf 3506545)) (node (node (lf 14161191059) (lf 116559775957070) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705568800) (lf 8117459186528457113620) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7852679251) (lf 864783498371137576)) (node (node (lf 103914386137229) (lf 909801897895477256) (lf 103914386137229) (lf 103914386137229)) (node (lf 102158438020455122562727954) (lf 120959433146436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 139104060407996) (lf 981902377450422358)) (node (node (lf 57727112241161) (lf 15838576735) (lf 57727112241161) (lf 57727112241161)) (lf 104576584825608357357961242) (lf 3424567) (lf 94569274605592))) (node (node (node (lf 92368171745412) (lf 963864889532268584) (lf 92368171745412) (lf 92368171745412)) (node (lf 1405154423445192728) (lf 8117540244724680163336) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 15503777959) (lf 3359103)) (node (node (lf 14295474325) (lf 7896044228741662457902) (lf 14295474325) (lf 14295474325)) (node (lf 1630279) (lf 14093533220) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 864786796906020910)) (node (node (lf 1319055) (lf 909804096918732812) (lf 1319055) (lf 1319055)) (node (lf 64327135158341) (lf 129756465823826) (lf 64327135158341) (lf 64327135158341)) (lf 8658067521) (lf 119852807421968)) (node (node (lf 102816082665643) (lf 945864786217418822) (lf 102816082665643) (lf 102816082665643)) (lf 14832853205) (lf 3260741) (lf 837765192095219736)))) (node (node (node (node (lf 1204359) (lf 117655261069336) (lf 1204359) (lf 1204359)) (node (lf 129754989961356) (lf 7231754255613330292744) (lf 129754989961356) (lf 129754989961356)) (lf 942181) (lf 3408215)) (node (node (lf 1206980094170578948) (lf 954855485617061928) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 139101174472891) (lf 107761535320076) (lf 139101174472891) (lf 139101174472891)) (lf 1941613) (lf 10939383824)) (node (node (lf 84628054252200188107210760) (lf 954865383100809274) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1663051) (lf 115459861659686) (lf 1663051) (lf 1663051)) (lf 8255135803) (lf 878307492936286266)) (node (node (lf 1368227) (lf 1564708) (lf 1368227) (lf 1368227)) (node (lf 990910679573217476) (lf 8117459208518689669180) (lf 990910679573217476) (lf 990910679573217476)) (lf 3424537) (lf 105564659515408))) (node (node (node (lf 2483200005) (lf 864785696924631068) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 8560036922513145774088) (lf 12282388627) (lf 12282388627)) (lf 1925315) (lf 3228003)) (node (node (lf 11745222795) (lf 954858790057574446) (lf 11745222795) (lf 11745222795)) (node (lf 532543) (lf 118757188632596) (lf 532543) (lf 532543)) (lf 7584210991) (lf 819744752848519196)) (node (node (lf 51129237020685) (lf 1135023662652325972) (lf 51129237020685) (lf 51129237020685)) (node (lf 1810573) (lf 15838576696) (lf 1810573) (lf 1810573)) (lf 68727329366077) (lf 107215269527616)) (node (node (lf 100617059360903) (lf 1564728) (lf 100617059360903) (lf 100617059360903)) (lf 1108003719927611542) (lf 3326245) (lf 954868679756480528))) (node (node (node (lf 13355835527) (lf 7822284264148849655836) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407757334) (lf 1044909887320424456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15906676933) (lf 3309941)) (node (node (lf 14161436819) (lf 981901278542774356) (lf 14161436819) (lf 14161436819)) (node (lf 1597507) (lf 972858891157831700) (lf 1597507) (lf 1597507)) (lf 16577880243) (lf 100067102187574)) (node (node (lf 8117288054694580748428) (lf 990866691188293640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8043744303020015894674) (lf 115462009143366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1056863) (lf 119857707090010)) (node (node (lf 57728185999369) (lf 972882534818578482) (lf 57728185999369) (lf 57728185999369)) (lf 138003407790235) (lf 3473723) (lf 954855485616750616))) (node (node (node (lf 1006739467) (lf 783718699374067752) (lf 1006739467) (lf 1006739467)) (node (lf 103916399648923) (lf 1044909888126124040) (lf 103916399648923) (lf 103916399648923)) (lf 7584161833) (lf 3506559)) (node (node (lf 3691192343) (lf 7822284274044454305838) (lf 3691192343) (lf 3691192343)) (node (lf 126458200121538) (lf 15838576676) (lf 126458200121538) (lf 126458200121538)) (lf 2023639) (lf 95668451000366)) (node (node (lf 1237135) (lf 990868890211549196) (lf 1237135) (lf 1237135)) (node (lf 64327672078421) (lf 129756868477016) (lf 64327672078421) (lf 64327672078421)) (lf 3195139) (lf 94568469200912)) (node (node (lf 129204227498123) (lf 108864469893190) (lf 129204227498123) (lf 129204227498123)) (lf 139103053766813) (lf 3293511) (lf 95665028186136))))) (node (node (node (node (node (lf 155653) (lf 954865381221548056) (lf 155653) (lf 155653)) (node (lf 6862972516324592599178) (lf 990907379560972370) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16980353181) (lf 3260747)) (node (node (lf 10403029131) (lf 7084387486198430908456) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150620029098) (lf 9395535884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315742795) (lf 89620666875920)) (node (node (lf 12282159239) (lf 95665028448302) (lf 12282159239) (lf 12282159239)) (node (lf 7047012421) (lf 909834881834975268) (lf 7047012421) (lf 7047012421)) (lf 16577650871) (lf 837769597188259894)) (node (node (lf 2214797329) (lf 81370236092436) (lf 2214797329) (lf 2214797329)) (node (lf 64327672045637) (lf 129757942218856) (lf 64327672045637) (lf 64327672045637)) (lf 3244301) (lf 819747494782369808))) (node (node (node (lf 1335443) (lf 6715371533333206204444) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 7969660047360073564168) (lf 131403384938639) (lf 131403384938639)) (lf 106994141370981130044981282) (lf 3473755)) (node (node (lf 11610988677) (lf 954855487496159272) (lf 11610988677) (lf 11610988677)) (node (lf 139100906021021) (lf 127552744914956) (lf 139100906021021) (lf 139100906021021)) (lf 16980484331) (lf 13087146000)) (node (node (lf 10537361555) (lf 7896161332227578953792) (lf 10537361555) (lf 10537361555)) (node (lf 15772377291) (lf 1044926379994841126) (lf 15772377291) (lf 15772377291)) (lf 16846315739) (lf 102265521045562)) (node (node (lf 10773348921001831055364) (lf 108858027065380) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 65426780905495) (lf 7748542346939895201862) (lf 65426780905495) (lf 65426780905495)) (lf 3473693) (lf 819750793317302288))) (node (node (node (lf 13221568645) (lf 1135001674567352348) (lf 13221568645) (lf 13221568645)) (node (lf 1540274) (lf 108860778528776) (lf 1540274) (lf 1540274)) (lf 7315726437) (lf 3244397)) (node (node (lf 1224996691971784716) (lf 864793394579767354) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1564859) (lf 882786895388934164) (lf 1564859) (lf 1564859)) (lf 62129856946281) (lf 954852741669879836)) (node (node (lf 103914386186389) (lf 74773166325768) (lf 103914386186389) (lf 103914386186389)) (node (lf 1062970471896088716) (lf 120958896275516) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 139105067180253) (lf 117660831105102)) (node (node (lf 8486322024707295297670) (lf 13557555274) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5973385241) (lf 3244331) (lf 1135023662652096528))) (node (node (node (lf 1122313) (lf 9298113862040845713436) (lf 1122313) (lf 1122313)) (node (lf 1107989974220161174) (lf 7969876220142187741192) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16577798375) (lf 3219847)) (node (node (lf 10182981046451145187346) (lf 819750794927980590) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1614019) (lf 1044926379994693668) (lf 1614019) (lf 1614019)) (lf 68727329415253) (lf 116559776604244)) (node (node (lf 778273) (lf 76972189581324) (lf 778273) (lf 778273)) (node (lf 51133264076883) (lf 13288505414) (lf 51133264076883) (lf 51133264076883)) (lf 2056439) (lf 95660598820880)) (node (node (lf 127554691580040) (lf 909834883244310596) (lf 127554691580040) (lf 127554691580040)) (lf 1810525) (lf 3440961) (lf 102266124582936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105560632983576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 118760074543192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 778331) (lf 3440975)) (node (node (lf 13624369291) (lf 9297996775047603634216) (lf 13624369291) (lf 13624369291)) (node (lf 1548349) (lf 972854491231846412) (lf 1548349) (lf 1548349)) (lf 16846266603) (lf 95662008287248)) (node (node (lf 31337759285257) (lf 9298113871936450363438) (lf 31337759285257) (lf 31337759285257)) (node (lf 7047012361) (lf 107759924707364) (lf 7047012361) (lf 7047012361)) (lf 2015448) (lf 107214598160438)) (node (node (lf 1319069) (lf 882786897200971796) (lf 1319069) (lf 1319069)) (node (lf 119311307530437) (lf 972885277557686328) (lf 119311307530437) (lf 119311307530437)) (lf 3457297) (lf 954855485616750608))) (node (node (node (lf 872488965) (lf 7822176177757792567324) (lf 872488965) (lf 872488965)) (node (lf 1071961176664227982) (lf 74770549080072) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1876163) (lf 3244381)) (node (node (lf 1140973579) (lf 981877085260431400) (lf 1140973579) (lf 1140973579)) (node (lf 106115557073053) (lf 882786895388770324) (lf 106115557073053) (lf 106115557073053)) (lf 139104127590573) (lf 105564055535640)) (node (node (lf 14698111123) (lf 963875880890449984) (lf 14698111123) (lf 14698111123)) (node (lf 1941707) (lf 13153894456) (lf 1941707) (lf 1941707)) (lf 16846119099) (lf 105558351306816)) (node (node (lf 88859811084653856798556166) (lf 120952655151140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103367511432038389123694614) (lf 990900777458040902) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408159) (lf 954858784151683088))) (node (node (node (lf 1105927) (lf 783712102304301084) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 120955406614536) (lf 1499191) (lf 1499191)) (lf 7315693637) (lf 3441009)) (node (node (lf 5570207763) (lf 954868685662224448) (lf 5570207763) (lf 5570207763)) (node (lf 11806208975238779568160) (lf 7969876226739257507860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1657395039200723048) (lf 89620667564060)) (node (node (lf 103914654638229) (lf 882780300131205128) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728595) (lf 111063828348996) (lf 1728595) (lf 1728595)) (lf 139105000063164) (lf 963886879429279828)) (node (node (lf 57727112241189) (lf 14764728412) (lf 57727112241189) (lf 57727112241189)) (lf 1777877) (lf 3457327) (lf 94568469200920))) (node (node (node (lf 2751602697) (lf 837764099965665320) (lf 2751602697) (lf 2751602697)) (node (lf 35737953558553) (lf 8117459179931387346952) (lf 35737953558553) (lf 35737953558553)) (lf 16040911015) (lf 3473789)) (node (node (lf 10537312403) (lf 7084387489496965791790) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 13153894436) (lf 1613893) (lf 1613893)) (lf 1675403390463279188) (lf 138550009159804)) (node (node (lf 86441664369572614215221262) (lf 76972189745164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132995625029) (lf 13556940874) (lf 51132995625029) (lf 51132995625029)) (lf 1958079) (lf 5234688016)) (node (node (lf 1400875) (lf 1062957271447494724) (lf 1400875) (lf 1400875)) (lf 68725718556701) (lf 3547567) (lf 119858310889496)))) (node (node (node (node (lf 1335429) (lf 138546787237912) (lf 1335429) (lf 1335429)) (node (lf 129754989961386) (lf 5460866824533992112136) (lf 129754989961386) (lf 129754989961386)) (lf 1810593) (lf 3227987)) (node (node (lf 15944059559947) (lf 8043645199630836695080) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723839311901) (lf 76973598867468) (lf 68723839311901) (lf 68723839311901)) (lf 16846250187) (lf 102265520603152)) (node (node (lf 84626873552489231146975240) (lf 954863184077553718) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7047159817) (lf 129750157590564) (lf 7047159817) (lf 7047159817)) (lf 8389615731) (lf 100066497790006)) (node (node (lf 319523) (lf 1062930883168428052) (lf 319523) (lf 319523)) (node (lf 121510599237781) (lf 108859436351544) (lf 121510599237781) (lf 121510599237781)) (lf 3277077) (lf 1134999473395925008))) (node (node (node (lf 1409392645) (lf 9297915703657241051164) (lf 1409392645) (lf 1409392645)) (node (lf 63225878470707) (lf 91268592222216) (lf 63225878470707) (lf 63225878470707)) (lf 1892547) (lf 3318163)) (node (node (lf 5301723147) (lf 837765199745728558) (lf 5301723147) (lf 5301723147)) (node (lf 16980091037) (lf 9932570644) (lf 16980091037) (lf 16980091037)) (lf 1957999) (lf 117660831105048)) (node (node (lf 1286173) (lf 1135023662652096590) (lf 1286173) (lf 1286173)) (node (lf 1941701) (lf 14496235576) (lf 1941701) (lf 1941701)) (lf 68727732084829) (lf 963877535526600768)) (node (node (lf 127005338443943) (lf 909818390569893926) (lf 127005338443943) (lf 127005338443943)) (lf 1108004270019068102) (lf 3227941) (lf 1135002771930857488))) (node (node (node (lf 11208302727) (lf 819740899323330588) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258007) (lf 882780298319167496) (lf 65424633258007) (lf 65424633258007)) (lf 6778560549) (lf 3539313)) (node (node (lf 14161207443) (lf 11543642190) (lf 14161207443) (lf 14161207443)) (node (lf 106115624304800) (lf 7969939277134040809492) (lf 106115624304800) (lf 106115624304800)) (lf 7852679219) (lf 92364211552291)) (node (node (lf 121506572181645) (lf 945860934235734024) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410953392339) (lf 127556503011396) (lf 120410953392339) (lf 120410953392339)) (lf 1056891) (lf 117658683834454)) (node (node (lf 31338833158153) (lf 1564788) (lf 31338833158153) (lf 31338833158153)) (lf 138003407855819) (lf 3277113) (lf 837761893560287256))) (node (node (node (lf 92368171745412) (lf 94569275195432) (lf 92368171745412) (lf 92368171745412)) (node (lf 94905178124558541550665754) (lf 972852294088065032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1908841) (lf 3383707)) (node (node (lf 14295408773) (lf 837765195719196718) (lf 14295408773) (lf 14295408773)) (node (lf 5839118407) (lf 14496235556) (lf 5839118407) (lf 5839118407)) (lf 7986667575) (lf 864786790463569966)) (node (node (lf 1269911) (lf 945860934504169484) (lf 1269911) (lf 1269911)) (node (lf 46734814781461) (lf 14093811794) (lf 46734814781461) (lf 46734814781461)) (lf 8657969217) (lf 7516389392)) (node (node (lf 96218878664843) (lf 990900782491205702) (lf 96218878664843) (lf 96218878664843)) (lf 1810651) (lf 3293509) (lf 864786790262095896)))) (node (node (node (node (lf 1335431) (lf 1135024762163740696) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 666607514057605128) (lf 1433647) (lf 1433647)) (lf 827459) (lf 3424599)) (node (node (lf 95118293049483) (lf 963862685006020648) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685107373) (lf 108861046964236) (lf 12685107373) (lf 12685107373)) (lf 68727060930667) (lf 13086867472)) (node (node (lf 1946378259) (lf 9298113878533520130106) (lf 1946378259) (lf 1946378259)) (node (lf 12175328519692063694914) (lf 118758396592166) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980599027) (lf 102265520767034)) (node (node (lf 1400995) (lf 778276) (lf 1400995) (lf 1400995)) (node (lf 990910679573217428) (lf 7969939303522319876164) (lf 990910679573217428) (lf 990910679573217428)) (lf 3490073) (lf 11543363600))) (node (node (node (lf 4630683653) (lf 94568469610524) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 97865662087176) (lf 16308953267) (lf 16308953267)) (lf 1925283) (lf 3260771)) (node (node (lf 11745222791) (lf 1135002775152721966) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 120956211920916) (lf 516155) (lf 516155)) (lf 7449731119) (lf 837759151358033948)) (node (node (lf 85835946946058649289785356) (lf 860264503768612872) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1941645) (lf 950328) (lf 1941645) (lf 1941645)) (lf 68727329235005) (lf 1135012670153392192)) (node (node (lf 6715398561535624495238) (lf 13153894463) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1777753) (lf 3162407) (lf 981890277923356688))) (node (node (node (lf 11208417415) (lf 7896071240443822080028) (lf 11208417415) (lf 11208417415)) (node (lf 100617327796375) (lf 74774575775752) (lf 100617327796375) (lf 100617327796375)) (lf 7047274567) (lf 3342709)) (node (node (lf 1220629) (lf 116559776186452) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 990873289667346452) (lf 565315) (lf 565315)) (lf 16846315731) (lf 102266125443130)) (node (node (lf 8117414157133615939724) (lf 1062954524547579912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8929188018558074372242) (lf 118760544075846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1007727) (lf 138549404860528)) (node (node (lf 10920940896786378440712) (lf 115461539381304) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1126020867820241098) (lf 3506491) (lf 92366493253656))) (node (node (node (lf 2885787659) (lf 9297942731852075089960) (lf 2885787659) (lf 2885787659)) (node (lf 138001394393267) (lf 666609713080860684) (lf 138001394393267) (lf 138001394393267)) (lf 15638257833) (lf 95668450910254)) (node (node (lf 5838675991) (lf 7896071250339426730030) (lf 5838675991) (lf 5838675991)) (node (lf 117661100425350) (lf 950308) (lf 117661100425350) (lf 117661100425350)) (lf 2023607) (lf 95662746656814)) (node (node (lf 855771900466610318) (lf 1044912086343999500) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 51133264076821) (lf 14496464984) (lf 51133264076821) (lf 51133264076821)) (lf 3227907) (lf 783712100156669968)) (node (node (lf 102816082649227) (lf 945866978798223434) (lf 102816082649227) (lf 102816082649227)) (lf 1810645) (lf 3424585) (lf 1135002771930857496))))) (node (node (node (node (node (lf 286725) (lf 105558351282200) (lf 286725) (lf 286725)) (node (lf 8633913991695816810658) (lf 990907373118521426) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 16980353237) (lf 3293515)) (node (node (lf 11476770955) (lf 837761894902612008) (lf 11476770955) (lf 11476770955)) (node (lf 9224227824150620029082) (lf 882782497342259212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742763) (lf 92363473354768)) (node (node (lf 14429642887) (lf 1135002771931119662) (lf 14429642887) (lf 14429642887)) (node (lf 4765294601) (lf 945863679390810148) (lf 4765294601) (lf 4765294601)) (lf 16577798361) (lf 864791194952532022)) (node (node (lf 4362346521) (lf 12819005460) (lf 4362346521) (lf 4362346521)) (node (lf 51132995510293) (lf 15570206824) (lf 51132995510293) (lf 51132995510293)) (lf 3293453) (lf 837761893560287248))) (node (node (node (lf 1597587) (lf 6862945485923151052828) (lf 1597587) (lf 1597587)) (node (lf 855780147877691534) (lf 8117233999950018412552) (lf 855780147877691534) (lf 855780147877691534)) (lf 1892581) (lf 3490139)) (node (node (lf 11611119757) (lf 9298113868637915480104) (lf 11611119757) (lf 11611119757)) (node (lf 12953559213) (lf 129751768203276) (lf 12953559213) (lf 12953559213)) (lf 139104127639725) (lf 138549404860432)) (node (node (lf 10537361547) (lf 8043735284817523802176) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173196812426) (lf 111062083518506) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16846315707) (lf 1135009371618508858)) (node (node (lf 10773348921001831055364) (lf 111057050353700) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 103366625961301253300994070) (lf 8117513257211776352326) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3490077) (lf 837765192095219728))) (node (node (node (lf 10000375941) (lf 6715398554930970476572) (lf 10000375941) (lf 10000375941)) (node (lf 1458324) (lf 111059801817096) (lf 1458324) (lf 1458324)) (lf 7852597349) (lf 3260781)) (node (node (lf 1224996691971784712) (lf 954865387127341114) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564855) (lf 990873288056438804) (lf 1564855) (lf 1564855)) (lf 13577380161132323242088) (lf 963859940924637212)) (node (node (lf 121506572230805) (lf 12818907144) (lf 121506572230805) (lf 121506572230805)) (node (lf 12322920488879339946054) (lf 129754989428796) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 139105067180221) (lf 119857706909774)) (node (node (lf 1384489) (lf 13556768842) (lf 1384489) (lf 1384489)) (lf 14564384981) (lf 3309867) (lf 1135024762163740688))) (node (node (node (lf 1677795333) (lf 963856089681149980) (lf 1677795333) (lf 1677795333)) (node (lf 1107989974220062870) (lf 8117450172732132589576) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15638257863) (lf 3375485)) (node (node (lf 10182981044251920580612) (lf 7822239238048180518958) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1630403) (lf 11945787428) (lf 1630403) (lf 1630403)) (lf 13724936101522781798484) (lf 117659288232022)) (node (node (lf 221207) (lf 12818939916) (lf 221207) (lf 221207)) (node (lf 48933972369477) (lf 118760812511306) (lf 48933972369477) (lf 48933972369477)) (lf 2056431) (lf 100059182202896)) (node (node (lf 127554691580040) (lf 945863680263340100) (lf 127554691580040) (lf 127554691580040)) (lf 68725718605909) (lf 3473729) (lf 105564659515416)))) (node (node (node (node (lf 1106053) (lf 1135012667535654936) (lf 1106053) (lf 1106053)) (node (lf 103915460059277) (lf 1062970465587028060) (lf 103915460059277) (lf 103915460059277)) (lf 778327) (lf 3457359)) (node (node (lf 13624500363) (lf 864783492666884136) (lf 13624500363) (lf 13624500363)) (node (lf 35738222026781) (lf 990868890009763852) (lf 35738222026781) (lf 35738222026781)) (lf 15906726059) (lf 107214061027344)) (node (node (lf 48929945329673) (lf 9298122879135705120814) (lf 48929945329673) (lf 48929945329673)) (node (lf 7047159877) (lf 990907372917112868) (lf 7047159877) (lf 7047159877)) (lf 16510681304) (lf 954863187500105782)) (node (node (lf 1581217) (lf 891817739512496148) (lf 1581217) (lf 1581217)) (node (lf 119311307530389) (lf 990899676335603768) (lf 119311307530389) (lf 119311307530389)) (lf 3490065) (lf 963862685005709328))) (node (node (node (lf 1409359877) (lf 7895963154052764991516) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 882780298319003656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1876131) (lf 3277149)) (node (node (lf 1140973575) (lf 9298140890235679752232) (lf 1140973575) (lf 1140973575)) (node (lf 139101174472877) (lf 945837291111481364) (lf 139101174472877) (lf 139101174472877)) (lf 15906676909) (lf 107215269134360)) (node (node (lf 12550627467) (lf 981890279399964736) (lf 12550627467) (lf 12550627467)) (node (lf 1663117) (lf 13288128568) (lf 1663117) (lf 1663117)) (lf 9298289549712696230074) (lf 107215269249088)) (node (node (lf 88859811120682653817520134) (lf 127550328922148) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311441748167) (lf 1044943972986585158) (lf 119311441748167) (lf 119311441748167)) (lf 3473695) (lf 963865983540641808))) (node (node (node (lf 4765048839) (lf 7822203199355556839452) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 127552476479496) (lf 65424767508519) (lf 65424767508519)) (lf 7315693605) (lf 3457393)) (node (node (lf 5570453523) (lf 963875884916981824) (lf 5570453523) (lf 5570453523)) (node (lf 96718788228421268288241696) (lf 8117450179329202356244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1657395039200706664) (lf 1134996726765027356)) (node (node (lf 121506840682645) (lf 891817738707189768) (lf 121506840682645) (lf 121506840682645)) (node (lf 50033618231379) (lf 115461874925636) (lf 50033618231379) (lf 50033618231379)) (lf 139104999932092) (lf 963886881576763476)) (node (node (lf 31338833174537) (lf 15570821224) (lf 31338833174537) (lf 31338833174537)) (lf 1794139) (lf 3506479) (lf 783712100156669976))) (node (node (node (lf 2751668233) (lf 864785697729937448) (lf 2751668233) (lf 2751668233)) (node (lf 31339772715033) (lf 8117513223126915891208) (lf 31339772715033) (lf 31339772715033)) (lf 16577781959) (lf 3506557)) (node (node (lf 14295408787) (lf 837765193437495342) (lf 14295408787) (lf 14295408787)) (node (lf 11953940565910645915652) (lf 13288128548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13724936101522781798484) (lf 819750800632234030)) (node (node (lf 1319067) (lf 846753702135431180) (lf 1319067) (lf 1319067)) (node (lf 64327672045651) (lf 118761349382226) (lf 64327672045651) (lf 64327672045651)) (lf 137455464202430) (lf 116553869885456)) (node (node (lf 10994736874783047434250) (lf 107764958265412) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1567320846287716436) (lf 3178821) (lf 11543642136)))) (node (node (node (node (lf 1597573) (lf 116555749425176) (lf 1597573) (lf 1597573)) (node (lf 129753983303820) (lf 630578717038575624) (lf 129753983303820) (lf 129753983303820)) (lf 1777825) (lf 3277139)) (node (node (lf 15944059559941) (lf 864783494948585512) (lf 15944059559941) (lf 15944059559941)) (node (lf 12953559227) (lf 91268860657676) (lf 12953559227) (lf 12953559227)) (lf 16846250155) (lf 105564055535632)) (node (node (lf 84628054144109948558278664) (lf 9298113876334496874550) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1477229060987322376) (lf 11140530214) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 8389615707) (lf 107214598438966)) (node (node (lf 352291) (lf 105013293514772) (lf 352291) (lf 352291)) (node (lf 119311307415701) (lf 120954064437304) (lf 119311307415701) (lf 119311307415701)) (lf 3293461) (lf 95669054717968))) (node (node (node (lf 2483134469) (lf 783720903631814684) (lf 2483134469) (lf 2483134469)) (node (lf 11289920813158002606098) (lf 747672308692598792) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1892515) (lf 3514795)) (node (node (lf 5301723143) (lf 864786797510000686) (lf 5301723143) (lf 5301723143)) (node (lf 139100905906333) (lf 107762072190996) (lf 139100905906333) (lf 139100905906333)) (lf 7584211047) (lf 94568940011548)) (node (node (lf 51129237069837) (lf 963886876006727764) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613965) (lf 14764703800) (lf 1613965) (lf 1613965)) (lf 70926889558109) (lf 981891934036115520)) (node (node (lf 100616656707719) (lf 1062940778773078054) (lf 100616656707719) (lf 100616656707719)) (lf 1108004270019068054) (lf 3260709) (lf 1135007169977434128))) (node (node (node (lf 13355786375) (lf 7822257242551085383708) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 891787497708126216) (lf 65424633159703) (lf 65424633159703)) (lf 15906709733) (lf 3178869)) (node (node (lf 12013756563) (lf 138550008840270) (lf 12013756563) (lf 12013756563)) (node (lf 106115624304800) (lf 8117513229723985657876) (lf 106115624304800) (lf 106115624304800)) (lf 7986896947) (lf 92364211773480)) (node (node (lf 121508719730837) (lf 972882532000006152) (lf 121508719730837) (lf 121508719730837)) (node (lf 133605361361107) (lf 129755526299716) (lf 133605361361107) (lf 133605361361107)) (lf 1056887) (lf 117660831318102)) (node (node (lf 57728185999397) (lf 950367) (lf 57728185999397) (lf 57728185999397)) (lf 120410684874907) (lf 3359035) (lf 864783491727163416))) (node (node (node (lf 11275411590) (lf 1135001675372658728) (lf 11275411590) (lf 11275411590)) (node (lf 94905178124558541550600218) (lf 8560280116893024223240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7584161895) (lf 3408255)) (node (node (lf 954848892909928580) (lf 9297996778346138517550) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5839052807) (lf 14764703780) (lf 5839052807) (lf 5839052807)) (lf 2023667) (lf 878307492130979886)) (node (node (lf 1269903) (lf 945832893937762316) (lf 1269903) (lf 1269903)) (node (lf 64327135158293) (lf 120960775323736) (lf 64327135158293) (lf 64327135158293)) (lf 3162371) (lf 138546786795536)) (node (node (lf 129204361732267) (lf 990900776048754758) (lf 129204361732267) (lf 129204361732267)) (lf 14832853149) (lf 3342661) (lf 95662746484760)))) (node (node (node (node (lf 1597575) (lf 138546787516440) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852366) (lf 81372987424776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 876647) (lf 3490135)) (node (node (lf 11610988683) (lf 981877083783938088) (lf 11610988683) (lf 11610988683)) (node (lf 12685107357) (lf 115458116829196) (lf 12685107357) (lf 12685107357)) (lf 68727060930661) (lf 117658683621392)) (node (node (lf 3959660571) (lf 954868679756595264) (lf 3959660571) (lf 3959660571)) (node (lf 12175256455500754599946) (lf 127554489745446) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16980599019) (lf 954865386523361338)) (node (node (lf 1466531) (lf 107764957872164) (lf 1466531) (lf 1466531)) (node (lf 972894631594852500) (lf 945863681672626244) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522841) (lf 116559775957008))) (node (node (node (lf 4630814725) (lf 954857689472204828) (lf 4630814725) (lf 4630814725)) (node (lf 16308986035) (lf 9127264264) (lf 16308986035) (lf 16308986035)) (lf 1990851) (lf 3309923)) (node (node (lf 95667109314694) (lf 864791195556511798) (lf 95667109314694) (lf 95667109314694)) (node (lf 516151) (lf 127553281785876) (lf 516151) (lf 516151)) (lf 16040943791) (lf 864780749122306076)) (node (node (lf 85837127663781805736280084) (lf 630578720997998600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906611397) (lf 107764756545596) (lf 15906611397) (lf 15906611397)) (lf 68726792364093) (lf 1135014321366990912)) (node (node (lf 8486322024707362447522) (lf 13154902084) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 5973401685) (lf 3211559) (lf 105560632983568))) (node (node (node (lf 13355901063) (lf 864776897878818844) (lf 13355901063) (lf 13355901063)) (node (lf 135801968418983) (lf 8117414143935113560072) (lf 135801968418983) (lf 135801968418983)) (lf 7986798663) (lf 3252619)) (node (node (lf 46730922074131) (lf 1135023665873649748) (lf 46730922074131) (lf 46730922074131)) (node (lf 581699) (lf 11140382756) (lf 581699) (lf 581699)) (lf 16846315699) (lf 105564660326464)) (node (node (lf 8117414155484147122316) (lf 1062924286098661384) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8929206032956583854226) (lf 120959567364166) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 974959) (lf 85763786211344)) (node (node (lf 128104447402121) (lf 129749620613176) (lf 128104447402121) (lf 128104447402121)) (lf 990912328639266970) (lf 3350935) (lf 1134999473395925016))) (node (node (node (lf 5033271307) (lf 819747496393097256) (lf 5033271307) (lf 5033271307)) (node (lf 138001394393259) (lf 81373255860236) (lf 138001394393259) (lf 138001394393259)) (lf 15638241449) (lf 117658683621443)) (node (node (lf 5838921751) (lf 864786793483468846) (lf 5838921751) (lf 5838921751)) (node (lf 126457193447558) (lf 107756703383588) (lf 126457193447558) (lf 126457193447558)) (lf 16577880247) (lf 981880387217866798)) (node (node (lf 2214830105) (lf 1062926485121916940) (lf 2214830105) (lf 2214830105)) (node (lf 64327403610181) (lf 127558113624156) (lf 64327403610181) (lf 64327403610181)) (lf 3285391) (lf 864776894657298448)) (node (node (lf 129205167055019) (lf 972888576562495562) (lf 129205167055019) (lf 129205167055019)) (lf 14832803997) (lf 3539273) (lf 864791188308672536))))) (node (node (node (node (node (lf 155659) (lf 954868679756480536) (lf 155659) (lf 155659)) (node (lf 8633859947400709554314) (lf 115461539659858) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14832803997) (lf 3342667)) (node (node (lf 11476787339) (lf 7896044225443127574568) (lf 11476787339) (lf 11476787339)) (node (lf 9224227824150619963546) (lf 909804095509135372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7181262891) (lf 11544059920)) (node (node (lf 14429905047) (lf 7896161322331974303790) (lf 14429905047) (lf 14429905047)) (node (lf 7047159879) (lf 990899676335603748) (lf 7047159879) (lf 7047159879)) (lf 16510681304) (lf 878307492667850806)) (node (node (lf 4362346513) (lf 105013293023252) (lf 4362346513) (lf 4362346513)) (node (lf 64327672045589) (lf 15838642284) (lf 64327672045589) (lf 64327672045589)) (lf 3375377) (lf 864783491727163408))) (node (node (node (lf 7158066364012550996100) (lf 7084306414808068325404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 747672307484622856) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1925349) (lf 3539291)) (node (node (lf 774704907278172292) (lf 963862686750916648) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953559197) (lf 9396191244) (lf 12953559197) (lf 12953559197)) (lf 15906726061) (lf 11544059928)) (node (node (lf 12550643867) (lf 954868681635692608) (lf 12550643867) (lf 12550643867)) (node (lf 1663173) (lf 129754318340146) (lf 1663173) (lf 1663173)) (lf 16846250203) (lf 105558351282211)) (node (node (lf 1315106069256880132) (lf 118760074313764) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 103367511432038939215151126) (lf 8117540278809540624454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522845) (lf 864786790262095888))) (node (node (node (lf 13221666949) (lf 6862972507520915324956) (lf 13221666949) (lf 13221666949)) (node (lf 12617924756) (lf 115457848393736) (lf 12617924756) (lf 12617924756)) (lf 7047258149) (lf 3285391)) (node (node (lf 1224996691971768328) (lf 1135009372222488634) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1564847) (lf 81371645542420) (lf 1564847) (lf 1564847)) (lf 1657386792662171752) (lf 963877533110681628)) (node (node (lf 103914386186381) (lf 860285394489851912) (lf 103914386186381) (lf 103914386186381)) (node (lf 12322920488879339945998) (lf 12617416764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139105067049149) (lf 10939662414)) (node (node (lf 31338833174565) (lf 14094426194) (lf 31338833174565) (lf 31338833174565)) (lf 14564384981) (lf 3326251) (lf 138546787516432))) (node (node (node (lf 22541666230281) (lf 783720904437121064) (lf 22541666230281) (lf 22541666230281)) (node (lf 9076653868811560468630) (lf 8707745983091911983112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257831) (lf 3391869)) (node (node (lf 10182981046450943836164) (lf 819750797209681966) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663171) (lf 458788) (lf 1663171) (lf 1663171)) (lf 1675407238955417700) (lf 119858311487578)) (node (node (lf 188431) (lf 9396019212) (lf 188431) (lf 188431)) (node (lf 64327403610195) (lf 120959835799626) (lf 64327403610195) (lf 64327403610195)) (lf 2023663) (lf 102258473893904)) (node (node (lf 127554691580040) (lf 972885278027612228) (lf 127554691580040) (lf 127554691580040)) (lf 51133398294557) (lf 3506497) (lf 116559775957016)))) (node (node (node (node (lf 1138821) (lf 116553870327832) (lf 1138821) (lf 1138821)) (node (lf 130304812884139) (lf 120959097798748) (lf 130304812884139) (lf 130304812884139)) (lf 778319) (lf 3490127)) (node (node (lf 7453250302387237781643) (lf 7822284270745919422504) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723839311931) (lf 1044912086343516172) (lf 68723839311931) (lf 68723839311931)) (lf 16040943819) (lf 100066497314832)) (node (node (lf 48932092846101) (lf 1135002771931398190) (lf 48932092846101) (lf 48932092846101)) (node (lf 5973254153) (lf 115456506216484) (lf 5973254153) (lf 5973254153)) (lf 1900760) (lf 963877534855512118)) (node (node (lf 1335331) (lf 909808494965243924) (lf 1335331) (lf 1335331)) (node (lf 117112149942421) (lf 107759924707384) (lf 117112149942421) (lf 117112149942421)) (lf 3522833) (lf 981877083783626768))) (node (node (node (lf 2483101701) (lf 8043537106642709839900) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 990866690986508296) (lf 1466419) (lf 1466419)) (lf 1925351) (lf 3293533)) (node (node (lf 3154255887) (lf 1134999473396514856) (lf 3154255887) (lf 3154255887)) (node (lf 12684992669) (lf 972858889278357524) (lf 12684992669) (lf 12684992669)) (lf 16980484269) (lf 116561319460888)) (node (node (lf 14698373275) (lf 1135012667536048192) (lf 14698373275) (lf 14698373275)) (node (lf 15906463941) (lf 13556596792) (lf 15906463941) (lf 15906463941)) (lf 2072701) (lf 954870336271843392)) (node (node (lf 100617059377319) (lf 129749620613156) (lf 100617059377319) (lf 100617059377319)) (node (lf 135804250415315) (lf 972892976018292818) (lf 135804250415315) (lf 135804250415315)) (lf 3490079) (lf 981880382318559248))) (node (node (node (lf 9597689991) (lf 783712104586002460) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508503) (lf 129751499767816) (lf 65424767508503) (lf 65424767508503)) (lf 7852564549) (lf 3482023)) (node (node (lf 12013707411) (lf 1135012670757371968) (lf 12013707411) (lf 12013707411)) (node (lf 11806492703664705601568) (lf 882786898610257940) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1990771) (lf 94569275613224)) (node (node (lf 103914654638221) (lf 909832137216704520) (lf 103914654638221) (lf 103914654638221)) (node (lf 102158438020456222141603906) (lf 118760409858116) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1139548160517701820) (lf 116559172206676)) (node (node (lf 57728185999399) (lf 15839256684) (lf 57728185999399) (lf 57728185999399)) (lf 51133398278219) (lf 3162419) (lf 864776894657298456))) (node (node (node (lf 9195012228) (lf 94569274916904) (lf 9195012228) (lf 9195012228)) (node (lf 35737953443865) (lf 945830696323792904) (lf 35737953443865) (lf 35737953443865)) (lf 16577781927) (lf 3539325)) (node (node (lf 10537312389) (lf 7822257252446690033710) (lf 10537312389) (lf 10537312389)) (node (lf 1026937276495052932) (lf 13556596772) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1675407238955302996) (lf 837765199141748782)) (node (node (lf 1319063) (lf 882782499154460684) (lf 1319063) (lf 1319063)) (node (lf 51132995624981) (lf 120960372670546) (lf 51132995624981) (lf 51132995624981)) (lf 8658067569) (lf 117653515730960)) (node (node (lf 10994736881380117200906) (lf 909835982755938374) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1567320846287716380) (lf 3227973) (lf 138550008840216)))) (node (node (node (node (lf 1138823) (lf 1135023662652096536) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 76974940848136) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14765719712) (lf 3359063)) (node (node (lf 1206973497100812292) (lf 9298023796645367906344) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 106115557187757) (lf 9395699724) (lf 106115557187757) (lf 106115557187757)) (lf 15772246187) (lf 107215269134352)) (node (node (lf 84628054252200188107210772) (lf 7822284280641524072506) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1477237858288304136) (lf 107763280150566) (lf 1477237858288304136) (lf 1477237858288304136)) (lf 8389615675) (lf 864793393975787578)) (node (node (lf 417827) (lf 91265840758820) (lf 417827) (lf 417827)) (node (lf 121510330671253) (lf 7748524327043827548220) (lf 121510330671253) (lf 121510330671253)) (lf 3375385) (lf 100067101294608))) (node (node (node (lf 4630618117) (lf 819749700650844188) (lf 4630618117) (lf 4630618117)) (node (lf 12550856883) (lf 8117315064743311228936) (lf 12550856883) (lf 12550856883)) (lf 1990891) (lf 3162467)) (node (node (lf 5301985295) (lf 95669054980142) (lf 5301985295) (lf 5301985295)) (node (lf 9298023808194401632412) (lf 115458653700116) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 7584211023) (lf 783715955829489692)) (node (node (lf 33537050976269) (lf 9298122900026426048596) (lf 33537050976269) (lf 33537050976269)) (node (lf 1941725) (lf 15570108472) (lf 1941725) (lf 1941725)) (lf 68727329366109) (lf 105564055928896)) (node (node (lf 127005875314855) (lf 12819185706) (lf 127005875314855) (lf 127005875314855)) (lf 1108004270018969750) (lf 3309861) (lf 105558351282192))) (node (node (node (lf 11208351879) (lf 864776895597117468) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 972852292208754696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15638241477) (lf 3277173)) (node (node (lf 14161240211) (lf 963886880033259604) (lf 14161240211) (lf 14161240211)) (node (lf 12953567392) (lf 945837293393559572) (lf 12953567392) (lf 12953567392)) (lf 16577880275) (lf 95669055676462)) (node (node (lf 6936696433977169445004) (lf 990896930509520904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8929206034056162730178) (lf 13154287684) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1056879) (lf 1135024764781297750)) (node (node (lf 57727112224777) (lf 945860937054306354) (lf 57727112224777) (lf 57727112224777)) (lf 138003407855771) (lf 3391803) (lf 92364211552280))) (node (node (node (lf 11275411588) (lf 6862972514117985091624) (lf 11275411588) (lf 11275411588)) (node (lf 103916399648939) (lf 990866692597579784) (lf 103916399648939) (lf 103916399648939)) (lf 7584161893) (lf 3473791)) (node (node (lf 1237015) (lf 864786791201767470) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768159698950) (lf 15570108452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023655) (lf 95662746484771)) (node (node (lf 1564827) (lf 972854491702034444) (lf 1564827) (lf 1564827)) (node (lf 51133264076869) (lf 127557845188696) (lf 51133264076869) (lf 51133264076869)) (lf 3187075) (lf 756690501989793808)) (node (node (lf 129205167038635) (lf 1062958370959122502) (lf 129205167038635) (lf 129205167038635)) (lf 16980353243) (lf 3162439) (lf 954858784151683096)))) (node (node (node (node (lf 1204363) (lf 774711505353768988) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594819598) (lf 7231790284410349322248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 942183) (lf 3359067)) (node (node (lf 95118293049477) (lf 92366493564968) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916399599773) (lf 118756651761676) (lf 103916399599773) (lf 103916399599773)) (lf 1639371844329750628) (lf 117660831105040)) (node (node (lf 6107144219) (lf 105560633098304) (lf 6107144219) (lf 6107144219)) (node (lf 12175328513094792527882) (lf 129753513033766) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980599003) (lf 963872585778118714)) (node (node (lf 1315073083908046852) (lf 107758515421220) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 990910679573102740) (lf 972885279436898372) (lf 990910679573102740) (lf 990910679573102740)) (lf 3375389) (lf 11543642128))) (node (node (node (lf 9463472261) (lf 963864888726962204) (lf 9463472261) (lf 9463472261)) (node (lf 8929061901273685835922) (lf 103363220307976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990819) (lf 3342691)) (node (node (lf 9346855575561) (lf 954863188104085558) (lf 9346855575561) (lf 9346855575561)) (node (lf 516143) (lf 129752305074196) (lf 516143) (lf 516143)) (lf 16040911023) (lf 878307490923020316)) (node (node (lf 85837127663781805736280076) (lf 860268901815189512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906414733) (lf 108864268189756) (lf 15906414733) (lf 15906414733)) (lf 114852675792889672658288700) (lf 116559171977294)) (node (node (lf 8486285992611741450374) (lf 13154115652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 48934106603545) (lf 3424553) (lf 1135012667535654928))) (node (node (node (lf 13356032135) (lf 85769423798300) (lf 13356032135) (lf 13356032135)) (node (lf 855784546461073558) (lf 7453367386077380771848) (lf 855784546461073558) (lf 855784546461073558)) (lf 6912794663) (lf 3449251)) (node (node (lf 46731190542357) (lf 117659287814230) (lf 46731190542357) (lf 46731190542357)) (node (lf 614467) (lf 91263223513124) (lf 614467) (lf 614467)) (lf 16309182643) (lf 107215270019136)) (node (node (lf 8117414157133615890572) (lf 105012488208392) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8929206034056095482002) (lf 127556637229126) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 909407) (lf 92361661284368)) (node (node (lf 11342758024) (lf 12818743352) (lf 11342758024) (lf 11342758024)) (lf 1126020867820241050) (lf 3375425) (lf 95669054717976))) (node (node (node (lf 2885804043) (lf 819747498674798632) (lf 2885804043) (lf 2885804043)) (node (lf 102816351084699) (lf 7231790286609372577804) (lf 102816351084699) (lf 102816351084699)) (lf 128108541542568) (lf 2349006864)) (node (node (lf 12282159251) (lf 9298023799943902789678) (lf 12282159251) (lf 12282159251)) (node (lf 1035945575395639430) (lf 108856349229092) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577781975) (lf 95668451278894)) (node (node (lf 2214830097) (lf 105012756643852) (lf 2214830097) (lf 2214830097)) (node (lf 48933972254741) (lf 129757136912476) (lf 48933972254741) (lf 48933972254741)) (lf 3318163) (lf 94569274605584)) (node (node (lf 129204361715851) (lf 990902975072010314) (lf 129204361715851) (lf 129204361715851)) (lf 2072797) (lf 3162443) (lf 100063074762776))))))
set_option maxRecDepth 524288 in
private def p17245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30aa616c1f1045130ae60c8653099130a62a0866f8b4e19ba613c467037d309609483e0984712dc1a34c2180d6031260fc44d17a630765f084a0983704bc29583e08aaf037c09e44cd822a167431344c7899a155c2634c198302305e2b982ce981f16342f34c0b8c9a132a602c4b705e60d22329c5e90ca52ffe13782ca8b37166c2f34bf9823e14545f8c34d07a12f8e304858697bf12ec10f4bdd949229041be8a508b8f03145da84ca85af14541e842c185820b5a2d7c5c70b5d2f5e07d8116831306245f14bcb809e01440bd4bbf82d618f25dac58f0ca52e8605880c494ef2bac2278afa8cf30dc455a4677808a2f5a33ac195181d19ce1638bfe86d30d9c1b4467188922f72334c44917bd048620581208ccf02045df4661857e301232fc2c71815197615c8bf08c9f064453b463585b62fe2319c4871741189601c8bca834b06440d2414f807e053a0cfc191033d0b4615c82d0843b0afc10e41ed832a07b22f5c1871769096615e8258835b064c0d641ab832606aa10fc2bf043d0c7e16f831e859b0ae416642cb85720b2a176c2db05d90bde16e82f6869f0b841a74347881e0d1a2f4c5eb0bd116762f5859c8b1f17ac2c7416b8c6a05aa2d2c6350b49183e31a860e8bbb18d4312458d8c6a16322cdc6350b3516e62ee85b88c5f18cc31745858c661612326c64f0c991836327860c8b97193c2e5461b8cbe186a2fdc65f0bf5195e33486668c4319a431045d78cd2175a31dc6730c7515ee339857a8c3f19cc30f46178ce6185a304c6730c11175633985d48c8f191c32b462d8c8e18b22e9c6470ba518ae32e862a8c03197430045838cba160a31bc6610c6d15d633085748c23198430845618cee158231fc6750ac118f633c85608c7719c42b044238c76108a31cc639084518de31b84228b5f18fc21145ad8c7a108a0b5c5af02d516a62d6816a8af716a40b5400b8af6002a2bcc579001515d62ba800a84e70aec1394275857609d21e8c40b07a10e9e20683a6875710341d543a5881a0e921d4c40d07510d1620783448693103c1a4431d85be0c72190c2df06410c6e16f831a86a30b841a84a7b86fe29ea141c2c305050bbe17182ee85af063416b4c0d85d230325f4c4df17d12f3e16d8bce97a711345e94bbb88ae2eea113c2c7044d08b6163822c8407066c10142078336081a102c19b04090c96173832484c30b141304265858a0992133c2c504cd0d5e174835685130b0c144428185860a020e0c1990381070e0cc81c28413066c104435f85d20d7a1acc2e906b106ee0cc81ba85ff0b9417f425f858a097a131c2c504c508fe0ce823e8417066c10542fd85ca0bf217cc2e505f10bee17282fa86bb0ba41ae4c01833630025eac2c517a9166632f85988b5716ac0b545bf8cbe16fa30ec6350c39174632f85d09737019c51e4ad38b2a1962237c46f08ce1422565c0bb0172009a1b3cacb06ce0e041be8ac895972b4c1ba837115952b4e56983891735305628f83f90a990d6e174835a973f047409e45a78bd6169a090c1210a320d341e842838a420a0a177c04305dd0da65678b9f06d22e72609c5630a910d6e26f835a98232d5c560837316e50d6e06c835a850b0b0c1424c0f890a01ec21181ed0c7e171e2ee85c6981b03441ae4c0b83e20a0a11ac1970469302617480d106b5301e174835a97870b9423282fc837b066423381bc8b932f0c2e44c05815e087a143c2c3050d300e093815a9803125c046820884570b1c11542d3858206241694bff844e12fe25f84bd088107be0ca807b03dd04365598a3d021a2cca5fdc5630a192efe16f8487177e2fea5fec03717f12fee0ca808103dd2fe622582ec8be718cc2f94a77819600e41ba8bcb0b2603922cac6330b2929b65368a7706e229925fbcbf7070e0dbc5374bf794da0dd453b4bf5885e10c42964bb388e22eca16ac18d05a92fce25c82bf015e08725f8c57105992fbe224802f034d2f062248bc097db1134242819500f62f4c0f685c10b612fae5f2856c974302040f645cf8cc2173a584cb0908a211345d04b09961211245854be981b20d7a12bc2bd04ad2f9e33985c897cb147428d8440837f06640df4bb383322eca5f1c2c105ad0d5625c84ca82bf148c1aa83de82bb05740b6815e834b111c0d24be18c8616ca5efc53709412f7629b838709d906860c881a097a706445e94bdb8906127a5ecc485093d2f5e0538141029205ea321c65d0c85053e0a780a68afb15f432b84ec97ab140c0838262834f06440d345ff8bfe19842f64bd3806a069a5e8c017001e01ba5e7c44f00760e241764bcd86ea032c0734bcb88a2069a2c9c5b50c8e164a03bc5ff0cc2160203ac077001a01d25e4c5050ad92f1e24184a084530b1c11445f98c6617e25e2c561099619c45e1c6730c9117de33085fe8aef15dc2fb45c18cc217025e0c539094118562be8614977f0c7c2e2c57f0b892ef625086638bfe198432046058ade132a2dec6630b79089616382248aff15fc3024bbb872a2ee22ddc6610b752ee617182ee8b8719742e1458b8c9e162a5dbc101020a009a07fc10301fe009a16ac2c105a92ed605780c49767017c0e042cf85720b3a0d1c17102ea056a02dc1910345015e02b805b02f529ee1b2837715a9284e5d98a13005600bc53d4a139766286c01a8a12976700b401980391429) (ReplayFast.packedGroup 6 0x1141b0894106c201141b8838302a6280a4a0ca0706d6054c507449f893e016a49fccfd099e277c2758ce113be0dc44ed493b80aa322a24fcce50b6d106e03e83cf06410e460d081bb97c2127a072c41b066a0e440728999136207140eb81ba872303941c88999088e016c2d885b70b6617dc2c286431276106c1c8899901ca111c4b283270662270c4e48bc7090633ba49dc9cf0666106e20d89bc837706ec4a2441b81ca26c467b830313810e464cc8035007a259419a89bc865f00fc03740e581ca2732102c053191503964cc894113620b141638467038600340de81c503ba33dc1c8820508a611440cf85b7065e262449f80e5130d0cbe4d88941058a0b1c0de820508a2277c2268453083607741c8819108ce070c025800d19ee16c42db894d128e25244ad8575067e0cbc49d807d129d081616289b1058e06f40ee894107220714102805a872300e44c0893e840b0e444d882c5058e06f40ee820512bd251e06480cb1a0a251a102c9b119ee08144d88941072216dc4ef82c5058e260423381c3001a33dc4a6c9ed01cb165422b8bb901ca0c244e040e594160d841c58995140e042c06580e48723250416289b1058e06f40e283911302016c4a083910b6e17cc4a689b119ee2f3c182898c929b16d432389bd13620b1416384670386003422b8bb906c20cc422b82c513620b1c4a08467038600344a6824519c20e6c5dc494d88ae0b144d882c708ce070c00c800d05860eec5dc84eb099e08fc4eb4391928226c416282c708ce070c00681bd038a077449f803900b616c42db85b50c2216542f98647179e252422b89a117720d841c5839112a6255c26880cb179a13b41f4835092830b144d882c7037a07140ee8cf713f22504228899d134e25244a68d0b00b616dc2f982ed06020e0c4aa841112ad269e4fc894108a20b144d882c7037a0714017805b128200bc4ce89f908a226c416282c708ce070c00c800d19ee16dc2f989bd060a0bb41b0838306e227cc67f89f0934315a4285499d8ad20b144d882c708ce070c0068bbb0a1525064d882c5058e119c0e1800d037a077467b89a11282340c4ce8bbb0612269a4fcc2c513620b1c0de81dd08ce070c0068d09177633dc4af89f90612282a3cbc26b0f2d34264f682c513620b1c0de81dd19ee34244af4d0b807a00c44a04d09860a27e2683c437041534166708a069a070c144a04d0189a213aa679c2190422123410549f18486338418289f0840b0c144e04203840a33cc1014cff82aa03d267ec2c3058a33ee067823e8b9333042e4866082a7054c07a449780f6025a0d2c5f50b720692046c497011a082a4ecc02f034919c6663867093af134c26889d90716275a4c0c02f005a260267cc40f016e05aa67bc2c5058e33d6238805f038533ce2178017038533c622681a717c22f1a677c07d193a0262676c03d08a60bb42fa85b9034d33ae635813c99d301f467142ff80aa0bfa673c081090e0c82672c5f305d9338e2db85850131338616182c519bf036426f823e99bb011c5dd44e78b6a191c2734cdb81ca2b4c2754cd980f602620f7c48503dd335e2c185b299ab115c5dc4cd3807203942c9805a99a30eb46044ccf875a333623282fe9997069c664c4eb198f191c2da4cc5808e2ee2661c45705dd06ee16282c700a606ea660c4b9099132fe15d85170c75321e0b88175190d30c62b98187186132f60cd8199044d136626e84d89977145c2a041f3804e2b2c0f94cb9845208ac0fa81b30881316e05b8c5a87fb0ff46584cb7981e0b4265ac11d0a2e09ca659c3ff095e0a842a74cb18316105a657c3fb082d175e2eb863e995b2d7c1828b529957074c57b4ca99952329a614c291185132a657c81d51705329e51e8b3703ae2b9a07fc0ff004e08e41314ca58c9a168a651c1070771034e06b80d302f532860218072993f293c1828b60993b0fa41904157824e0a740ab4c6580d23192116c1af0459095e07e8256993709d464cc5d70bc1325e246820698bf18ec62f41b9817606e41154c6198c2030a64ac3530769324e112817904cd32460348118991f12541044c8d8a2a15022edc5db0279322e020806e9913029414f8c02990f02940ab4c85820e0eda641c2e905ce0f7212bc4f304ad318e25b85870b1a18243288c629887310c3054be397c60312640c66f027d176e2d285da9853047428b8c29027d31fe02280a683e707cc114457b857617542bd827301ee08bc1314c7d823e0f4263dc1af044e08942b38c7a98b30d241a3845b18b20c8263dc17904c931e6238805f05fd31de0208bcb004d31d62cc85e305a131ce1a5839c98e304a41fa815a98df019c0624c6d859e04fc635c5a50bcd31a62008c02985b15946164c678822292a624c11d189104960918125004d31261488c4898cb03e408c4c6386920c1c2654c618b1616a262fc6490991317623c806b0b8d316e25d834689b313642b6421d89760872626c127189931662bf85ac98af01540374c55892a082a629c529050d31461498571059d313e05780c2989b07c46168c4b8aca0a1a624c51704e9311e2b88c45859e150432bc6570bc1310e30d83a8988301a40624c2b8ae630aa61fc5990b1130f65f38586859b0b3461dc59b023130e605b8348986f0bcc61ac4f301fa0ea2619c0b106920c2c2654c31859e303c0614c2f8972)) (q (ReplayFast.packedGroup 6 0x29be1c182ec94b3194c6b348c5919620f414688c494730e0c1b58a6e946b2a0c554813915e928ce1c18cec9463074c5194a2b99da2902513c2491ac6090a0ecc451170d07460e881d91462289c0e78a2a83b307640ea81c71471076651a8a5883a307440ec81cd03a62b8a0e8cb2315be07445804b2383ae07245914d8f970e0e2455f4a35839628d26c6c38d128d29de53b845108a62d5a6c5c373161d36265bd83891571361e5ab8b4f07022ad26c2ca4d03aa28a26c1cc1106ea0e245a644ed89a213b26c0cb0515560dd45854d7f96b629241858b769afb11846bdc45508fd32b66568a4d14860c0c5204cad995a0c2c1888b489adb0a346b64d7987920d6a6bbca49169e0c145ad4d758be618d26b9c221040d353e26f8d4e9ae300e450f4d6f88962c22596cb2b165a0c1451e4c9f993e2d525a9ca4d061e2d4a4d8c573136230626b6c11d12a515ae2b580d306b12b5656a8371159935ae11081de9ad315cc168406580ca04626b3c573099119e633c8ab69acb061408a4d63819e03d26b0c653182d357e4a384e0836f33fc0db40d981b20e72337c517023a19bc2a04d5d83e20a6c1094d1b9a3609226adc2b1043135660cd82109aa301340d64409856a15942048d5098d3062c6344d5781e20572699c0f11a65155e1f58556984b0fd46124d55830a05f43be428785360a1a156c2ad1aa1354e25584409aa312bc2a74d4f81b20d7252dca5b060a2e3a6a6c2a505a9346e14d8d1a9a7708dc69d82849a970abc1214d11809a34426a4c0d107312a0655780351501349601a8d249a8f0abc10c4d45836a03fa6a1c491041511a623482f89a832e9c5d8830b14e134fe0cd82149a7b016417e42078922081a69dc17304c532d617482e30731324e00f80f483c711cc0f1465d823e05aa14ec29d047a32d2305c19b033206746494315830601a418a43a58c1e179a18ac2f301f60f0c61c860b0b3217ec30d8115062a0dcc1d243b988c211fa08bc0df030a0a4c1f5865d0bc6179c2cc85a5022d06fe5dd83b88207098c1308103037d2f861e48be09a7312242584d37824e0a7469ac237050934ce203815c99ff06640ce8260822f33fc08b463f881a2fe428a86210c7d34c61e5850a9a5f08f414247e98fce0ef43f448c184d62302696c1af1a59079e0d781e69a5b08ec1304d2b876a0ecc08282fc9a530ba417283b285530aa416a4d278ace142a692c44d00b5348e0588c4282030edc08083b2988703f4621466f8cde04f2690c1a903c1310e17984f31885347e07d811487f30fe4612400b80160262083c10704cd347607e83a683c7018c0f14d1b847e091268cc16d07bd310e6218348820304041ae4d17835e0782095c3e107b604ac6034d1588aa07a2689c5310c75344622f82f69a1f041c1324d0d807a016a685c01900dd262622f89889a130604682c2930cb9178631085e09a070c9c19883e0892f00d424b8cd799ae016a67fc165027933f61c48cec99f30bf405d822490ff09dc12242cd8fb62254135887e828f061416640838106051a1fbc3f70a9133de02f81be828f051c0534cef8efe01b43b04ce18ace11f4284486f99c221ba672c02d14593386179887099a30bcc1d44cc7835e099265cc055178532d609382849967159c2844caf84421302655c0e7000e0262651c875103e0a4c4364391889a0e42650c3cb195d07ce65e81f2990b12fc65c45c989721722632c18318c930be2b98c2e977b11845de4c71806a016a636c03900b5314601b82ec989f0afc67c4c4d853e3132622c187189d2fe61f38bf897ff060c5ff41b5820606d24abc03d12ad30ce1488cb498170e346684bfd8a4232ca5f4c18118a118ce0c58c7085b70b6c5fe4625832a18ca242c1910c490ff61e583fc80f701ec24281ec97c3140c642446388c2118c2b6499583e226525e3c04300dd2ef6244845508812eee23482fc941f01640bd41b5836a0992359c1d919551ac635886b30881282e0c08187030a1d72503c62b0c25280e25b80b10bce17942c6860f0c9a30cc06249f9816212dc1a449f3831a105a2c0c085041102d62b28548812f02c405a8581012d261e1e78987083517e62fc85b693e3054463f49ed86ea13aa4efccc700b527660eb89d893b7014c65045ad89a218da2bfc011177100261e782df0836180c2bf86150b5a00241a849d78bfe18d22bac43706bd02d605980b50ae9271e56984ec836f098c132823b036e110210ec0b7043927062b984b7030e160e4d882d08017160c00549b1981617924d3c0d106b126861748be8933b100c65849958a5604bc143498d8ae214546224989809a06aa4c3c42106a126062be860292ff16e45e949738a3e0f6a4b4c21504320a6c10545bd80fa025a18fc07d09060c7a2bcc5bd0af1257e2818ca292b701f42418bbd063d255e01a802f1431173e01e845305d908d622884d300b608d42e785b082a7054c1224955983a016a4a9c18118d9253e229803d034d25363238644918f0a4c463494999ca19624a3c0d101e9250624284a082a726640a9845308a227b20a9c9bd02a6261467089d307122f3c2f8864709d613444e3449f807a127a32dc06f03bd054e4de80e5007a054c32d85b900b624fe0e389b882a700f467080e502a625cc4bf896906e225020a9cce1019e054c01e80e5127e25060e3849e82a7) (ReplayFast.packedGroup 6 0x3e435645a784ea1bd4057869685cf1ce46e687330b4e1cbc1f585ab0e6a0b9c34b45ab8266169c3978dcd0e66009400a82e507e61cb435680f501be0bcc56845a787960fec65a42e7823e102c0bf82750dea02bc25c856f057e0b9417382e917f20d3431f86230c42169c2d585cb0c1a0a441d18bf313f2199c5d14541895e1b7a271c18318dd102605884b718b90f6e348895f0d3d09d6160827486830b9c174897285b30eec22e427585c60b9c174872d04ea159439c86df05b20f6c39a83410d7e10241a18499095e1cf42b7851507d237442eb854088130cec271434185c60b6413a82e70dbe02941a1849908121cf4658866b07961cba16cc69704ea159c39c86df0e5a086c16c8dcb08020ffc1fd86bf0e7a1cbc38c8091068204fc6ea471987e61cd41ff873d08021afc08f83fb0e5e372c6e885a717f21ccc2088d288b4f189c2d38dd288bb13e4694427585c60ba436f8275093212bc19b833b0e7a1174335c697003a0b8c00a82e90cd61afc641806f0d5a1cd403483e514d919ae39c856f0e5a0b9c1748dd107d6175c2a08c8d1a5d175e25b8697003a0b8c00a866d0cd6183c32689f9098a0c0c185806f14c909d639c86df0e5a12dc20782c7087a10e417182e709c60d0c1f9840107fe1cd435f873d023e14546e8856f1aba085438c852d03d60aec2b6827509e2175a271c6df0672138c074873c89c71a5c36f80a5067202446e5872d0436375435f87390d2e0b6417182e9027e117639783cb073104fe148811d0a2e0aec2b784b70162103c1f5813f185232042cf849d0baa182431d84e31892308c4fc845d032937566ae87189ba7155c3564d2f8a2234ba6e8c6df05160a4438c81f10421320e1fa8c829b9f30143994dcd89f20f246944cbb852232ea6e5c1830d5934be1ed8734990704a464144db89b60d5a43fc87f04910f4e2b683d30915150e2a1856c99df08dc6dc448b89ae0d72244c489091615b24e0c4ad094e1102403c2af02b90aae15582d28cbb13e41da4443886e110a042c219010a084a281cd2f100d1326677806b00d21f42083c503020d110e0fa8672868f104428540938162060415c840f1ad227042f3865d0bca19342f3860f0b1a15cc0c384c9096e02c422183470186120c04984a10cc6121a607cc0f018104fe08e8291027d3726052815a9b8f0e0c6284dc586e233b26e1c5510672086266dc0a51a8d265626c823e82c313440658cda818f0a6c4ca40c1818205840634dc186f60de4560428582e60a124a9c571023e0fa44a94dbf830e2f8e0588be313f1326e1468c19023a326a697cd4d0fcd2c562928d2e8393071c0e48a3c946328c458a450d89f614326dec4b7188536ee23d847d088136e627d826297270f2c28745798af206aa0ddc44d037634924efcb930a95276e0ee89da89db11444ef84ec9b6f13441a8412187ca048263ec069022915561f38c7c8aa715542a9834d074e0f4430cc6210c3136d623282f89903320429f46578cae0b3a17fc46505fd149e02089468a47148c29384409b67004c01180f49927003c6494db1808e0e3c5dc4a09870628226d7c21b19e9354e18d8d53140d36b62dc89d89b5713e42834da9803203d218ec40f08160c72503c40b1b510d3e205840d09a20d3a1f6c40b081a13441b683ed140e0d3a1f6c40b0a6e0db41f64da98a6e0fb218dc40f0816120c18d431d80fa0c726a9c5f70c51121e2418320832b06542434c8f858a13ec2b642fd80be0bf227fc2b30aa111c602b81c285fb11c417e43b789fe0eda13ec27d191d332e1808a42996f114466545db823a176c62444d789b6135c2b64c9186da2c12586c371161931d623381c09843061c6104bdf816e2f7a27bc4f709ea11025dac5730bd62ed41aa4c65830e09ac63a8c64972712946a944c9896e13225a9c18716a5171e0c380b10ae612dc2e34b7789f20f1c28340778b7a01dc18f4b53996e031259bc18319212c762cd8d6888db13e41db40a181de02840ae4101884a10a4695810106ba006417e41d583aa29245bb8311169d0dde5bd8b8106ee2d5a0eacb5306260c3452041cf966e2c740ea81cf15b911a617c846908da15b252dca5b1725369e1828b569b4b31e4234822a9b472bb41858a289b4332f40138acb00a608aa6cfc18714b1367617382e30685366e2128bb89b33061c1674d87830e15cc50182ce974b0d341798ba48b7f16fc6c48d869a7b12dc52c4caf886234f22d7c5af16a22e041c48aba966f2cdc6578ae680e301540384d9796a20c445254d9596a22dbc1b98aba9b2712bc2a84d91891612c26c5c4050aa103a6158855081c703a400180e29b07119423f4825851e20926b7c827112e0a44441446b892211aa6aac4991add34b60c18d549a1f13f46964c39897630e214ec52505390fe628f83f899ef140c687409788e233da03cc079012d359e2b28d7d0a952c7658e81c715ed32be0e58b1488c3118422b847e8b7f361c1bfc37d06fe2b020edc1db0b7e178a039c013003601ca1b2c36906ce0dfc1b28ad6982304642cd82ca8bdf18ac2f74ab191de23e4146884c955b2ab46c58ab0955b0dc41c48aac8cf3360c33c8c108b5f16bc5608383156916be1c3838516ad121e24385af0c4911ae2358cae8fd31fa41e083c311ad2c8e19b854c94b3296460b4b01966e2b8e59583111479))) (q (q (ReplayFast.packedGroup 6 0xa44337425f82fa155a128c4f50a1507260e48add15ce073451442478e2e047435e42138bbe2f9c2f382bf015e061c330825502d5078e2b88d9917d21a0a0e8c03719b1063e048818e837f06740cc85aa834706640e8413f88e6132c32886a70b1a138a054c64d0b16066425b8ba103c6132a053c25f0db101e60588b52804b061c2b9802480471a1c37086e90dba1ad43758573030e280c5f44021851e366200dc0790332066c65e82250ace182c01080a70802006c2b28c2502f202a4259843f004632c41dd83cb06ba06fc09f80a5055e068a09fc13f0dc9029e65e85670c16066c0cc82250036004c200832b065a0c9c0d18bbb00de34fc15386a70db22cb413586dc804301e465e819b033208940b881750aca10fc011802108763284053832507e60f7c20b83c9180d029e03c8cbd0332066c11280a902e2159c3058ca102f205d42b2843f0046006c123841707c20eec1ae81bf014e1a64350868f1b7a1a72053c079197a066c0cc822502e2091c00d856502ea2eec20b83bb07c202a42b3860b1942067414484b3014e1034109817f04a21c2439f871b0e8a0af427980fd023a0f9c28c8553177d094621f802306ba310c388870d07ce2e92109c6c118861ae209fc6e118861b62053c079197a06640cd8225015205c42b3860b194210b400982470aca05d45dc801b02f2105c21f802307c20d740df83bb033a0a2425987410e961b143a883e7014e09441a184af0dc9029e362817f00f206640cd87530cfa06741128175197a1594144871f0e8202a401080130122029c19d8213027e0a2c3ab8c31055a1cc2123c079197a06640cd8225015205c42b3860b194212cc208824684c305fc09f425184a20a0c35c86bb0d921b0c13086cc85070a0c39087030e3a1c8c39282bd09e615bc31f4283885a10ec0cd8283093212c4108828b07461c4c3ac875b04c21d3a1d1c17f1a7a0e8c6a6873a8747047415d817f081e145c2b78cbb0cda1994307816b0c760e8c4fc42839a7e1b9c37586d90dc60986279843c84a31d5c38f86c5052205fc1288d3f0dc909463a9842d087612642588d3d1a9a1cc20dfc567037d091e19c843f004610d419b83f31a7e0d7469586d90dc61b8437283bd188501e603c86d6831f126469f4079887201e209dc19d03360a8414140798e0210cc37885a70d6e0a4c0c0819d08ba34142f385a500f2091c06d813b0dde0b9437e83e90c4104ee21986f10526060408e813b0122356203cc7010b4e1adc22e86ff05361bbc21986f1030234142ef85d5186604742f385a50bc616641498573057219ec0ce818f0332091406d813b0df21aa420784b7197e13c413086ed046203e4128811302d62b7c01780788b4f06746a54583814a18ca22ec4330de206740cc86a904d616ac37644398562066c25782128867353436b442b833a090a1b4c3fb07960e6a172c12f05c90d9e17986090c2e0d242ae8cd083cf12dc0f34365878e11b21b1cc8b17a20144027867686832ae46e08aba85d30d9c1b4836506810b960ce819b0a560a22171c18102fe1a5213ac10b021e29220f3c5730b0500965018d68803b01a45a94015803a005403782e903ce0b8c172827514b613440128b8915fe00c41b18cb6804b134401285a703ce0b8c1828afd082200bc5c6836d196d0d8e0f382e305ca296c1b8827485d3079c51e42e783ba11fa0f3c01d002a01bc13a80250b4e079c17183cb08221abc22e836b06da2d5a13ac2e305ca0ba45238b59060a2d320e4c1c91461079e0f3801d002a01bc21582e308660b9423f8cac83cf007400a806f05ce09d413581e70b9610e20f3c275003a005403782e505d21a241b181e712be199a0f3c2750e1e1d0c3aa85c708e6079a344c2750d121c2c34882f31b7e1c52344c01d002a01bc2e5c1af03bd0b9e173801d002a01bc0e282e305d2291c5208a51145229dc26885ca8cb717ac61e866085cf0b9c034868c85cf196c00e801500de01a435181a90d1212e417182e5195a11cc6a682e70d3e19245f38bdf0d3519ae2b2854c8cb7007400a865a8ccf1c2c38a86911b9a1c3c21c82f31b7d099627d8264850b06a414242a38a420a8c201854c8c3317b45e7445d85c60ba45c08b6f06e22d4221ec43d0c32048221ec34d1a3910e6034869087530c2c1d443db85222e7a1b1c2e505d20f6a16cc0a5100d009616c845d077632c422e83bb196a199c3638439086610ac21e86b108ba0094171801505d21d3407a80df14f62b341b18ac88ccf11741dd8cb50cd511761fd8697077610f4215843908661174333874c8d7f15c45a946ad85e630e234fc57309951a5e1fd866b87820ef4357466787861ac2311cceb1b3118860c0811f027914fe28a85710a7d183664c8c328baf114c68645cb9a1a0dc466445ab89f609822d3c5a7002a0074037449f88a6127a142c23704c2097c2b182848b4f0b8c1728d768a83158c285437388be35421a0cad906e62eba173c2e70e7a09d437a82bf0d2e02bc39c85410122169c1a087350816172c35f817f023e030c630872d0b0e16ac3048dce8b97175c2a0c2e70e7a0ffc6ce82e70a821cf22d3c2e707fe1cf21b2c3bb06c90b9e13a86f50b96169c35687390ade0b9c24c8697198219442c68c4085cf0b9c35f84011b3a175e05286de8b971ab40c186968b570b94174895f0e0e) (ReplayFast.packedGroup 6 0x7c0bd46a5912e09b4488443b81f210ea083c10716f91a8e1898a428b232f2c2c842a18542329a083ca4b06162d72016c02d020d0f1e5e182f9001a0f1c5dc46a1967a0c3c51f469f937a251418889cc8d3b28a4576830515d51a6e57b8aed06062baa171c2e315511a6626e82428d2f00ec55441d9889a076234ac10b142d09f664989f0845701a43bb4227858e08ac1138bc9017209f2041c33501051a4e23881de8d230224104468f88aa12c2292c44f08a63554589447188ce11c20a9c5250a52199a0a7c0ed004d020e0488bd1010627c40a94083807e020c5e8814e89631224258401f802e007a346c4d7180d151e2a3856c8d1304ac1ab45ad802e16b2343c3c90cde0bea341c0690f2119f63af826b0f0519ee1358880870b0e141fb45ad801a16b233bcc01068519ce26b80d3180d18fe493881504d6244a31dc63b070a0e1c5c7463b971a0e245ca450187062b1227ec50109fa1102249c4930ad9053e0a78bcb065d007e00f81088a8b15142b6463789ba14b2308c42b097b14642a5429d897a12fc14e820881cf271c073460189ee14222ecc5a90a9516f60d480e509b2097424484408b5b006431f45a98ac614222c8c10902f5158611e82428a7b010c62b445f819e009a21ec5370a7a2d1a20fc5190a910e4625b89b080130cd466180751972010c037805106ca008c19981c513b6115c23983270796002216ec2dd0b110b8e5778af515e213b454141fb83f6337a106c20d04910b8601985950b0a32aa16ec5fb062d0af666f824484cb0994028806e83c7338c0cf41bb88a231b20d6c4830a6e19a42248560835700d466b80350b79064627c8d2a8097120c0dd40098532120421b83fb082e05b400c804b06c2142c2a084f107c20d7c0d68009083e06440d5845f15ba2a540f18b2083572d745768a9b16c614dc60f4191963e117c5b04009887a06445b88b8716d22dfc55284d108a200220c8c191089a0b8c0d585b1163216b459041ad85ba0b845ac41ab889a064417183910b6216cc2dd85f70c6e190c0d681ab09420af425c856f0a262f144b3831d1389108e5ad8b1b08be108a219c035087d0f661ec832589260c921ebc3d7086515d629183e08ac3253427744ed819604e401982550b22039a211cb7916da2d9458d8b7508462dea21ecafb15de2be456e8af515e2108e0c981a283f7306c4d041a38892120c16f83cf09a218e421186010c2a068a033c067030609bc61d82a6825b07ec0968c4b045110e622a8d82886b00cc09c8bcc880b05040bd43f787ee101456b8383159110161b5836d159d0fde56a8ada87bf13ec284435d95f62e140eb8a5085cb08846a142e3889a0682150c6b31b090a6627b850a852f0f246d54295886210a423f42678a06205c147880284ab17dc308898684a700bc0e984ec848f119c23f42138aea0c920f1c035196d068e24380071b6d06660068da8831f1014609416186ba146c2a6413f880232c2074c4af01d104ee25184a909ed041e08581608153147c1fb40a789f2142a039c3e90869008e160801b00e602bc0f18023097210ac14580a70d7a367c6188499012234fc35a40a788560abc160807303c610ac14582a10dc101ce01182130d05008e00d81e30972008c03986990d261a1c05386a50ade0b9408e801b016e103c215828b033a06641718695059e179c2ef8c4f17ce32fc07b821f09e20954133868e814f10e434340738276078c0118107003602bc25c86e10dd615bc05386cf00e604fc0d140a78dd615bc20786db0a2e04740bf801b015e12e415f819d033202a42ec85a90ac230cc07b8253014d04ee0f1810702761b740bf801b015e1b841ff89f3031e031403486a6831f161c3048c0507921b9209dc42b0516361c370410788560ac421582a502fe006c05781e3004604cc25c813b0e761ca4123856f020e317436841078ade05fc355840f003602bc15f81070e0a03e405485a8820f103c00d80af057e06740cc81070e6202a407d85a8827710ac0f1828b003602bc25c8d9f031e30c2011c1e308560a2c011829505320a5c09d873b1b0e1d2214cc1e300460a54215828b0dc21bac14c82a19b0e1b7214ac42b0d4a0a8434340238a5e0f7c099842b052a008a1efc29b08550b96164843c842710ac157868683c719cc3a386770eb61b2c21583df0eb20b943918517023a078c33d873683c71a84365817f003612ec207842b05160afc0ce81990ae2078c2f385df189e18ec07b84f10426099c38943df8d421b2c0bf842b051614541f4867d0e6e0f7c6238091093234fc374467d885619ee15286e88cef10e4374467388560abc374466f80ba283a2f0c12f0a560a6c69a4435823e0b5c2f08d0880c310d4233846500c2009a336c3f1078a105c0b78c9485cf119c1734015802a2702221c0150885199e00a8dba8ccb00544ef4523802a148a31fc0151b41049600a812489ef005427b41b7802a06da30bc0151a89182e00a8bbc83e700540f945cb802a321207fc01501fd12fe00a84be8b4f005463b4557802a19ca2a9c01517d5146600a8be489c700545db4027802a009a220c015088111762108668887f134c65b443d88560a9434a443b830a3042219c1770ad900862b88020885b12e434f43df8526254a1d1c0b118410ab62278dc6854f061c6b44289802a086c00d8aca8507)) (q (ReplayFast.packedGroup 6 0x20e4358883f01f6207c1e0806710811ac63bc8069108220ec3588dbf004a0bc45f086ea8d531f2c35483c9107e03ec1dd877900d2060c41d86c181622e841b385868d630b0441c46a9996611cc3e5877900d2060c3bc8841096620ec2e38ba1107216344f9865109960ffc2b788428d470c2c4fc4463891e118a306c60d17d110b66b0842c89cf114427346a19656127c573466d96562b9c59a870b16750fc65ab849f15f50d4e1f883530cda105c2b18d188d2705b41f04615899221bc52146019b1e2d522e5cb5714a20c445c2454b8856141c5fd813b0a950f661ec83070d4516fe2df84110b5d10f629d843d170d14e65bf8539170114a635888ce864b02a419285488a4b113460e8d2489cb0bec17c800d1b35121e03e848689870d6c12244a58d2607a2221c5251611036626080d887ab10ac2a642138e2633340ea40d78d422d02045c0d701160f54109441d888a13921ecca4d06122d7a1a8c4c31a250c861c1836b16e5082e05780b70f35021e50587ce803f082c3608087003d09fe5b783711701081e25286008337066c1034089811209fa0d1c5290b95001601184428007022c1ec4001805e00ac0188a8500c6284c547826d15260e3c54484d106c2000c1938a87072e2a341e783510c2a000400283331522068c20e86030641117e0ce845e878f0f04354429d88ca0f1a103c29d040d068e1b681a28b7b06742de46658856199221dc26b08751bc603e81e28aaf155c2148c0883c700d40f14623824a056a116ccc702f208b227ec6f114d906de27e81b68443088461343418c460d045bd838716e91c865b78abb06ea2e022abc9a70252155a38fca5114960db4523471d967e0c2451f471b8296050c5e544938022342a1d8c3b1075e124a38ccaf5093e2d42271cc93128e138a38bc4d309cf139c0d0471596c6369c52841d783ae33d2389cd770e231c441878cca8e2329041848b488e170e0c24f435f87321c2c1af470f9b4a02ec17d470d9b2e2df2212c33b0421075e0eb82fd084a33e2385cd49073d089614482248e13062c2008c888e0f100416c4705969a2d5c1b68b508e0700c401d8a1a8df305140cc45579812269c218857483af0bf42ab8caf0449053657a8b7d03ae292a0a2c14d028a05ea37ac45109ce069a255c42b0956153628c854c89b7147c26d46ef8dea1bbc37c470187920bea37fc8991b0e1e2a37ec4d718111be66488b0a8deb2c445868b068de328e4530836d14d1194e3298d6882c330540b046ef87060dac58746538ca6131a1b9cb1706e62d22016c44500590f4e42c892507d224a21dbc3af07a509d613a83b68ddb1fbc46088ce8dd71f2c13588368dc71b8c3b046e98f261e1c14787848dc71e5c3cc467d8cfa1e1a367cb47168a14dc5a146c780d21f5234cc6990a191aee5258b5d060a2d42352ca23071229ca31dc7870eee0a4c3c945018c762b0c2808ac68cf71b3c3ea45cb83ee0a1a286c24319f609221dbcb9114ae0c145c542758dc61b1c529426d88ae331202bc01900ad09a613482c10a1a09b42e5426984d2115c23f84670392115c23f84650fa20cc420b816f0dd20edc1e0887084d30b0426486e9148228f413686bb1995043e35282690cf50436086810f04e9118e2b6846309811ba62648a4884eb2ccc13a8ab88dcb1b945994493892605ea2e5c4c91479044621b83290646172a02bc0170262015a087c111021e2872277c457048d040e08181bc839b073451781c7146d07360e981cd15c113a62a0854a883313bc20c84e88dcf06146b4414f81e6053a372ca4903a62bca371c30f06022952312c4571b050a46371862512520a4448b46e38c4a0a4c146891a8dc32ab46c043f785620fda36dc6db034d0fde2578d8a870b36541fb83870709124e1eb80d2891f123c24946df83e61b7601d803714f90d661f9835881b3154c2a2842a819f033c06c42c5858a13ec24446018956180236dc03d0db509a61378269100119ee33d86a484ff09fc353cd07047d10be15885d881ff13ec07f426d84da1a9a213c42f084e11fa359c2a5043109b635988bd04da1f9236dc035007229fa36cc3fb073d1b5e0ba82288da31f5c43e826b11191b3e3e9828f0fb91b3659d8ab307122caa177c45905dd1b2e44788a5052620aa362cd631abd0dde1bb86c5169e0e0c5ba46c586fa0de45a8462590aa218c14788588c4737041a083811701172e1af839883e72a640198ab4837306e40f9428382fa037c1f5828289db2cc454b8b2f166a13b4559439d873e0e741f8835e85d30d8417445c5950200cc54544bb8c4a1714673409999b2026403e8b24805b0dd4016431589760c52221c427088515e601185ca8aaf008c2ab412d8d8a26e205cc0b902590b7e0bf86228327064c2bc419585be06522edc2910bb503fe67f80fe8d932244179888c870b0dbc1c28b9c84ef085413b82188d8f0c245c446c581ca071c4cc46c38d8a1b0a352c6a5101919ee33d87dc8d8b35bc149828d11151b0e4198825104d138e27183b48d83022410546bd905a0a4c45440d381a6122a35dc2fd08ca33dc17c46ab8d561f9235ccae919da2cf235bcb4f19da2bca359c26f04d21f82358c29111851abe14688c68d571fbc14787e2804f03ac07780268d5303ec08c83670b2d1a9e43687d104d621a2276c36f09d90ba61ad82e8803f) (ReplayFast.packedGroup 6 0x13661b189d081170eb417d808b082a13622c4c32713fd156e0e285d688b7173c4b143d186fa282218ec31d0bfe31421b1c36313a90e262dc863086c7266c19b8333139628cc4df40a78792029a17bc383071226420e5c31f0cc60d8a026c45b081e10340e5804d00b617e417b43498c12187c1a4855b07a114260348347187e04521d2c49509a50b2e09d8508856704dc17c8463024e2fd2153c2a7074a27e209bc4d905f503de07b847312121eac09b88f90fee01a42e3890081ef03dc3fb813711f209ac1ef88e4826f353445c411382ce0d1a07bc11311f203dc154890a81ef24043d580b10fee060c0348347078e16242c389070b321824484856f18c627e459b82f101ee11b2089c7ab0fee060c08982cb0bce16340348ba11201044e33b85e70b1a178c2cc82c90f561fdc0c189090ce601a406282b302ce024408980db026e21340c581568cef1fdc37389088ce723e44778ab1051e000c485466f896e30aa2f7c8bf04d61f9a292c44d12a912a65798b79153e2dd403e8b64883f1c842928ab706da2b02074c3ff0666304c28483ff01d212a4011852f066a0c9c1998009083e11ec2648a29148a293c0bb8cf084e7047413945c197ee2b043588a248b4f07940c0817f0f3112a625483ff08ae048a2c8c8a30dfe223a2c0c79d11a2232c6c388da80df16b403745258e420dbc1c38b7280f701ec292451980f614622a6c07b0a9915b603d871a8ad301ec34340d980f60362252c07b0949007e03d801e876301ec1d8455380f61bf22a3c07b0df1051603d8144876f01ec1db454580f61a3202bc07b00ad12c603d84b0891f01ec247454380f61512294c07b0b2113fe03d854688e301ec23844d980f619ba244c07b0911122e03d848a89af01ec2a144d380f62f2224bc07b132911a603d84d688c701ec234445380f61362225c07b0b4d0f6e03d8552878b01ec2b6417b80f605ea1cfc07b0ce5052603d8141004e052433743558b0219da1a3c18318810b6e0f286af0a510a7e03d846281cb0a7c07242c7882610541cf42c3853605f2156c4f91a6107461938a4482fb10ac27d84d2825b060c58e8b3681cb07c4140817509fd023666284291815021e0be8d2d010d01ee0728999127e266403d832706660cd419889c3139e259403e89c880f701ec07284730352058403d84730d3d01ee03d8985137a266467e89d280f701ec4e785ef12ca26f44cc8453025a00dc02d85b70be617bc4b289bd13a60ab419b89c880f726f44cc812d0bde259406d82c30ad20b1c03d89b7011a270c03e8347139101ee229803700b616dc2f982db0b66190c2c285b10b82125c03d81d083df01041c980f5892603d203dc17f17b201ec0f781d112820fac2b783db194a0d52081c46702050c961928342843f12e410f41bf837e1baa1b1c44b17b50a7622b829c86a717bc1b140d5878a0d4a044c0d5011110160a485ef08090446193811089c736cc27143b7876e1a32311c42b0c451c162288716895712ac2a84287825e14ac14346f187fe364a377c3cb082d1bae27d86168d9f11cc0f446b58932336a1ecc3d91afd05f60be817f03021da2358c36d14411aae5a18b3d15d228cc5a346a9848a21fc66f45198a322f22348c1c500e911b61e4846c8b7b2f542de8cf68d1f10f443a454d88f615342924539992631fa21ec6cf087a14e2335c6ab00d21e8232fc91504d624a22f7c339066a26f4096899913a61c2c4e44007800e08d22c9c04100de014c66e8160822f0f0c08b454f80a60582292c5050d1d13fe616865e899b13444f6415b82b617620edc06d030a15cc23c81db0d510f9e07d817d07ce1ac406f84cc86d70dac23381c8871b0e3460444bd88a200bc0e9805a89470eb46da44038082363203ecd25089a120c03e82a30b6214942fb8c9c87f3077403a43cf8b26038a190c13905450ace60782a682b710ac23d847d0979000e001840309fd034e2a481230a3a146c33340038566000c201833b02b9000e069832b01a60cb4069899d082a100c159815b0006153a15ac5ef05d909fe382832104fd05860f0807481a7034c15a84030aa212bc06941238b521522069c99d082a100c25182b302b6048c069899d08060e340b040d388060fe415985510666034c07881890dde236c46c879d11a21f9c46583cf00d2171c1818dbe879f2c1c58183cf1609034e06984a38806054419d8550854700d46748c7082ef00d40178a1681a7267420a840301a605dc34840d388060a8c06982b30cd50a8e201833309fd034e15183f9133a105420183430946034c348c2b302b50dae0e280750541034e09981750d221ad41b080d30e0a00f437581c50bae16dc2c2809915420dac54e46eb80ea132438f46b58d6a071403a84c914551ad624f8a990de22d2a077c0ef00911ac608f8bf083cb07943e544d39a76039e0a983de8193134c06480e68d5309bc16843a78bc6166418ac0fb07822cda0f2c1e50ef1082603a826883cb082441e81e5106a1ac441f8315107508260f288350d6220fc07d83c10ef2060c0578069079603142c485990bf6186c08a80db0a1e142c23984f1062e0e9c1758c7283cb1c8c1608839058e1aa435a87250dd606bc27d8d0f0b5615b41168237092a08243338bd103c91c9616088390ef21ac441f80fb07822cdc2cc85e3054e2102391c7790582)))) (q (q (q (ReplayFast.packedGroup 6 0x9ec11b823d04f2134c23084bf00121054252404d86b633dc66f404399ba0cc419a84570086134c230800903be0f2c124828b048a2ee4006800f009a337c20f82c10b01013612483bb035e0b0405e82b7082a0f24026856b083e23443ce87e70752235a021ccdd048a09242b2807708ae010c17382650926125a03bc5650a2208bc0ce828b19ba0cd422b847300ee148c233847b0392089c439886b10ea219c2b784b9099619242ea8273009a079203bccdd066a284c26e8565033a0c9c199833108ae2fd4296847f069e12040e2841f09da0b8c0ec81a700ee16dc29280e3158214dc55d40e381c604cc16082b681c7165407182e10d290bde15f84b905ed102e5148a51087e28ea202c6710375006600c8c06876b18740c843b38aa21a3a0a9c15309a5070663c81de80af015c0e04105876a0ecc0828bc2854711341514037806e00c401e8a1488070abc6a38085013e185a1fcc2af04210fbe2f3858d068d0fb610281e087af078410281e887a3337428543a981f6060c03486c082330f0407d818504d613cc37385e30b32186c1d48118876f0db468043a580ea29321ccc04f00a2151a1c4c37f1b110de61d2866686df13fc069435f873211a41af407796e22dfc5278abf00ee2ce21b1c5b5084215f21a8c02f1ae10d3e1c5857f076e15142458575075e0f5a194c277092d094e34e8c9f0d761c546768537169a094c520431d808a02946b1431b889e29ba12ec25d03bd006e10d801b097d00d601a8350860b00d462f42f7806a2f1215ac035197d072e01a857a82d700d40b54191806a18f20b4c1690d2e2baa0b4c03d00722ad20b1c56d191505660288c8a82ab29445148a3b0866285a0a4c3bb0a1d032e3d080690fdd022e23281911b6901de08580cb06de334a038c1510856052200ec26b003901361fa81290316056201ac035009a01c403b833112f101de01a807100ee25841b1897d009a27541c38d53064e25c203bc071006a01dc4ba836312fa01344ea833107da25e203bc077009a00d41b1807112fa2754198832712f2354c4b84077809a00d41b1807112fa2754205896300ee24f4198832712f225c41bc8537063625dc30184030c5a04cc1f74077806a01c4026838f04da25ec1b1897d064e25c418d8dad0c0d01c619a804d806a0d8c4ea8163009a25bc4f5899f00e216c45f740718bee0cb418d89e2809b01c40b1804d06c627541c1837107a2283450289ab17de16c42fb8305063627d404589fe80e301340b48163006205540e589d5089e0d8c19682ed0bea16e425e8077141a01c44ff407793aa0d8c03b89dc83970d8c4ea89ab00ee26ba0b1c04d006a0d8c4ea816312de27ac4f481cb1aa60cb44f141cb82c6252c02689e9006a25bc4ea8379070e0db44f3898b056a27920b1c04d13aa072c0b1838306e20bdc1e88959140a0ad6645840300a2013c2024163839601341b182b5141a26ac01e807102c50ad60e5836313aa0ad401d807712ba0d8c4ea803b00ee0c7450883f9136a00fc62b89f7081a15dc30c431d807e275401d807706c60c0c62b89f6856b0ad4194834f007a0c721a7c36313aa01dc181899312ba24ec4fb432986c6275450889ad007a01da15ac2b5063b0d8c4ea89af1306250c5038c8b040a18a402a89970aee10344d142b586c6275401e80771326257464583f900aa26d44fb894f0bf210320e3c1c7093d072e4ea804d006a25e41c18155007a258a0b4c36313d6275402689e90a6e106432c862f140d058e19689fe80ef113c03b415593aa113c01a836312fa25e403bc2b5140d01c64eb831a809b00d41b189d506720ca44be896f12e2120c18d86070bee16e42f68641179e258422d803513aa0dc41be897512ee258c01a836312fa27545e0896d02aa25ac20184bd127900d601a804d13aa1364224831d00ee058c194898f00e210444fe4071806e112417685f50b720c74187830112a227bc02080710ab626920b1c03708920bb42f8862d140e17d42dc8bd3135501de4ea84d9006a013401b844905da17d42dc84850be218b45038077065226aa03bc03708920bb42fa85b9090a0c744d2404d806a13644ea804d00ee0c9c198816301b605a20b1c9d509b200d4026807706620c9c4ff8a070c5e196431686450a6e058c4c7838f04da280422e841c82d326944ff898f140e0e24242416380ee013401a84d913aa058c4fd834f0c2618ac503833113fd058e1938077809a278c01a84d913aa267c19489e90b9e281a026c03513aa1364207831f0c0e16e40268bd3133d0136198840f063e180c3168a071356103c0b1403589b2275420780350b1201dc1e8804d13d101de2c484d913aa01dc19881690652278a0b4c40f133e058e18f897f0c0d01de2af840f02c605a42ac803706fa0ca44fe831f00ee072c3038c5d0b72175c4d4440d881e10346884589882200d44e5404d93562f4c2d885f7063e162201ac36113aa1364224840f0a6e0e0c1b68387009a00d44f2832712b627ea026c379070614dc224840f13ce0c9c4ad89fc806b13644ea853707c61124048840f006a17fc30f83270099187e2078327198a10a4605895b13dd17fe1b189e101160d0a01ac537089200d44df45cf87122f4a01ac327081e00d4026c95b131d00d6207826d006a256c4d24035881e00d44ad8a01009a26cc102830b12a1) (ReplayFast.packedGroup 6 0xee01d8aaa83eb091c0e441cb856211546e141bd89f606f20becd270a1615040f98c12828f051c4938d4d11b5051e0a3803505a220520a3c253028e3534493414782fa0b240a388610f82008c40a863f040e13ec0fa82c30396246423d828d023a0b3449c82b1052209f4332417d804605f415882d282fb051c40a80a7126a21843e08939074e34220a3c8150312249c16880350f8201a400189390ae2008c05e8935078203ec16e80e712320a3c0a3817d04a50b761e08189124e1f0400189390ae2319448942d184de0b24168886105de0b942c585e51a110b463e0826f030e000c49c857105ba0b42177c7c1074624c2172c7c1124e24e446d8bfd12320a345ff82dd9262179c2c683a285a7056c13e8b22840f02c449841cb9a9a249c0e587c1030e008c10389390ae20b442f18599102a0c5414b893483971f0407b80af0592061c011817d10c2081c49c829317d218fc2ef84fb0586246428b811d0395081e103842e859b061c28b80210396177a152cce1003507d6011826f006a345c63d8d0f03ea199a0bec2ab124e008c0018939055e18fc40a826f006a05f427d891908060a3c0ae86b882fb0b240be863e82bb0cfc22c833d198a057200cc38b075a006213ec51d0a36199c2d441d583aa01b4035876c83ab1e2c03487d8838301d40ea84390e25063623e850e82a3054413e40ff85fe070201ac03504a5026e04f809b01fd00d616982cd10620a940c68075006a100452e418d85ba063445183e50b0622aa169c2dd05a622541478889059a1c2441842d3859a20c415282d2859b0b7416682931a9a2252166c2e5054a1f6c0c688a305ba22541778889004e047c45585e1059a2ca2177c2dd0fb6063445182df11290a9616e87db031a228c12982a5055e0a6c44a883111120b7e08e802685bb22bc16e88af0de221ca009c4070025063616f818c84430f2c524418d844222540c68ca084430bbc45782c907fa20c41f482210f22061c164889f01621f6c01a83c7046a0b32177c3fb05dd004e052801285df01d401a8a4a85cb353412942df87ee21ca16ec2b104a50a4621484310562184419b84aa83b3076464542678bde232a0ebc6a903ad006617c82fb08620062073c0e71a6d09661a580db06d1094e3f680a711be1e7c0cd88d2846b0f2c1094221844208d4129889311561e3c1498d871139094e06a88910f1a229c35e8d87113508d641680d5105d088645680d51151084e27d850a841f182c2694205887a09fc46e4193832609620f7c3cd090d078e45988bb051e22d20edc06905ba0d1a0cfc56d0331066e1e083a882c709bc0ed408d8716023201ec03d06a1053e03a861482830efc1f3412d87620e7a08dc11b02c60f2c07ac04101e9046e0a0814f025a046a0a7c0411916014c03a816104ca07640a0848d0046053c12182d50cce11ec26f823d09560f2c0cd827f04ce1ae20cdc6ab04fe0714350871907e214ec32f4141884a05020a9c1530d32134a0a0c2050282008c03a816108aa07bc2a64141991603ac0298075002e000c011818b089605041fc807b03c1053e1ca82ee825b2f446b985650ace008c020816108aa182c0cd8d310d89046e6458bd10b5a325a079cd7d00f614142a140998fba1e4c45083a91151011603486bf02ce04b201ac6830fb500a61248007144d009e5f4829318d6097a009c2af1aad003e2b78473006a13c4283400d830e060c40540078082001c0228099042a003c00684911ad625a2006c041000e02640f480130082011c007800d029e029c66680271659001e02280990432090407980450132011c0208007054207240068c7517aa333459682150442009e0068ccd0082011c10984110aa609fc1294007808a026410a81eb04320a2c02080470052004c007800d01b6053c01386b31ab60a6c1208007147a2cac5968b0116761a841878371199a2ccc1d68b30800f021c003819f02361e2c3ec80690815067e3ee879300d228a451d870514a1001e3e488270eee01a41358a17145228ec528800703c5046e1cb83eb0f0a220c3e9826b0ae201a416f8a291476294408d823481330e640208099038a035e1b58d7a81330034009800f073211540208047008a00a418d81df08ce129c00a84f7099e035c2b28d27041e084412084e1199e1a7438a83370656067c65b86f50d7616dc1c183eb0b0a026454c420f841e158417240d78732010422a801303be119c022800d001e0e4c00a8d4d004e053c02383b7041e090c26e823d09a6035c19b837705210ede00983990082077c233800d002a133c023802908d20edc34e8715066e09fc65b43b788ce115466685bd03ad0c6e1cc8d7d001a004c007814f0082011c014801108721c4c34e8337033e1aec53b87150b6e16d42f9864707920c6c1db854516990e660208047001a07543808cac872f0fac2ed43938562086419b83d4869f13ec23e83da806f158c1208262805700dc4ab8a2d00562a120f9c13b0789052650986dd03e60524173ccc305c7153c5e3414982920f2c17141498dba07cc509800902910b8e54080390b8906e65d981b9012d0b862b886570a7d09e60368774844f0e5c66241d987260e620cec3610b5e303413f414b983e050e21086f481c7050c0a5817a817b0f2409f4077807a1c0a01dc03b00723392021ccdd08ae0924122819d0086)) (q (ReplayFast.packedGroup 6 0x26403e881d101a1dd42b981870812204a03ec003031201d404c807d147a043c27d808d07fa09bc497892908f20f0c09483a514920a541e4841106ae056a04cc07507fa000c45287dd0f260f0c0348a4907920262046c18904120f241dd807507fa000c208809900fa292c15081c9008606a45288a410706051c4948163102d01f603582788067294450e8bcf1481003e4d8800f0bbd00b604983a1054d006617180330a1e00640468b8509320cd41988aa300962df40798abc80330ccc0dd8033088e0a84287833502ee1264025805b0b66190c03e833101922cd408380190059032629b86690842139a03ec03305420cd41988aa717020ccc193807d037500ce019850e811b0ccc0dd403395ee2bec222833506622a0c57a81a715e20e2c19981bb0a6e0c9c577808d155228d401983870192106457286551a9e17dc0f7408d811a0b746d141a795ee0cc457a833515062bec222836d034e0f5c1ca82dd03aa28a20d3cafb155213345698434805b2e045258abb005a2dba0a6ca510a6e292a0a5cb630a6e2d720a1c4d10906260420d407d80fa2daa09ec1990385012e02581bb154e04f42e58a510286074c59d4143827a0fc438a84a3082209fa09eccdd06ba0c9c1988b6b00fa2e02025c1bb089205dc0d385b30c8600bc66e80db064e0cc4025853702861282025c44902ee069c2d986430b6217dc525814d16fa2d9c55082a30356012c2418487063e2f040bf811f027a167c30486a2805f06ec0e38a41005e10445a88537029633c45a5414b8376071c2088b510a6e2904017832d02962a620e3c41119da0e0c13f870d09461aea0ddcb870062293c0d281bb00ea071457c81c7170600240ec8b55093e0e0c5bf41c78062293c0d281bb12762d842c9830316a906ee0188a4f16f203345aa81bb0a7a2d820ddc031149e2de40668b5500120c1c5c140cd970e2ce40668b1f06fa071c57c40cd8062293c186807503ba2e0a018c03116aa0cd455281a500622d545c3806315f206ec5bc8cdd170632a41858b6106620c9c0468b7f16d22dc40668b2704820f5c10c83b2819b0db44ec80cd04aa16c20ddc1a500622d54189830917062d84136838f011500c603182eb061e0c4464f8b791706128c5c38b7106e22be40188b87089e0bb42fa85b9097a2ce20d2c1bb157e06945278b3902162be40e9833506622a945bf8139170d06ee59c81a5149e2d543008af903a6127a0d2c1a5001206ea0d2c075038a2afc5c18af90072069417182ca83770b2c2fa85b9157e2be45c3869103750b2e5aa8abf179e2e1a15fcd4105960afc5d442d38f0e01b43b440ad815a0312166cced1451030e0c380c10186311403480b10fe90b2e189830714d50afe53a83091761093e1e48db4849b01d451e420f965607cc51e40f38a6e03ca0f9c00905c503ce1c3824c81b30f0c63e406780ce0ffc127406783e60f2c07480ef0562000c1ff82cb02a2324c03380f30649019e1ff81f3079214141dd80ef00ce11cc145827d01a60afc24c8489041e03642598d0f05a60b343fe88091a462012169c8190ffe348c40842cb83e60f2c077806701d20a2c2df829d828e140c6c3880e849f0b2c091406780ce07ce1ff817c80cf000c69683c903e6019c42d819b10ad019e1dd83c9000603bc14580670b16179460b88650336217a033c06901de0a2c21d8003068e2e842f5816710be214c425806707be20a41278d0f054907ce1e583bb00d2000c69680ef051607cc158829d01be0b4c1a3816704a635942cd8c1885a7162c2f28c1704a50a760a38d8711a107ce0f980b101de0ac446441f387960f241dd80ef056207cc06f839283e70d3c07d88cc833b0ac4077415b833a0f4420f40ef81de056c13e8b2281df03bc2d48cb303e61762077c0ef07fe1542077cd6701de14141e2851f0a420a5416a800300ea135c1e580e9033a075451f8029118903be2a5842709d2115414c401f8922007a03bc29b00ed027e04f80ee81170a74045418f8ace0b4a09dc13b031d0d3e0c18508857f150c1b7429f8a0a0a7a127c47b069d09362268bd306c6307a103c2bf049a093c103439982da0f721c9c2c111950b261ad86e0833f067c64541f583ea0a820d1ca7707e232dc275894915d504961eb824880ef2c540d1831a807b090c1648248807701dc01e803a8047008c092417d804605f213ec02304f9039e01180e6841f008c10741538046054a0f9c02303e50d3e011834e8533008c14c436f80460dba1c0c02308050de601183788597008c16540d38046034a1bfc0230a3104ee011813a836f008c0db436b8046155a1b4c0230ae90056011801486b3008c33343518046148a19fc02309ed0cf601186168637008c220431596562bac0e98a4085771f24384867a82d70aec0b541bd87822cca081c1bd020504a60c5812907ea0bfe1578dc885f309bc5cd42ef877e2f5a172c6cb0b210b360c382cc85bb0fb403a42cf8b5e0d6433c418183020a34167413982720e1c1e781ba81cb1ed43df826b0ee902ee22b83b909a502e662680e5017202ec1648c8682d704740b542d3875e1512168c2d114d2287c1c08a6285a30dfc3524289851232b206cc45508f6141406c42cd9ac2131a144c4d30e2505ee23d850e824b0a24092817a8593001c22f42918d8e1e1a10fc35b0485081e0b585cd043d) (ReplayFast.packedGroup 6 0x15c03a809f0156004419a832708260d841cd8149046a07ec205401180ae01d404f80d101560c9c209818b02da00dc05a80eb08c23354008854514920f745258a1d06f60f4a075c05700ea027c06880ab016a13941938413031600dc2838bfb09ea04ac34485c107a60afa05ac0d1015605bc2368625052d027e03a8057013e02d403a841301a20cd4136832706660d841c781bb1496285c5288a45029a291c224814281a301d452040b580ae143a055c07500ae027e20b83311481015e03a800d00ce11e402b841114ca29d427781cd1479015e00683bb013e019c23c83170bf6192c02b87b7015312dc3024057801a019c23c83bb013e0c5c2fd864b0bfa16742c783e30c0a030425b87270e5620140c181db015a059c05583cb022a247405480e100ad027e033800d08f200dc3df880d03b602c4490400d801a24b43de891f1016027c0a380d5033624aa054c3eb01be29d4512829504da0f241c684fc801b027c0a387bd00ce01ac01b892f00ea003440583fd079621741f4811f04420f0449583fb082e247c0b780b117420d9432e858705e20d2c1a4409f90161ef404f892b0336247a04fc80b078601d43de806700d602a2033c7870faa060c01a8067017a0a4444686c917c5002e055800a80cf1e1c3ea809f1106019c44b88270d86047405a888f01be097c2d085a30b32162c05bc1830226036205ac7870faa060c01a8291194222345f1816f05e211b4364406780ce1e1a04fc09f0faa02d41e083c31122035444740b580ea0a4404f852b025e02d452483c908221054681813707c20a7c65640b590da031c04fc09f104e1c24436409f9126027c44787d5006e225c28a829100ea0f0c0a0889101530f24524409f8faa1e1c01a888d016200dc1fe83cb112e209c2b783e907f60a4403a834718c629c2040c55d096a064a007c27d092a0d4431b400381021dc4007876d00060d2c1a6876f09f20f240828296800700dc3ba80b50ed2000c05480810ee21d7408f82d70c4e17a45f4400f813e1dd405a87690ee6000c04380a901021dc43ae83cb0ed612dc14982b9131a0b840078be8816b35343b040a981021dc4001875d07d202a204fc3f70ec102063b08773006e1dd42b7809f0ec612e41e680030eba19fc34082c10ed2021c1498be9185e10b42f385df093a126c3078be70baa1dac05b821d18b607ac040828718b21d9c28982b509aa09ca04fc09f015300dc3ba409f8ee61dac25b80030eba0b043b48293136211cc23c875f052e0b043b482b90ee61dac25b83f30ade086c3b7870f05e602a404f84731a2e1d9427980b50322145c0638766816b03f427982f30c3a183c61b83ab068a0eec1a583190732105a04fc7730ed612dc2b7809f098902a63b984b7079a000c3ae86510c92183c2ea8345063212ec60d8c490ecd027e3b582f307e6000c3ae809f07d614dc3b686ef02da05c40af857908fa2eb204fc76b05e60b043b482b907e62ea423d847d06a2027c3b686ef02da05c40af8578813f0bcc3b984b70ade0ef45d384d31756006c2988d0f0eca30dc27983b4800702a400187610eea0abc0528d330eda02f404f40a985561d8204fc52f0ec2027c3b7876b05e60294200818b06c20abc16c8633134e1dc4159834d172d027e3b4828f0ece1c243b0409989aa19d203ec4b90b9a1944330807d0995015e06e800a806f0ffc0778037095e02a40bc8175051600dc1608099013e015c1998415000609fc2df852701a209040a2818f0992150c13181e903be088c23840a984a600dc16080030b4e027c02b8333082a1264145809904fe04b42598a5900ce1e6204cc09f0b01015e145809f13e60ac407483770b0100de04f800301d2015c01b80e9013e05f41e48098806f0aa401b809f0516034c03a81c90b21015e158853919260c9201bc0d3006e152429080a9000605f4237841500ad00de01b816f02f2096c20b85490246034c2378103016a147429080e906fe072c1aa8228806f13ec1318549006e027c0548d4f01a601d4074838503aa0b3452040e5857a0e6a04fc13b1a6102662a484db070900e629b8039080a1084292408d80961a7203ec4731a41008e1fe8003011a008c40b80690f85008e046806300fa000c04c81bb1a2a008c69c84b11b2213e419984630511008e0018189011a0ff403e8099020e062c03181bb1a2a05640728069101a20742b982af03be05740d4809f0b92029c2df87fb01d606c4084802282b313ec162815a820f06ec031810700d21efc3e3818506662b8c3294099811a06240018099020e01a41e187bf0f8e2ccc0c286e7079210442f187c5166a166417783871675041e40e880d0eea00944094099811a01f404c8499011a01f40c4800319b61dd4406881d027e02f41dd8813103612dc6c38d230cd6039c400409989320624001806901ca13ec1c087a0811b01f40e2808d013228f40ac81630376041c0a24163866605120acc3fd0312062c001892904d6245427d815903760b1468a815b866e06dc258817305fd056600183fd09f612641c088dc828b29445208bdd0706319a083c133066a28a450b82a303a102661fe800303e6026405387c3126e066c499408d87fa000c40b808d05ce026605383fd0b7e067c6458159009e051410f827e811b01f43678003103a1dd40c4880d0b8e204a03ec1890006))) (q (q (ReplayFast.packedGroup 6 0x22d400b88fd006e23fc2b786f3027e0164557884900860a0c1cb88f717da098200bc0130fe6005c07b80db002622d406f87071091005e06d8013116a0f2c11a850f04a2091400080cf1a35004e0268017004a004c01087df0e121fd40178042804301341fe80f70026005c0128573008e017402180210bce1634025405d805a003c07387091161012e009801700d215cc02683fd01ee009401b80c10122012c05b85990bc600846cc8043051631a2025c0910316004c06d81570095013600b8013004a0184149805d005a003c6c3804d00b222da030c05d0026009401b802d001e079402c804a80bb01740098017004a00dc2b9802d001e0eec1e580f700c2079463288450586012a030c017030e00945f480df004e178c0b2859901b101760098017004a1f341498d870fe901660bd8251031a0c6c00a829b00ee07dc10b816d0672105a00bc025002e000c02c83cb046a029c3d187ad04d606f202cc77b005a003c3ca80f7022e09ac3d182c305be010a00bc79507fa04fc38480bd0802029415780f700861eb416c87a90c660a3c17980170f5e0f945cc404787863192012c037004a004c3d98d8712090096009802d001e0a2c07787b311761fec0238851051a010c16188e904d6009448240478f6602f4486819b1209004e1298013033a243a009c25300b2213c1578059109e004c07b8059109e094c016800f00ba239c27d81b50136011a02ec7f90f6209ac03483c3041e2ccc17580190822140202ccbe90bce16343fc87b1030e01a43d88ba11205013602185710302179432685e70c1e18340cb85df0a2e326c147804d0d161ea425b80a90cde0ad423a84770936135431c81950b86308c05981ec809b010c1478d8700b1012e021828f0ae20134025868b0f5212dc030877b030219bc1c885df08ea0ad4278805d1ada34c41f580f680c312dc00181850d6a2962025c043051e361c025405d893a145c30680991935012e02180210bce16342f185990096212c02cc0430c1a00842f3858d0bc616643fa822f008600b400880c301ee02541e58ca102de36e428788e3000208cc0d1404b8dee1bec0c3813303161fd40618347027e32841dd80f7008a002c025404d8582094c0f18795116a361c45b404b82ce02fc08a400b8216037407080c5018202b400540438f4a00dc16088f50086211c3f880bd11e2066c4764047831610040508622808723ac47987a50526361c476402d838a0b04007802d008611e40068003030a09bc0f387a8808700b4007800d0ae6061c20487f500ea0be2016c00d006e243c2b8800f0f6201ac3fc826f00f2240a007c02d001a003c410803710f6219c3c080350e1221dc43c802f851e361a007c00f001a00b66a68866801f1e040bf8035006e21ec2b78be9140621e2004cbe90bce17742d2829307d61454170862106ea1552000c001001e115c004829903be109a000c02d0012000400781df1a9a091412480bb04f60a2c0e4833107961644026841e805b03a4021400f85fa115c12381c5000200241938331066a0ccc069800f005a069408684a90fde012c0a6402d80020024007833306620cd410c828b048a09dc08683410006142c27d80e50539003e1998457048e0cc4069833508ce00040218245042a09dc007846b09a5000622b8db104da337404582270dde05bc32e8047064e0ccc19a817107fa0d844f98037001211cc0768235005e018423f81c51a4e0a6424080010652090412981e5087a12a437687a111c2233c01688d4800306ec25481550002016457a8afb035a2bba02cc1bb0a4a012e184814a805f09b422b82270dde05c40b68327066a023c11a8db119ba022c19983fd06c227cc01b8009053208040ff81f904060b6c15b871d0845007e62a8d4309a5006600f82dd003e006465680178792005a00fc411005e337408d83c9003e005c596402f8096093c66e802e8097337403a81c50cda0f2c13683c9006e007c0cf80f50236076466d805c803f0f241e5841100b211f420a8505006e007c0258007067a324c0ac8cda809709b403d81bb00ba05440258af514522bec29b80ca80bb087c102401f88220f241e5805904da017410f815304fe007c014c5ef0725007e1e48243082210541e5831d005200ac1088c03003d01761e483cb082201640ef847b04da0174157802b027901761e5826d0792005c01b807b02a2023202cc26d052a302413f81d514a229045238dc51451005e1e5803700b21c0400b8199031601c431982b280b30bec0cc805d00b2038a02bc06b00da000a015c3c9079610440f4802b0e1e00be38a802f0d3900ae23d81c506760cac00a84cf0056068c13f85af000e0dac6c640138026094a008c0df016d0036006806700d60b4a006c09f00ea0ff404383cb07f6019c006847900220bac01b8a4b074a292438981c1060203346da80d500ae05345f18920813f027c06880b4813f02ac03a809f00ce003423c801105d604fc05e80fd070629e4127871481a3034407540fd8f72140c491819b123903ae055807500220bac01b81bb029a051449440d180ea019c25681f4816b003401b8067119e1e642d3856f08122322055c3f300ce003423c801105d601d41d284110e2636d423284f9020211fa04fc0751495015e3df87bb07d21df2008c0ab02de0344008805716ee1894236405781a2) (ReplayFast.packedGroup 6 0x32009c0090026000405380ff0069004e14d847d08f607142498bd103ba004c00b8c8b065e008c00a80a7003e0942011c2150046091200bc49300020714028805508da007c128823f002e091200fc00100320f2c68d800f099e05a40d14013853611ec27d85ab002608ec2858015003e0852009c09d014606fa004c125053607a400480531916124c009400983c20022003c02d000d008e10d80228017002c003401f8436007a015c02b000d000e001869a807301bc003403580061a72002c005000d00ce38780068063086c679402f9a1e001a012c00315e500760018aa88037000c514401180062b9a007c00305920912001c00f0022006400182a10dca000400e800f19da0c3c5ee40038036000a010c0570005006e010801b001e077c17e871280430064008c24500420044000800f0542000a010c0110037000401740118022006c0e2800f0542009c0e4826908ce35ec042800f007a017c389401b800600940088021001e077c0d9803108fa006a018c021001e077c0d780110a1a009c128402f801e07a200dc23d0636006c0fe86d718a500b615284fb06f208b2013c01904910086008800f0042000c12481c90032025c38940218042003c0ef8cf50022092400c87128047022403b86a680430044124800f04ba006428540118482004419d8011001e00ec010801d0376253c19c85b70b5e35d2010c01100420ce4007803b0886016c2db85f3037616bc31a402180220ce40dd8ab516ae00e45a8401d801e0c52008c0210022003c00e401180220084007800303d2077c23385411a4e09440538c8f05d203fc13a82c1002a1b6413340218022003c0248023004207140e482690a82349c14481b904722eca010c38900420c3c35b4023801e0c54221800f002200ec02d85b50ba6003c00181df021a2cac55a8b57169e193c1388711169a092c0eb401d838a035c1504011802233b41b08d790cf100460078315003a008c0084025801e07a4001402396562ad454c8b57021604e419b8b508023003c534845106560cdc008401d8886003c36d85b70be6007418a8ced0066074c366401d803a16fc676401d803a00c45ab8ab5007210445a8401d88220072010c00f05a2127a00ec00f1432299c50f8a6901e62992008c00f1432287c52f832114c9003e0f9801d001e322c029869100aa0d4c00c8011027e03d2008ca77034216cc32185b50c8e16c42dd82c104a60d841fd80f1093e0fc43508719010e079454c89bb00220dcc20c8533019214d409a84b90416081c182401d801e322c02981610d22000c00c81f3002f322c0278bd10926010423e80a700b204fc0df8d270a820a6400b819906be0444349841680232d244c48b16801f004400782e28023004400782971726130c160867907be1a44031849f0fce232c45f826b041d004600784930492091414d8010802f0fcc20981310a51004e122801199660f7c24b400f8002003c1638ca0801f1a4400180a7048a124c000835b0cf233b4595800f0822004411d80290d22000c23d849300020914053835b0cf233b4595800f0822004421b84530982133c0ee800b001b1b7c00640118a0a092424981dd00020d64244848f068600fc04182651a35003e693854104a2323c68d8028801b0b3c0d1400b807e08341124009839e000e1608003001a0024007813307fa0044009813f0776164401a8185182e179c2c685e30b32361c05b80450daa1b4c0054013801a0044147800f03160024001813f017a004c38481270ad2053a009c88703362212008c023001f00240068037000600d4009801105161b0c65181f1001e005c4198881021e03e404988a0802f00340018011051600dc3618ca3002607c40078293104609ac115824c8023002400680350022361c4144011800600dc0068009006a061460b80170bce16342f1859900220b9200bc035001a000c00480691b0e08d4368824c802700dc00986c30516001c0048003002e003414986c3051602bc01a84b90ae608ac00e865b050a208a00bc009015e00d425c800d0ae600dc0018069003a196c14288808027002400380af000600340c2803507de305a004c77f006e1e4c001800d030a00d400483fd0f16004c60b85e70bba1c243c280bd0f1a0484094878e802700dc001800d030a0024009877f051602e437440138efe003400380130e121ba2009c035182e179c30780bd0f121ab43c6400980ea000c0068185006e00d431d8c170bce183c0048007085a11cc3c486ad18721e3417883c907b10026001800d006e1e4c3bb81850efe005c3c580270012047400940178006003401b87930c761ddc01a8185182e179c2d2877f046a1e0c33e80170f1e0fa403982590c41005e07c821b006a061460b85e70bc6174430d85990d0a0354063878d0f0a0f0412b8119186a145c64d816b00ca08c44d882f500fe0202009c78f018e1e12007c23719de05cc1404003858200d4001800d001e361c3eb400f801a1f4401b87dd05260aea003c2c10026001c07b800f055a23ea007c0130f4e005c3f983c101f600840c180691a3d001e0078361002622d401288fb09f20f2405e800709c5009600987a7005a1fcc0c18017004900b600983c30fe5003e00987a7002e1fcc0c183c3001e0f2447d802581f60364010c59711ee02c41b3400f80261e9c0c1802d001e)) (q (ReplayFast.packedGroup 3 0x1bb400480330e2600e4249802500820e743f44009800a094c2b782f7015e01f428a85170b1a0d1c3f587e307e60c8c0978368800f0044001801900020f2c00580070011002e1e58003014e00640008473001500262df800880170014129800f003a232c3ce87e702162ed2001c1e1052e31e40f481f30005001e0178006801300a4002c005004201d400d4005801a002400080270026001400587128027002400680270002084c009802704262f4402c8017065e00c2009c1df1b5e1c4a006c0090002004c002800b00561c4a005c0a701fd0016004847d0002071424981dd000a0d6419f8299099e34c405380190016) (ReplayFast.packedGroup 1 0x2c10006006c0008020800701d4000c011000e06340018251000a0d6401b847b000211cc6938541014e142c64784f10dc6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17245 : (runProg 6 (evenMask 217) (s17245,get4 s17245 0) p17245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h88 h90 h92 h100 h102 h104 h112 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s17245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4990 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1069,Z6619,Z1069,Z1069⟩,(R u112 (R u102 Z2389 102) 112),Z3665⟩,⟨⟨(R u1 Z213 1),Z5246,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1494,Z6896,Z1494,Z1494⟩,Z2700,(R (R Z3975 u72 72) u76 76)⟩,⟨⟨(R u79 Z551 79),(R Z5481 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u36 Z1820 36),(R (R Z7235 u82 82) u92 92),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u127 Z3062 127),Z4366⟩,⟨⟨(R u15 Z761 15),(R Z6102 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2152,(R (R (R Z7563 u24 24) u88 88) u122 122),Z2152,Z2152⟩,Z3372,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5058,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,Z6742,Z1168,Z1168⟩,(R u49 Z2518 49),Z3735⟩,⟨⟨(R u102 Z291 102),(R Z5291 u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1535,(R (R Z6955 u24 24) u88 88),Z1535,Z1535⟩,(R (R Z2778 u22 22) u38 38),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u15 Z634 15),(R Z5731 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z7319 u24 24) u88 88) u122 122),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3154 127),Z4494⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z6198 u82 82),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2198,(R Z7768 u122 122),Z2198,Z2198⟩,Z3454,(R (R Z4798 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5085 u22 22) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1320 90),(R (R Z6796 u24 24) u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2540 113),Z3810⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5351 u22 22),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z2855 u103 103) u120 120),(R Z4158 u103 103)⟩,⟨⟨Z702,(R Z5962 u82 82),Z702,Z702⟩,⟨(R u102 Z1970 102),(R (R Z7517 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3201,(R Z4626 u103 103)⟩,⟨⟨Z967,(R (R Z6366 u24 24) u88 88),Z967,Z967⟩,(R u36 Z2251 36),Z3517,(R (R Z4886 u72 72) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z5175 u120 120),Z139,Z139⟩,⟨(R Z1389 u92 92),Z6842,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2621 113),Z3866⟩,⟨⟨Z474,(R Z5407 u22 22),Z474,Z474⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7184 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2961 u122 122),(R (R Z4282 u22 22) u103 103)⟩,⟨⟨(R u15 Z728 15),Z6031,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2136,(R (R Z7537 u24 24) u88 88),Z2136,Z2136⟩,(R u63 Z3247 63),(R (R (R Z4735 u22 22) u72 72) u76 76)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z6535,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,(R Z2345 u111 111),Z3615,(R (R Z4939 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5006 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1074,Z6675,Z1074,Z1074⟩,(R u102 Z2394 102),Z3680⟩,⟨⟨(R u65 Z237 65),(R Z5255 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1499,(R Z6911 u82 82),Z1499,Z1499⟩,(R u113 Z2727 113),(R (R Z3988 u22 22) u72 72)⟩,⟨⟨(R Z562 u76 76),(R Z5491 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u36 Z1827 36),(R Z7255 u82 82),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R Z4438 u103 103)⟩,⟨⟨(R u79 Z787 79),Z6130,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2156,(R Z7643 u92 92),Z2156,Z2156⟩,Z3394,(R (R Z4776 u72 72) u103 103)⟩⟩,⟨⟨⟨Z35,(R Z5065 u103 103),Z35,Z35⟩,⟨(R Z1179 u88 88),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2527 113),Z3742⟩,⟨⟨Z300,Z5302,Z300,Z300⟩,⟨(R u90 Z1539 90),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u102 Z2796 102),(R Z4062 u76 76)⟩,⟨⟨(R u79 Z648 79),Z5737,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u127 Z3165 127),(R Z4522 u103 103)⟩,⟨⟨Z917,(R Z6215 u82 82),Z917,Z917⟩,⟨Z2214,Z7791,Z2214,Z2214⟩,Z3460,(R (R Z4805 u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5091,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R Z6801 u24 24) u88 88),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩,(R u49 Z2546 49),Z3826⟩,⟨⟨(R u1 Z414 1),(R (R Z5365 u22 22) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1606,Z7131,Z1606,Z1606⟩,(R (R Z2883 u24 24) u40 40),Z4170⟩,⟨⟨Z708,Z5990,Z708,Z708⟩,⟨(R Z2002 u40 40),(R (R Z7522 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z3224 u122 122) u128 128),(R Z4646 u103 103)⟩,⟨⟨Z973,(R (R Z6386 u24 24) u88 88),Z973,Z973⟩,(R u124 (R u112 Z2274 112) 124),Z3536,(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5195 u22 22),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1399,(R Z6847 u122 122),Z1399,Z1399⟩,(R u113 Z2632 113),Z3875⟩,⟨⟨(R Z485 u26 26),Z5442,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2988 u26 26) u60 60),(R (R Z4302 u22 22) u120 120)⟩,⟨⟨(R u15 Z739 15),(R Z6054 u92 92),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2140,(R (R Z7544 u24 24) u88 88),Z2140,Z2140⟩,(R u127 Z3259 127),(R (R Z4740 u72 72) u76 76)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z6555,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,Z2358,Z3619,(R (R Z4946 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z6703,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R u112 (R u104 Z2491 104) 112),Z3697⟩,⟨⟨Z247,Z5262,Z247,Z247⟩,⟨Z1510,(R Z6915 u82 82),Z1510,Z1510⟩,(R u113 Z2739 113),(R Z4000 u72 72)⟩,⟨⟨Z585,Z5607,Z585,Z585⟩,⟨(R u36 Z1834 36),(R (R Z7289 u82 82) u122 122),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3124,Z4450⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6155,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2173,(R Z7655 u92 92),Z2173,Z2173⟩,Z3412,(R (R Z4781 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5070 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1247,(R Z6761 u82 82),Z1247,Z1247⟩,(R u113 Z2531 113),Z3749⟩,⟨⟨(R u15 Z309 15),(R Z5314 u22 22),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1544 90),(R (R Z7052 u82 82) u122 122),(R u90 Z1544 90),(R u90 Z1544 90)⟩,(R Z2801 u120 120),(R Z4098 u76 76)⟩,⟨⟨Z669,(R (R Z5820 u103 103) u120 120),Z669,Z669⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3182,Z4530⟩,⟨⟨Z949,(R (R Z6238 u24 24) u88 88),Z949,Z949⟩,⟨Z2219,Z7843,Z2219,Z2219⟩,Z3488,(R (R Z4810 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5101,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,(R (R (R Z6805 u24 24) u88 88) u122 122),Z1356,Z1356⟩,(R u49 Z2550 49),Z3831⟩,⟨⟨(R u65 Z441 65),(R (R Z5390 u22 22) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1631 u24 24),Z7141,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u49 Z2920 49),Z4210⟩,⟨⟨Z714,Z5999,Z714,Z714⟩,⟨Z2108,(R (R Z7527 u24 24) u88 88),Z2108,Z2108⟩,(R (R Z3229 u122 122) u128 128),Z4674⟩,⟨⟨Z980,(R (R Z6395 u24 24) u88 88),Z980,Z980⟩,Z2318,Z3575,(R (R Z4921 u22 22) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z5202 u22 22),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R Z1418 u26 26) u60 60),Z6874,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,(R u113 Z2636 113),Z3880⟩,⟨⟨(R u90 Z504 90),Z5448,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1765,(R (R (R Z7209 u24 24) u82 82) u88 88),Z1765,Z1765⟩,Z3018,Z4326⟩,⟨⟨(R u79 Z744 79),Z6071,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2144,(R (R Z7555 u24 24) u88 88),Z2144,Z2144⟩,(R u63 Z3268 63),(R (R Z4746 u72 72) u76 76)⟩,⟨⟨Z1051,Z6578,Z1051,Z1051⟩,(R u112 Z2375 112),Z3637,(R Z4954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5044 u76 76) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z6721,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R u49 Z2511 49),Z3718⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5285 u103 103),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1530,(R (R Z6949 u24 24) u88 88),Z1530,Z1530⟩,Z2753,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨Z590,(R Z5690 u120 120),Z590,Z590⟩,⟨Z1871,(R (R Z7314 u24 24) u88 88),Z1871,Z1871⟩,(R u63 Z3140 63),Z4472⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2183 u122 122),Z7701,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3434,(R (R Z4788 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5077 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1264 90),Z6776,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2535 113),Z3769⟩,⟨⟨(R u79 Z340 79),(R Z5320 u22 22),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7090 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2815 63),Z4138⟩,⟨⟨Z689,(R Z5851 u120 120),Z689,Z689⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3195,(R Z4544 u120 120)⟩,⟨⟨Z960,(R (R (R Z6354 u24 24) u88 88) u92 92),Z960,Z960⟩,(R Z2241 u111 111),Z3496,(R Z4852 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5141,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1366,(R Z6826 u92 92),Z1366,Z1366⟩,(R u113 Z2573 113),Z3848⟩,⟨⟨(R u65 Z452 65),(R Z5398 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1659,(R Z7166 u122 122),Z1659,Z1659⟩,(R u113 Z2953 113),(R Z4262 u22 22)⟩,⟨⟨Z719,Z6015,Z719,Z719⟩,⟨Z2131,(R (R Z7533 u24 24) u88 88),Z2131,Z2131⟩,(R u63 Z3235 63),(R Z4698 u120 120)⟩,⟨⟨Z990,Z6430,Z990,Z990⟩,Z2341,Z3594,(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5214 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1479,(R Z6882 u122 122),Z1479,Z1479⟩,(R u36 Z2666 36),Z3885⟩,⟨⟨(R u15 Z518 15),Z5457,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z7213 u24 24) u82 82) u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u127 (R u124 Z3050 124) 127),(R Z4338 u103 103)⟩,⟨⟨(R u79 Z751 79),Z6087,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2148,(R (R Z7559 u24 24) u88 88),Z2148,Z2148⟩,Z3319,(R (R Z4752 u22 22) u72 72)⟩,⟨⟨Z1059,(R Z6598 u122 122),Z1059,Z1059⟩,Z2384,Z3649,(R (R Z4963 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4995 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,Z6658,Z1070,Z1070⟩,(R u112 Z2390 112),Z3666⟩,⟨⟨(R u65 Z225 65),Z5247,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1495,(R (R (R Z6903 u24 24) u82 82) u88 88),Z1495,Z1495⟩,(R u49 Z2706 49),(R Z3978 u72 72)⟩,⟨⟨(R u79 Z555 79),(R (R Z5485 u103 103) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u36 Z1821 36),(R Z7249 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z3063 127),Z4422⟩,⟨⟨(R u15 Z763 15),(R Z6103 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2153,(R (R Z7564 u24 24) u88 88),Z2153,Z2153⟩,Z3375,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5060,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1174,Z6743,Z1174,Z1174⟩,(R u49 Z2524 49),Z3738⟩,⟨⟨(R u102 Z292 102),(R Z5295 u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1536,(R (R Z6956 u24 24) u88 88),Z1536,Z1536⟩,(R u102 Z2787 102),(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u79 Z645 79),Z5732,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1905 102),(R Z7340 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z3162 127),(R Z4502 u120 120)⟩,⟨⟨(R Z887 u22 22),(R Z6199 u82 82),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2209,Z7770,Z2209,Z2209⟩,Z3455,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5087 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R Z6797 u24 24) u88 88),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩,(R u49 Z2542 49),Z3813⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5352 u22 22),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7108 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2860,Z4162⟩,⟨⟨Z703,(R Z5963 u82 82),Z703,Z703⟩,⟨(R u102 Z1975 102),(R (R Z7518 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3211,(R Z4628 u103 103)⟩,⟨⟨Z969,(R (R Z6370 u24 24) u88 88),Z969,Z969⟩,(R u36 Z2257 36),Z3521,(R Z4888 u72 72)⟩⟩,⟨⟨⟨Z141,Z5177,Z141,Z141⟩,⟨(R Z1390 u92 92),Z6843,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2622 113),Z3868⟩,⟨⟨(R Z482 u26 26),(R Z5435 u103 103),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7185 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2971,(R Z4286 u22 22)⟩,⟨⟨(R u15 Z730 15),(R Z6035 u82 82),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2137,(R (R (R Z7538 u24 24) u88 88) u122 122),Z2137,Z2137⟩,(R u127 Z3253 127),(R (R Z4736 u72 72) u76 76)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z6539,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2348,Z3616,(R (R Z4940 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5009 u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,(R Z6686 u122 122),Z1075,Z1075⟩,(R u63 (R u15 Z2417 15) 63),Z3683⟩,⟨⟨(R u65 Z238 65),Z5257,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1500,(R Z6912 u82 82),Z1500,Z1500⟩,(R u113 Z2731 113),(R Z3991 u72 72)⟩,⟨⟨Z579,Z5493,Z579,Z579⟩,⟨(R u36 Z1828 36),(R (R Z7256 u82 82) u122 122),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z4440 u103 103)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z6131,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2164,(R Z7647 u92 92),Z2164,Z2164⟩,Z3395,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5066,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1180 u88 88),(R (R Z6752 u82 82) u92 92),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2528 113),Z3745⟩,⟨⟨(R u15 Z302 15),(R Z5304 u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1540,(R Z7043 u82 82),Z1540,Z1540⟩,Z2797,(R Z4078 u76 76)⟩,⟨⟨(R u79 Z657 79),(R Z5740 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z3166 127),(R Z4523 u103 103)⟩,⟨⟨Z940,(R Z6219 u82 82),Z940,Z940⟩,⟨Z2215,(R Z7793 u122 122),Z2215,Z2215⟩,Z3462,(R Z4806 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5094 u103 103),Z88,Z88⟩,⟨Z1341,(R (R Z6802 u24 24) u88 88),Z1341,Z1341⟩,(R u49 Z2547 49),Z3828⟩,⟨⟨(R u1 Z415 1),(R Z5366 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1627 u24 24),Z7132,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R Z2884 u24 24) u40 40),(R Z4178 u120 120)⟩,⟨⟨Z709,Z5991,Z709,Z709⟩,⟨Z2083,(R (R Z7523 u24 24) u88 88),Z2083,Z2083⟩,(R (R Z3225 u122 122) u128 128),Z4650⟩,⟨⟨Z974,(R (R Z6387 u24 24) u88 88),Z974,Z974⟩,(R u124 (R u112 Z2280 112) 124),Z3540,(R (R Z4905 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5196 u22 22),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1400,Z6852,Z1400,Z1400⟩,(R u113 Z2633 113),Z3877⟩,⟨⟨(R u90 Z491 90),Z5443,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1712,(R (R (R Z7205 u24 24) u82 82) u88 88),Z1712,Z1712⟩,(R (R Z2989 u26 26) u60 60),(R Z4310 u22 22)⟩,⟨⟨(R u15 Z741 15),(R Z6055 u92 92),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2141,(R (R (R Z7545 u24 24) u88 88) u122 122),Z2141,Z2141⟩,(R u127 Z3261 127),(R (R (R Z4743 u72 72) u76 76) u103 103)⟩,⟨⟨Z1023,Z6563,Z1023,Z1023⟩,Z2367,Z3620,(R (R Z4947 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5035 u76 76) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z6713,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u112 (R u104 Z2495 104) 112),Z3701⟩,⟨⟨Z249,Z5263,Z249,Z249⟩,⟨Z1516,(R (R Z6916 u82 82) u122 122),Z1516,Z1516⟩,(R u113 Z2743 113),(R Z4002 u72 72)⟩,⟨⟨Z586,(R Z5635 u120 120),Z586,Z586⟩,⟨(R u36 Z1838 36),(R (R Z7292 u82 82) u122 122),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u63 Z3125 63),(R Z4458 u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6163,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2175,(R (R Z7659 u92 92) u122 122),Z2175,Z2175⟩,Z3417,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5072,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1248,(R (R Z6765 u24 24) u88 88),Z1248,Z1248⟩,(R u113 Z2532 113),Z3756⟩,⟨⟨(R u15 Z315 15),(R Z5315 u22 22),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1545 90),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u90 Z1545 90),(R u90 Z1545 90)⟩,Z2806,(R Z4100 u76 76)⟩,⟨⟨Z671,(R Z5822 u103 103),Z671,Z671⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3183,Z4532⟩,⟨⟨Z950,Z6263,Z950,Z950⟩,(R Z2236 u111 111),Z3491,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5119 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1357,(R Z6819 u92 92),Z1357,Z1357⟩,(R u49 Z2551 49),Z3832⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5394 u22 22) u103 103) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1653 u88 88) u92 92),Z7158,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R u49 Z2921 49),(R Z4221 u103 103)⟩,⟨⟨Z715,Z6006,Z715,Z715⟩,⟨Z2110,(R (R Z7528 u24 24) u88 88),Z2110,Z2110⟩,(R u63 Z3232 63),(R Z4682 u120 120)⟩,⟨⟨Z984,(R (R (R Z6398 u24 24) u88 88) u122 122),Z984,Z984⟩,Z2338,Z3585,(R Z4925 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5205 u22 22) u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1470,(R Z6877 u122 122),Z1470,Z1470⟩,Z2647,Z3881⟩,⟨⟨(R u90 Z505 90),(R Z5451 u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u36 Z1770 36),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u63 Z3037 63),Z4327⟩,⟨⟨(R u79 Z747 79),Z6078,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2145,(R (R (R Z7556 u24 24) u88 88) u122 122),Z2145,Z2145⟩,(R u63 Z3273 63),(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨Z1052,Z6586,Z1052,Z1052⟩,(R u112 (R u102 Z2376 102) 112),Z3639,(R Z4955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5046 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z6731 u82 82),Z1129,Z1129⟩,(R u49 Z2512 49),Z3719⟩,⟨⟨Z281,(R Z5286 u103 103),Z281,Z281⟩,⟨(R u90 Z1531 90),(R (R Z6950 u24 24) u88 88),(R u90 Z1531 90),(R u90 Z1531 90)⟩,Z2755,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u15 Z619 15),Z5692,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1892 u38 38),(R (R Z7315 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3151 127),(R Z4482 u103 103)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2185 u122 122),Z7754,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3437,(R (R (R Z4791 u22 22) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5080 u22 22) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1265 90),(R (R Z6793 u24 24) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2536 113),Z3771⟩,⟨⟨(R u79 Z343 79),(R Z5326 u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7091 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2826 63),Z4142⟩,⟨⟨Z692,Z5954,Z692,Z692⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3196,Z4550⟩,⟨⟨Z964,(R (R Z6361 u24 24) u88 88),Z964,Z964⟩,Z2242,Z3498,(R Z4854 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5142,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1381,(R (R Z6828 u92 92) u122 122),Z1381,Z1381⟩,(R u49 Z2597 49),Z3849⟩,⟨⟨Z459,(R (R Z5400 u22 22) u120 120),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7169 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2955 113),(R Z4266 u22 22)⟩,⟨⟨Z721,Z6022,Z721,Z721⟩,⟨Z2133,(R (R Z7534 u24 24) u88 88),Z2133,Z2133⟩,(R u63 Z3238 63),(R Z4726 u120 120)⟩,⟨⟨(R Z995 u24 24),(R Z6470 u92 92),(R Z995 u24 24),(R Z995 u24 24)⟩,(R Z2342 u111 111),Z3595,(R (R Z4934 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5221,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1480,(R Z6884 u82 82),Z1480,Z1480⟩,(R u124 Z2682 124),Z3915⟩,⟨⟨(R u15 Z519 15),Z5458,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u127 (R u124 Z3051 124) 127),(R Z4339 u103 103)⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6091,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2149,(R (R (R Z7560 u24 24) u88 88) u122 122),Z2149,Z2149⟩,Z3321,(R Z4753 u72 72)⟩,⟨⟨Z1063,Z6607,Z1063,Z1063⟩,(R u112 (R u102 Z2385 102) 112),Z3654,(R Z4965 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5004 u76 76) u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1071,Z6659,Z1071,Z1071⟩,(R u102 Z2391 102),Z3668⟩,⟨⟨(R u65 Z226 65),(R Z5250 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1496,(R Z6907 u82 82),Z1496,Z1496⟩,(R u49 Z2707 49),(R Z3983 u72 72)⟩,⟨⟨(R u79 Z556 79),(R Z5487 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1822 36),(R Z7251 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u124 Z3105 124),Z4426⟩,⟨⟨(R u15 Z764 15),(R (R Z6114 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2154,(R (R (R Z7565 u24 24) u88 88) u122 122),Z2154,Z2154⟩,Z3378,(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5061,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1176 u88 88),Z6744,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2525 113),Z3739⟩,⟨⟨(R u102 Z293 102),Z5297,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1537 90),(R (R Z6957 u24 24) u88 88),(R u90 Z1537 90),(R u90 Z1537 90)⟩,Z2788,(R Z4046 u72 72)⟩,⟨⟨(R u79 Z646 79),Z5733,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1923 u103 103),(R (R Z7403 u24 24) u88 88),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u127 Z3163 127),Z4510⟩,⟨⟨(R Z888 u26 26),(R Z6203 u82 82),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2211,Z7783,Z2211,Z2211⟩,Z3456,(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5089,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R Z6798 u24 24) u88 88),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩,(R u49 Z2543 49),Z3814⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5356 u22 22),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7114 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2880 u40 40),Z4166⟩,⟨⟨Z704,(R (R Z5974 u24 24) u88 88),Z704,Z704⟩,⟨(R Z1998 u40 40),(R (R Z7520 u24 24) u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3212,(R Z4630 u103 103)⟩,⟨⟨Z970,(R (R Z6371 u24 24) u88 88),Z970,Z970⟩,(R u112 Z2269 112),Z3524,(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z5180 u120 120),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1392 u92 92),Z6844,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2623 113),Z3873⟩,⟨⟨(R Z483 u26 26),Z5436,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2986 u60 60),(R Z4290 u22 22)⟩,⟨⟨(R u15 Z731 15),(R (R Z6046 u24 24) u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2138,(R (R Z7541 u24 24) u88 88),Z2138,Z2138⟩,(R u127 Z3254 127),(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z6547,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,Z2354,Z3617,(R (R Z4941 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5011 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1110,Z6695,Z1110,Z1110⟩,(R u63 (R u15 Z2420 15) 63),Z3684⟩,⟨⟨(R u65 Z239 65),(R Z5260 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1503,(R Z6913 u82 82),Z1503,Z1503⟩,(R u113 Z2733 113),(R Z3992 u72 72)⟩,⟨⟨Z580,Z5498,Z580,Z580⟩,⟨(R u36 Z1832 36),(R Z7279 u82 82),(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R u124 (R Z3122 u92 92) 124) u128 128),Z4442⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z6134,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2166,(R Z7648 u92 92),Z2166,Z2166⟩,Z3397,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5067,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1181,(R Z6754 u82 82),Z1181,Z1181⟩,(R u113 Z2529 113),Z3746⟩,⟨⟨(R u15 Z305 15),Z5306,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1541,(R Z7047 u82 82),Z1541,Z1541⟩,(R u102 Z2798 102),(R Z4080 u76 76)⟩,⟨⟨(R u79 Z658 79),(R Z5744 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3175,(R Z4524 u103 103)⟩,⟨⟨Z941,(R Z6223 u82 82),Z941,Z941⟩,⟨Z2217,(R Z7795 u122 122),Z2217,Z2217⟩,Z3464,(R Z4807 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5095,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1350,(R (R Z6803 u24 24) u88 88),Z1350,Z1350⟩,(R u49 Z2548 49),Z3829⟩,⟨⟨(R u1 Z426 1),(R Z5367 u22 22),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1629,Z7133,Z1629,Z1629⟩,(R (R Z2885 u24 24) u40 40),Z4186⟩,⟨⟨Z710,Z5994,Z710,Z710⟩,⟨Z2084,(R (R Z7525 u24 24) u88 88),Z2084,Z2084⟩,(R (R Z3226 u122 122) u128 128),Z4652⟩,⟨⟨Z978,(R (R Z6390 u24 24) u88 88),Z978,Z978⟩,Z2295,Z3542,(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5197 u22 22),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1402,Z6870,Z1402,Z1402⟩,(R u113 Z2634 113),Z3878⟩,⟨⟨(R u90 Z495 90),(R Z5446 u103 103),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1737 u38 38),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2990 u26 26),Z4318⟩,⟨⟨(R u79 Z742 79),Z6059,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2142,(R (R Z7552 u24 24) u88 88),Z2142,Z2142⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z4744 u72 72) u76 76)⟩,⟨⟨(R Z1046 u22 22),(R Z6566 u122 122),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R Z2369 u38 38) u48 48),Z3632,(R (R (R Z4949 u22 22) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5039 u76 76) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z6714 u82 82),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u112 (R u104 Z2498 104) 112),Z3703⟩,⟨⟨Z258,(R Z5265 u120 120),Z258,Z258⟩,⟨(R u90 Z1527 90),(R (R Z6918 u24 24) u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u113 Z2744 113),(R Z4006 u72 72)⟩,⟨⟨Z587,Z5637,Z587,Z587⟩,⟨(R (R u36 Z1840 36) u40 40),(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,(R u63 Z3127 63),(R Z4460 u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6166 u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2177,(R (R Z7684 u92 92) u122 122),Z2177,Z2177⟩,Z3418,(R (R Z4784 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5073 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1259 u26 26),(R Z6767 u92 92),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2533 113),Z3763⟩,⟨⟨(R u15 Z318 15),(R Z5316 u22 22),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1546,(R (R Z7085 u24 24) u88 88),Z1546,Z1546⟩,(R u63 Z2811 63),(R Z4126 u22 22)⟩,⟨⟨Z680,(R Z5840 u120 120),Z680,Z680⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3189,Z4536⟩,⟨⟨Z951,Z6287,Z951,Z951⟩,(R Z2238 u111 111),Z3493,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5131,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1361,(R Z6820 u92 92),Z1361,Z1361⟩,(R u113 Z2568 113),Z3842⟩,⟨⟨(R u65 Z449 65),(R (R Z5396 u22 22) u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1656 u88 88) u128 128),Z7159,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u49 Z2927 49),(R Z4223 u103 103)⟩,⟨⟨Z716,Z6010,Z716,Z716⟩,⟨Z2115,(R (R Z7529 u24 24) u88 88),Z2115,Z2115⟩,(R u63 Z3233 63),(R Z4684 u120 120)⟩,⟨⟨Z985,(R (R (R Z6399 u24 24) u88 88) u122 122),Z985,Z985⟩,Z2339,Z3589,(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z5207 u22 22),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1471,Z6878,Z1471,Z1471⟩,(R u36 Z2653 36),Z3882⟩,⟨⟨(R Z507 u76 76),Z5453,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u36 Z1774 36),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R u127 (R u124 Z3045 124) 127),Z4328⟩,⟨⟨(R u79 Z748 79),Z6079,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2146,(R (R Z7557 u24 24) u88 88),Z2146,Z2146⟩,Z3317,(R (R Z4750 u72 72) u76 76)⟩,⟨⟨Z1053,Z6587,Z1053,Z1053⟩,(R u112 Z2378 112),Z3641,(R (R Z4958 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5055 u76 76) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1153 u24 24),(R (R Z6734 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2514 49),Z3722⟩,⟨⟨(R u102 Z283 102),(R Z5287 u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1532 90),(R (R Z6953 u24 24) u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,Z2764,(R Z4026 u72 72)⟩,⟨⟨(R u15 Z621 15),(R Z5725 u103 103),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1893 u38 38),(R (R Z7317 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3152 127),Z4486⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6194 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2186 u122 122),(R Z7758 u122 122),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3439,(R (R Z4792 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5081 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1268 90),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2537 113),Z3773⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5341 u22 22),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7092 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2847 127),Z4146⟩,⟨⟨Z694,Z5955,Z694,Z694⟩,⟨(R u102 Z1967 102),(R (R Z7512 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3197,Z4552⟩,⟨⟨Z965,(R (R Z6362 u24 24) u88 88),Z965,Z965⟩,(R u36 Z2244 36),Z3500,(R (R Z4856 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5145 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1382,Z6835,Z1382,Z1382⟩,(R u49 Z2608 49),Z3854⟩,⟨⟨Z463,(R Z5402 u22 22),Z463,Z463⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2956 113),(R Z4270 u22 22)⟩,⟨⟨Z722,Z6023,Z722,Z722⟩,⟨Z2134,(R (R Z7535 u24 24) u88 88),Z2134,Z2134⟩,(R u63 Z3241 63),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨Z1006,(R Z6487 u92 92),Z1006,Z1006⟩,(R Z2343 u111 111),Z3613,(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5239 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1482,(R (R Z6887 u24 24) u88 88),Z1482,Z1482⟩,(R u124 Z2688 124),Z3951⟩,⟨⟨(R u15 Z531 15),(R Z5461 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7228 u82 82) u92 92),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u127 Z3057 127),Z4350⟩,⟨⟨(R u15 Z759 15),Z6095,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2150,(R (R Z7561 u24 24) u88 88),Z2150,Z2150⟩,Z3324,(R Z4757 u72 72)⟩,⟨⟨Z1064,Z6611,Z1064,Z1064⟩,(R u112 Z2387 112),Z3660,(R Z4980 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5005 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1072,(R Z6670 u122 122),Z1072,Z1072⟩,(R u102 Z2392 102),Z3670⟩,⟨⟨(R u65 Z232 65),Z5252,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1497,(R Z6909 u82 82),Z1497,Z1497⟩,(R u49 Z2719 49),(R (R Z3986 u22 22) u72 72)⟩,⟨⟨(R u79 Z557 79),Z5488,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1826 36),(R Z7253 u82 82),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R (R u124 (R Z3118 u122 122) 124) u128 128),Z4428⟩,⟨⟨(R u15 Z766 15),(R Z6122 u92 92),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2155,(R (R (R Z7566 u24 24) u88 88) u122 122),Z2155,Z2155⟩,Z3392,(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1177 u88 88),(R Z6748 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2526 113),Z3741⟩,⟨⟨(R Z294 u72 72),(R Z5300 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u90 Z1538 90),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u102 Z2789 102),(R (R Z4058 u22 22) u76 76)⟩,⟨⟨(R u79 Z647 79),(R Z5735 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z7499 u24 24) u88 88),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u127 Z3164 127),(R Z4521 u103 103)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6214 u82 82),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2212,Z7787,Z2212,Z2212⟩,Z3458,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5090,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R Z6800 u24 24) u88 88),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,(R u49 Z2545 49),Z3823⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5362 u22 22),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7117 u92 92) u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2882 u24 24) u40 40),Z4168⟩,⟨⟨Z705,Z5978,Z705,Z705⟩,⟨(R Z2001 u40 40),(R (R (R Z7521 u24 24) u88 88) u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3213,(R (R Z4638 u103 103) u120 120)⟩,⟨⟨Z972,(R (R Z6378 u24 24) u88 88),Z972,Z972⟩,(R u124 Z2271 124),Z3525,(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨Z158,(R Z5193 u22 22),Z158,Z158⟩,⟨Z1393,Z6846,Z1393,Z1393⟩,(R u113 Z2624 113),Z3874⟩,⟨⟨(R Z484 u26 26),(R Z5440 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2987 u26 26) u60 60),(R Z4294 u22 22)⟩,⟨⟨(R u15 Z735 15),(R (R Z6047 u24 24) u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2139,(R (R Z7542 u24 24) u88 88),Z2139,Z2139⟩,(R u127 Z3257 127),(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z6551,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,Z2355,Z3618,(R (R Z4945 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5029 u76 76) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,(R Z6698 u122 122),Z1111,Z1111⟩,(R u63 (R u15 Z2421 15) 63),Z3686⟩,⟨⟨Z244,Z5261,Z244,Z244⟩,⟨Z1504,(R Z6914 u82 82),Z1504,Z1504⟩,(R u113 Z2738 113),(R Z3998 u72 72)⟩,⟨⟨Z581,(R Z5507 u120 120),Z581,Z581⟩,⟨(R u36 Z1833 36),(R (R Z7282 u82 82) u122 122),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z4448⟩,⟨⟨Z811,Z6139,Z811,Z811⟩,⟨Z2171,(R (R Z7651 u92 92) u122 122),Z2171,Z2171⟩,Z3399,(R Z4779 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5068,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z6760 u82 82),Z1235,Z1235⟩,(R u113 Z2530 113),Z3747⟩,⟨⟨(R u15 Z308 15),(R Z5311 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1543 90),(R Z7048 u82 82),(R u90 Z1543 90),(R u90 Z1543 90)⟩,(R u102 Z2799 102),(R Z4096 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z5751 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1956 102),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3177,Z4528⟩,⟨⟨Z948,(R Z6227 u82 82),Z948,Z948⟩,⟨Z2218,(R Z7836 u122 122),Z2218,Z2218⟩,Z3465,(R Z4808 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5099 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1351,(R (R Z6804 u24 24) u88 88),Z1351,Z1351⟩,(R u49 Z2549 49),Z3830⟩,⟨⟨(R u65 Z440 65),(R Z5372 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1630 u24 24),(R Z7136 u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2912,(R Z4190 u22 22)⟩,⟨⟨Z711,Z5998,Z711,Z711⟩,⟨Z2104,(R (R Z7526 u24 24) u88 88),Z2104,Z2104⟩,(R Z3227 u128 128),(R Z4662 u120 120)⟩,⟨⟨Z979,(R (R Z6394 u24 24) u88 88),Z979,Z979⟩,Z2300,Z3553,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R Z5200 u22 22) u103 103),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1411,(R Z6873 u122 122),Z1411,Z1411⟩,(R u113 Z2635 113),Z3879⟩,⟨⟨(R u90 Z502 90),Z5447,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1762 u100 100),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2991 u26 26) u60 60),Z4322⟩,⟨⟨(R u79 Z743 79),Z6063,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2143,(R (R Z7553 u24 24) u88 88),Z2143,Z2143⟩,(R u63 Z3266 63),(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R Z1048 u22 22),Z6571,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R (R Z2372 u38 38) u48 48),Z3635,(R (R Z4951 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5041 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1127 u82 82),(R (R Z6717 u24 24) u88 88),(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R (R u112 (R Z2503 u111 111) 112) u128 128),Z3716⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z5267,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1528,(R (R (R Z6947 u24 24) u88 88) u92 92),Z1528,Z1528⟩,(R u113 Z2745 113),(R Z4008 u72 72)⟩,⟨⟨Z588,Z5656,Z588,Z588⟩,⟨(R (R u36 Z1844 36) u40 40),(R (R Z7310 u24 24) u88 88),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,(R u63 Z3128 63),Z4470⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6171 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2180,Z7699,Z2180,Z2180⟩,Z3432,(R (R Z4786 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5075 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1262 90),Z6775,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2534 113),Z3765⟩,⟨⟨(R u15 Z320 15),(R (R Z5319 u22 22) u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1550,(R (R Z7089 u24 24) u88 88),Z1550,Z1550⟩,(R u63 Z2814 63),Z4130⟩,⟨⟨Z688,Z5842,Z688,Z688⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3194,(R Z4542 u120 120)⟩,⟨⟨Z952,(R (R Z6294 u24 24) u88 88),Z952,Z952⟩,(R Z2240 u111 111),Z3495,(R (R Z4851 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5140 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1364,(R Z6824 u92 92),Z1364,Z1364⟩,(R u113 Z2570 113),Z3847⟩,⟨⟨(R u65 Z450 65),(R Z5397 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R Z7162 u122 122),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,(R u113 Z2952 113),(R Z4254 u22 22)⟩,⟨⟨Z718,Z6014,Z718,Z718⟩,⟨Z2130,(R (R (R Z7530 u24 24) u88 88) u122 122),Z2130,Z2130⟩,(R u63 Z3234 63),Z4690⟩,⟨⟨Z986,Z6426,Z986,Z986⟩,Z2340,Z3591,(R (R Z4929 u76 76) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z5210,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1478,(R Z6880 u122 122),Z1478,Z1478⟩,(R u36 Z2659 36),Z3884⟩,⟨⟨Z512,(R Z5456 u103 103),Z512,Z512⟩,⟨Z1791,(R (R (R Z7212 u24 24) u82 82) u88 88),Z1791,Z1791⟩,(R u127 (R u124 Z3049 124) 127),(R Z4337 u103 103)⟩,⟨⟨(R u79 Z749 79),Z6083,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2147,(R (R Z7558 u24 24) u88 88),Z2147,Z2147⟩,Z3318,(R Z4751 u72 72)⟩,⟨⟨Z1058,Z6595,Z1058,Z1058⟩,(R u102 Z2382 102),Z3642,(R Z4959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5057 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1154 u24 24),Z6738,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2515 49),Z3733⟩,⟨⟨Z290,(R (R Z5289 u103 103) u120 120),Z290,Z290⟩,⟨Z1534,(R (R Z6954 u24 24) u88 88),Z1534,Z1534⟩,(R (R Z2776 u22 22) u38 38),(R Z4028 u72 72)⟩,⟨⟨(R u15 Z622 15),(R (R Z5729 u103 103) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1894 u38 38),(R (R Z7318 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3153 127),Z4490⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z6195 u82 82),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2188 u122 122),(R Z7762 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3451,(R (R (R Z4796 u22 22) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5082 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1287,(R (R Z6795 u24 24) u88 88),Z1287,Z1287⟩,(R u113 Z2538 113),Z3774⟩,⟨⟨Z354,(R Z5345 u22 22),Z354,Z354⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7093 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2850 127),Z4148⟩,⟨⟨Z695,Z5958,Z695,Z695⟩,⟨(R u102 Z1969 102),(R (R Z7513 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3200,(R Z4622 u103 103)⟩,⟨⟨Z966,(R (R Z6363 u24 24) u88 88),Z966,Z966⟩,Z2246,Z3510,(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5169 u103 103) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1388 u92 92),Z6840,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2610 49),Z3861⟩,⟨⟨Z472,(R (R Z5405 u22 22) u120 120),Z472,Z472⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7176 u82 82) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2958 113),(R Z4272 u22 22)⟩,⟨⟨Z723,(R Z6026 u122 122),Z723,Z723⟩,⟨Z2135,(R (R Z7536 u24 24) u88 88),Z2135,Z2135⟩,(R u63 Z3244 63),(R (R Z4734 u72 72) u76 76)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z6490 u92 92) u122 122),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,(R Z2344 u111 111),Z3614,(R (R Z4937 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5244 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1490,Z6891,Z1490,Z1490⟩,(R (R Z2696 u100 100) u120 120),(R (R Z3973 u72 72) u76 76)⟩,⟨⟨(R u79 Z550 79),Z5463,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1815 u100 100),(R (R Z7229 u82 82) u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z3061 127),(R Z4358 u120 120)⟩,⟨⟨(R u15 Z760 15),(R Z6098 u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2151,(R (R Z7562 u24 24) u88 88),Z2151,Z2151⟩,Z3326,(R (R Z4768 u22 22) u72 72)⟩,⟨⟨Z1065,Z6615,Z1065,Z1065⟩,(R u112 (R u102 Z2388 102) 112),Z3661,(R (R Z4988 u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17245 ok17245)
