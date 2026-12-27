import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s23785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861700624) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 9298140883638609985564) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206034056095482002) (lf 6125057697579801018376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 108863999754296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476770955) (lf 102265520603180) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1135043453861691432) (lf 1482805) (lf 1482805)) (node (lf 139103053766813) (lf 6272640659568023879692) (lf 139103053766813) (lf 139103053766813)) (lf 2105567)) (node (node (lf 46732801187861) (lf 981886984287633466) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 8264979113515059462196) (lf 16711622839) (lf 16711622839)) (node (lf 16040911047) (lf 9932603412) (lf 16040911047) (lf 16040911047)) (lf 3227943)) (node (node (lf 86321998758028) (lf 900799095143497744) (lf 86321998758028) (lf 86321998758028)) (node (lf 13490512009) (lf 9298240000213807661152) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 801731997163995174) (lf 16040911055) (lf 16040911055)) (lf 3490135))) (node (node (node (lf 1335435) (lf 1080971122617221136) (lf 1335435) (lf 1335435)) (node (lf 1053937981793255562) (lf 131948911886376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798001593970114710) (lf 8560036922513145774088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712016057) (lf 14764703804) (lf 16712016057) (lf 16712016057))) (node (node (lf 702640716170477700) (lf 136352529055788) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864341) (lf 100061195714604) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843297) (lf 97865930522636) (lf 1843297) (lf 1843297)) (lf 17249050849)) (node (node (lf 5838921751) (lf 1135017070347386952) (lf 5838921751) (lf 5838921751)) (node (lf 102816283967642) (lf 8265105214304626065460) (lf 102816283967642) (lf 102816283967642)) (node (lf 136905372803273) (lf 6567788577942053109796) (lf 136905372803273) (lf 136905372803273)) (lf 3506479)) (node (node (lf 1826967) (lf 1008885487811330064) (lf 1826967) (lf 1826967)) (node (lf 6241738765) (lf 1004400584444756004) (lf 6241738765) (lf 6241738765)) (node (lf 17248952557) (lf 115459861659686) (lf 17248952557) (lf 17248952557)) (lf 3195235))) (node (node (node (lf 11074183301) (lf 963877533110681628) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 900819985864507432) (lf 1433647) (lf 1433647)) (node (lf 138003542139083) (lf 990866690986704904) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 115462277578826) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 1116988376039227438) (lf 11745222791) (lf 11745222791)) (node (lf 828761849185206420) (lf 117653516222508) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1876131) (lf 120955675049996) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 101165137297544) (lf 1080981571400237142) (lf 101165137297544) (lf 101165137297544)) (node (lf 516155) (lf 1080966172667183162) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 801730897652367396) (lf 16846250187) (lf 16846250187)) (lf 3309885)) (node (node (lf 29139809902597) (lf 1134992876326158364) (lf 29139809902597) (lf 29139809902597)) (node (lf 8781650092016033906830) (lf 122607895019576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 1044928579018129450) (lf 16309182643) (lf 16309182643)) (lf 3539313))) (node (node (node (lf 1122313) (lf 109962102112296) (lf 1122313) (lf 1122313)) (node (lf 16174669969) (lf 119852807913512) (lf 16174669969) (lf 16174669969)) (node (lf 51133398294557) (lf 6567707499954620760076) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 9003002008747719229510) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1187981) (lf 1135014320561684532) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 1135043453861691436) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693605) (lf 90169885884436) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 8043618171440365453450) (lf 702640709391581200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 1008919572671791182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091621) (lf 111061680865316) (lf 139104396091621) (lf 139104396091621)) (lf 3457357)) (node (node (lf 88858040197222780681601030) (lf 8855247889082935050268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131956429357200) (lf 6051162634893771505672) (lf 131956429357200) (lf 131956429357200)) (node (lf 1135043461982748852) (lf 1062947375842558002) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 878300893047848976) (lf 286739) (lf 286739)) (node (lf 10920940896786378424328) (lf 9150666010240467468316) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 64327672045589) (lf 738665109706276872) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872496543863466164280) (lf 127555697705016) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476885643) (lf 113260637044780) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 819754091852234796) (lf 64325255864371) (lf 64325255864371)) (node (lf 1135030266232520860) (lf 91268860657676) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2023663)) (node (node (lf 83418980840616371454885892) (lf 1080971125435793466) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622837) (lf 8265042163909842763828) (lf 16711622837) (lf 16711622837)) (node (lf 15503777959) (lf 108861583835156) (lf 15503777959) (lf 15503777959)) (lf 3162411)) (node (node (lf 120956816359564) (lf 1080943082922672144) (lf 120956816359564) (lf 120956816359564)) (node (lf 15638012041) (lf 1004384090159480844) (lf 15638012041) (lf 15638012041)) (node (lf 1974385) (lf 8707664934791293583398) (lf 1974385) (lf 1974385)) (lf 3440987))) (node (node (node (lf 1089541) (lf 89620666974236) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 95663149137960) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761481) (lf 93467615510536) (lf 1761481) (lf 1761481)) (node (lf 8255332411) (lf 1044950569250865212) (lf 8255332411) (lf 8255332411))) (node (node (lf 85771370446980) (lf 819750800632234030) (lf 85771370446980) (lf 85771370446980)) (node (lf 64324987297813) (lf 1135007169977434156) (lf 64324987297813) (lf 64324987297813)) (node (lf 12987084341976450695200) (lf 828739301277106188) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105569)) (node (node (lf 1761431) (lf 1008919579315667022) (lf 1761431) (lf 1761431)) (node (lf 1126002723126591642) (lf 8855446060660679245876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1117020816129425608) (lf 8117315080136474017828) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391797)) (node (node (lf 6509830161) (lf 9298167898639304491024) (lf 6509830161) (lf 6509830161)) (node (lf 182525104832524) (lf 1099000915631702052) (lf 182525104832524) (lf 182525104832524)) (node (lf 1990771) (lf 134151559610406) (lf 1990771) (lf 1990771)) (lf 3178857))) (node (node (node (lf 4764803079) (lf 1080971123422527516) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 102260219002920) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675210) (lf 111059801817096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 134153975529546) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 819754099167117364) (lf 1187857) (lf 1187857)) (node (lf 1098979476296204436) (lf 138546787287084) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1892515) (lf 8707754992490189996044) (lf 1892515) (lf 1892515)) (lf 3178765)) (node (node (lf 3959660571) (lf 1080983770423492698) (lf 3959660571) (lf 3959660571)) (node (lf 2097336) (lf 7896134315027861192776) (lf 2097336) (lf 2097336)) (node (lf 68727060930667) (lf 828752495416639524) (lf 68727060930667) (lf 68727060930667)) (lf 3211591)) (node (node (lf 88255274414891845003001860) (lf 900805692213264412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16175079631) (lf 122609640030268) (lf 16175079631) (lf 16175079631)) (node (lf 66528305913909) (lf 111062083518506) (lf 66528305913909) (lf 66528305913909)) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 119857706909736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 138546787287080) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510321749) (lf 8559955859918876213260) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703836) (lf 9003074085033454960744) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5570207763) (lf 963870386754863158) (lf 5570207763) (lf 5570207763)) (node (lf 1107986675685277846) (lf 900815588623450158) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15638241445) (lf 747678906030800916) (lf 15638241445) (lf 15638241445)) (lf 3522845)) (node (node (lf 51131384569877) (lf 8855139796094808195088) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 1080981565829988436) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 129753378816036) (lf 138554573168874) (lf 138554573168874)) (lf 3408207)) (node (node (lf 819750800901554310) (lf 8264979100320919928860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834460741651) (lf 630578718649188360) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986896951) (lf 115460666966066) (lf 7986896951) (lf 7986896951)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 878304191582781456) (lf 1204357) (lf 1204357)) (node (lf 58827026571307) (lf 100059182366760) (lf 58827026571307) (lf 58827026571307)) (node (lf 1761367) (lf 8707601867903835865096) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 8707854095871248138296) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1155085) (lf 119857706909740) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 98961684070444) (lf 29140480991253) (lf 29140480991253)) (node (lf 794719) (lf 765688906493804556) (lf 794719) (lf 794719)) (lf 8658067577)) (node (node (lf 99516339626131) (lf 1135014320964337722) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064422427) (lf 927840484922605620) (lf 33539064422427) (lf 33539064422427)) (node (lf 62129454227497) (lf 127553281785876) (lf 62129454227497) (lf 62129454227497)) (lf 3326251)) (node (node (lf 221207) (lf 7379508356586416799760) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 1004392886789505044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723052) (lf 8560118003799113007142) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 878297595318222876) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 900818886352863272) (lf 59926403964941) (lf 59926403964941)) (node (lf 2040009) (lf 9002812823478508863496) (lf 2040009) (lf 2040009)) (node (lf 16980599003) (lf 1062977062656868412) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 900827139535339566) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740181) (lf 1080966172666970156) (lf 101716973740181) (lf 101716973740181)) (node (lf 17248821469) (lf 9395732492) (lf 17248821469) (lf 17248821469)) (lf 3219847)) (node (node (lf 14429905047) (lf 117660831105108) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 9298239976024551850036) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742763) (lf 6789167521225479897124) (lf 7315742763) (lf 7315742763)) (lf 3424567)) (node (node (lf 352291) (lf 810733698323644444) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 14966669354) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 801734196187250730) (lf 16577896691) (lf 16577896691)) (lf 3244397))) (node (node (node (lf 11208302727) (lf 10939105320) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 1135009369000722472) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956382669815962) (lf 129751499767816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 134154512400466) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1224996691971784716) (lf 963877534721294388) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93694038668630720082395158) (lf 1008926169741606956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990851) (lf 9003001976861882023948) (lf 1990851) (lf 1990851)) (lf 3440913)) (node (node (lf 10537361547) (lf 1080987068958376032) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 8043744296414825070664) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 8707691955289546227748) (lf 68727060930661) (lf 68727060930661)) (lf 3342663)) (node (node (lf 125356406513826) (lf 1008892084880769052) (lf 125356406513826) (lf 125356406513826)) (node (lf 15101141137) (lf 14966898758) (lf 15101141137) (lf 15101141137)) (node (lf 112434676543674628493180980) (lf 8707908131370195288106) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3449251))) (node (node (node (lf 9740205152083120300036) (lf 136350381572136) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 92487031319405306755432466) (lf 1008926169741606952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510321693) (lf 6789140486433576091660) (lf 6510321693) (lf 6510321693)) (lf 1056879)) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 1008901980485746734) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892455) (lf 801722101559345172) (lf 1892455) (lf 1892455)) (lf 3522847)) (node (node (lf 85837127663781805736280084) (lf 900799095143464976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 1135030259721961556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 9003001990056021557284) (lf 7584211051) (lf 7584211051)) (lf 3539279)) (node (node (lf 8486322024707295297670) (lf 9150485866255372320796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 8707493781512778776584) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 134152364916786) (lf 16712130743) (lf 16712130743)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 963877532305375248) (lf 1204359) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 5637505064) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14430134471) (lf 6789149491433807593480) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 9003074058645175894072) (lf 16712114409) (lf 16712114409))) (node (node (lf 3020136461) (lf 131952334995500) (lf 3020136461) (lf 3020136461)) (node (lf 33538930286613) (lf 1080962874132037676) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843423) (lf 8560054939110678544396) (lf 1843423) (lf 1843423)) (lf 8658034785)) (node (node (lf 810733704834072708) (lf 1008916280780783688) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 1008905279020630068) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500509225) (lf 9003001981259928535060) (lf 66527500509225) (lf 66527500509225)) (lf 3522861)) (node (node (lf 1269911) (lf 9150395787665754980368) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 14966489108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194345) (lf 1044926379994873894) (lf 16175194345) (lf 16175194345)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 878301993364799516) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723149) (lf 1008905279020367912) (lf 59927477723149) (lf 59927477723149)) (node (lf 104576584825608357357961242) (lf 8560117987306438590472) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 120959567364166) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956871) (lf 981891932828155950) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573461) (lf 1080973869248479276) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892581) (lf 1098955282677465100) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 12416360585) (lf 136352529055828) (lf 12416360585) (lf 12416360585)) (node (lf 68723570810925) (lf 8855401025763917086774) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726091) (lf 8117333094534983532580) (lf 15906726091) (lf 15906726091)) (lf 3277113)) (node (node (lf 1400995) (lf 981870486713860124) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 11946156082) (lf 13893197967) (lf 13893197967)) (node (lf 16577880275) (lf 101166478721066) (lf 16577880275) (lf 16577880275)) (lf 3441009))) (node (node (node (lf 11208417415) (lf 98966985670696) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 1080973869248479272) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057755) (lf 9003001974662858768392) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 129757942218856) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956877) (lf 1008913530995081268) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 1117015860944044076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7315726437) (lf 6125057704176870785044) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 14698111123) (lf 1117024662070427760) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 1044925280483246116) (lf 7584194605) (lf 7584194605)) (lf 3539273)) (node (node (lf 1368103) (lf 783712102706954268) (lf 1368103) (lf 1368103)) (node (lf 123159128375440) (lf 15571083368) (lf 123159128375440) (lf 123159128375440)) (node (lf 9298276040563618513076) (lf 9002839868166017318962) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3187075))) (node (node (node (lf 2885787659) (lf 98966985670700) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273753084066) (lf 1117015860944044072) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718556701) (lf 8117306059743079727116) (lf 68725718556701) (lf 68725718556701)) (lf 115457138689183988937637950)) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750364200) (lf 8264961099116549947444) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16040927463) (lf 8707664924895688933396) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 86322065875085) (lf 1116971880478474256) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 9150666042126304673878) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 6567806593440074252326) (lf 16175194347) (lf 16175194347)) (lf 3424597)) (node (node (lf 31338833174537) (lf 1080949679992766492) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970954113218) (lf 666607515668217864) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 990893079265771576) (lf 16577781943) (lf 16577781943)) (lf 13086916643))))) (node (node (node (node (node (lf 155653) (lf 107212047745040) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 8855446047466539712540) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 6272631650169745866760) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515496) (lf 111063023042616) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13624254603) (lf 107214866432044) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 810743593928343596) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103322218653) (lf 6567788564747913576460) (lf 139103322218653) (lf 139103322218653)) (lf 2056439)) (node (node (lf 10182836931262867980292) (lf 1008908582051905594) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 8855274923874838855732) (lf 16711622839) (lf 16711622839)) (node (lf 16040911015) (lf 1044916484390223892) (lf 16040911015) (lf 16040911015)) (lf 3309863)) (node (node (lf 990878240020267148) (lf 79170474704912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638012103) (lf 9298276037806919712880) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 97867675353126) (lf 16040911023) (lf 16040911023)) (lf 3539287))) (node (node (node (lf 1597579) (lf 1116982327450206224) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 136347495268392) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101255881) (lf 8707610875103090622472) (lf 15101255881) (lf 15101255881)) (node (lf 2056315) (lf 15570108476) (lf 2056315) (lf 2056315))) (node (node (lf 702640716170477700) (lf 138549404860460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661720085) (lf 1008906378532012076) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585337444088922204) (lf 8117369110137863028748) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 2105597)) (node (node (lf 1237139) (lf 113262784577614) (lf 1237139) (lf 1237139)) (node (lf 137451504287914) (lf 9150548929844295155764) (lf 137451504287914) (lf 137451504287914)) (node (lf 9150666052579048063176) (lf 6789149506826970382372) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162419)) (node (node (lf 122056126677134) (lf 1080943082922999824) (lf 122056126677134) (lf 122056126677134)) (node (lf 7315480589) (lf 1004403882979688484) (lf 7315480589) (lf 7315480589)) (node (lf 1974509) (lf 120957419880486) (lf 1974509) (lf 1974509)) (lf 3228003))) (node (node (node (lf 738671712145571973) (lf 1008895937198424092) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 25841409253391) (lf 1008906378532012072) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733373595) (lf 1044909887320457224) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084797) (lf 120959835799626) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 13892706439) (lf 1116999921649516590) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319140) (lf 123151745450028) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351)) (lf 3260681)) (node (node (lf 1269787) (lf 1117010368419266646) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 8855446063959214129210) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 97867541135396) (lf 16846250155) (lf 16846250155)) (lf 3350935)) (node (node (lf 55528894308389) (lf 783712100156801052) (lf 55528894308389) (lf 55528894308389)) (node (lf 15101190345) (lf 14966784056) (lf 15101190345) (lf 15101190345)) (node (lf 2007157) (lf 1062942977796046890) (lf 2007157) (lf 2007157)) (lf 3178869))) (node (node (node (lf 22541129293831) (lf 113262784528424) (lf 22541129293831) (lf 22541129293831)) (node (lf 1974417) (lf 123151745450024) (lf 1974417) (lf 1974417)) (node (lf 8389369947) (lf 666609714691473420) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975724) (lf 8117513259410799607882) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1187977) (lf 837769597188259894) (lf 1187977) (lf 1187977)) (node (lf 135802102669479) (lf 810743596075876398) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852564517) (lf 8560027921910960783380) (lf 7852564517) (lf 7852564517)) (lf 3440925)) (node (node (lf 1286173) (lf 702640709660016656) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 1080977167783460942) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 115459727441956) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490125)) (node (node (lf 88859811084653856798556166) (lf 9150395794262824747036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1098976173398392882) (lf 2023543) (lf 2023543)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752043212816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 9298275991627431346204) (lf 1400875) (lf 1400875)) (node (lf 1531287651155091538) (lf 90169080578056) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 13872528070710259417144) (lf 129754720993336) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13624369291) (lf 113262784528428) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834789) (lf 837768490630152236) (lf 33538661834789) (lf 33538661834789)) (node (lf 1135030266232520860) (lf 8560036924712169029644) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2023647)) (node (node (lf 10182981059645553156100) (lf 1116994973108994106) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 2039993) (lf 8855337974269622157364) (lf 2039993) (lf 2039993)) (node (lf 9076870068535266164902) (lf 111060607123476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331)) (node (node (lf 270363) (lf 1116971880478507024) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1004392886252634124) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 9002812839971183280166) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473755))) (node (node (node (lf 872488965) (lf 107212853018652) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 1116988373152940072) (lf 59926403964965) (lf 59926403964965)) (node (lf 2040023) (lf 8560054936911655288840) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 1044956066809086012) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771571798148) (lf 878301994572759086) (lf 85771571798148) (lf 85771571798148)) (node (lf 93089501971846011145191444) (lf 900822184887795756) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1585337444088922144) (lf 101164465455116) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3162371)) (node (node (lf 12282159251) (lf 1080977173353726030) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504365) (lf 9150593965840568942644) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117024664621465800) (lf 8560036937906308562980) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473717)) (node (node (lf 1335331) (lf 9150666003643397701648) (lf 1335331) (lf 1335331)) (node (lf 1495254456089526284) (lf 801731999512805414) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7852679251) (lf 8560280133385698639910) (lf 7852679251) (lf 7852679251)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 1116999920441557020) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 1008908577555300392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191345281055680184474) (lf 115457848393736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 120960372670546) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143082815497) (lf 878301994975412276) (lf 18143082815497) (lf 18143082815497)) (node (lf 1499191) (lf 1080981565829988396) (lf 1499191) (lf 1499191)) (node (lf 1990891) (lf 8117513225325939146764) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 6107144219) (lf 1117012567442522202) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 1080973869248577608) (lf 1597507) (lf 1597507)) (node (lf 62129722712109) (lf 101166076067876) (lf 62129722712109) (lf 62129722712109)) (lf 3227975)) (node (node (lf 88255274414894044026257412) (lf 927827290380140572) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15101190289) (lf 129749620613180) (lf 15101190289) (lf 15101190289)) (node (lf 68727329169461) (lf 127554758180906) (lf 68727329169461) (lf 68727329169461)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 123156241842216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30240126951443) (lf 1008923970718318632) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725987057749) (lf 9002677717688710758412) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609204256988)) (node (node (lf 5570256915) (lf 981884785264377910) (lf 5570256915) (lf 5570256915)) (node (lf 1107986675685179542) (lf 927837186387722286) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16443613413) (lf 91269397528596) (lf 16443613413) (lf 16443613413)) (lf 3359007)) (node (node (lf 51131384569869) (lf 9150287701274697891856) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393151111) (lf 1008926169741606996) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554371817700) (lf 134151425392676) (lf 138554371817700) (lf 138554371817700)) (lf 3440975)) (node (node (lf 1035927981531652258) (lf 9150422815860589019164) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618214931) (lf 76974940848136) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798647) (lf 120958225186866) (lf 7986798647) (lf 7986798647)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 900827137522073616) (lf 1335429) (lf 1335429)) (node (lf 32438747488267) (lf 102258474057768) (lf 32438747488267) (lf 32438747488267)) (node (lf 47834326425623) (lf 9002749773083725561864) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 9003002001051137835064) (lf 16712130793) (lf 16712130793))) (node (node (lf 24740957921293) (lf 119859854393388) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 963869282075574316) (lf 64324987412517) (lf 64324987412517)) (node (lf 778331) (lf 93467883945996) (lf 778331) (lf 778331)) (lf 8658067569)) (node (node (lf 10537312389) (lf 927851487487967304) (lf 10537312389) (lf 10537312389)) (node (lf 67624059232299) (lf 8265069185507607035956) (lf 67624059232299) (lf 67624059232299)) (node (lf 66528037642313) (lf 129752305074196) (lf 66528037642313) (lf 66528037642313)) (lf 3391789)) (node (node (lf 221199) (lf 810727103401459728) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 1004396185324437524) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 8707691956389057855526) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 810737553593761820) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 927840484519739432) (lf 33538124849165) (lf 33538124849165)) (node (lf 136354475983048) (lf 828737102253850632) (lf 136354475983048) (lf 136354475983048)) (node (lf 16980598971) (lf 1099005860212703292) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 927848737299611694) (lf 5301739535) (lf 5301739535)) (node (lf 134702591025331) (lf 1116994970222805036) (lf 134702591025331) (lf 134702591025331)) (node (lf 2105569) (lf 990868890009960460) (lf 2105569) (lf 2105569)) (lf 3227907)) (node (node (lf 1237141) (lf 119859854393428) (lf 1237141) (lf 1237141)) (node (lf 68723570860077) (lf 9298276004821570879540) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181262891) (lf 765702100633337892) (lf 7181262891) (lf 7181262891)) (lf 3473719)) (node (node (lf 417827) (lf 837755296490520604) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 1004403883919212594) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 97867943788586) (lf 16846332147) (lf 16846332147)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 13086588968) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 927851479636181032) (lf 11745419407) (lf 11745419407)) (node (lf 1810525) (lf 134149546344456) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 127558113624156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1224996691971784712) (lf 981883685752750132) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407855654) (lf 1080983764853276716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990819) (lf 8707908114877520871436) (lf 1990819) (lf 1990819)) (lf 3457297)) (node (node (lf 12550643867) (lf 1117015865977405536) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 8855419050058031251528) (lf 1630403) (lf 1630403)) (node (lf 62129722662957) (lf 9002839860469435924516) (lf 62129722662957) (lf 62129722662957)) (lf 3375433)) (node (node (lf 125355399856260) (lf 1080949679992438812) (lf 125355399856260) (lf 125355399856260)) (node (lf 16174882961) (lf 14966931530) (lf 16174882961) (lf 16174882961)) (node (lf 139104664576181) (lf 9003074050948594499626) (lf 139104664576181) (lf 139104664576181)) (lf 3473785))) (node (node (node (lf 13490004101) (lf 138549404860456) (lf 13490004101) (lf 13490004101)) (node (lf 102816619602099) (lf 1080983764853276712) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725987057693) (lf 738667308729532428) (lf 68725987057693) (lf 68725987057693)) (lf 1007735)) (node (node (lf 14161191059) (lf 1080963977066709046) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 1080959575597416494) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047274567) (lf 97866467393556) (lf 7047274567) (lf 7047274567)) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 79170474672144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 1117024657037197396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 8707908128071660404772) (lf 7584211023) (lf 7584211023)) (lf 3162451)) (node (node (lf 31338833174565) (lf 9298059818845317169180) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438002440724053245970) (lf 6051198663690790535176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 8560280139982768406578) (lf 16577880279) (lf 16577880279)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 981891930814890000) (lf 1335431) (lf 1335431)) (node (lf 102816082649227) (lf 117653515894824) (lf 102816082649227) (lf 102816082649227)) (node (lf 14430134423) (lf 747672308961034248) (lf 14430134423) (lf 14430134423)) (node (lf 136905641238713) (lf 13288128572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 80999653353768227677749252) (lf 131954482479148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325524332597) (lf 1116991671687872556) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827035) (lf 8707628891700623392780) (lf 1827035) (lf 1827035)) (lf 8657969249)) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1080962874132299828) (lf 138001260109995) (lf 138001260109995)) (node (lf 108807751488355205487820840) (lf 8707908119275567382548) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359023)) (node (node (lf 1269903) (lf 9297969740255699828752) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 1004423673115541524) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974511) (lf 1062940778772791334) (lf 1974511) (lf 1974511)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 837759151358033948) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 1080962874132037672) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 104576584825608357357895706) (lf 8707691939896383438856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 127556637229126) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 1008913530592428078) (lf 13892722831) (lf 13892722831)) (node (lf 101716973625493) (lf 1117002666804314156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1925349) (lf 108861046964236) (lf 1925349) (lf 1925349)) (lf 3482023)) (node (node (lf 1220745) (lf 138551552344148) (lf 1220745) (lf 1220745)) (node (lf 68723570810909) (lf 9150666024534118629430) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906726059) (lf 8560054952304818077732) (lf 15906726059) (lf 15906726059)) (lf 3359035)) (node (node (lf 1466531) (lf 1008892084880736284) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 14966734898) (lf 16040714439) (lf 16040714439)) (node (lf 16577880243) (lf 8707691958588081111082) (lf 16577880243) (lf 16577880243)) (lf 3457393))) (node (node (node (lf 13355901063) (lf 107214463729704) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 1117002666804314152) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332555816989) (lf 8707908112678497615880) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 134155988795496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1187983) (lf 1080962877555081268) (lf 1187983) (lf 1187983)) (node (lf 101717107957927) (lf 1135030259721961516) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852597349) (lf 6567779561946705330196) (lf 7852597349) (lf 7852597349)) (lf 3227925)) (node (node (lf 12550627467) (lf 1135039058432458864) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 9150666034429723279432) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389500973) (lf 1062939679261163556) (lf 8389500973) (lf 8389500973)) (lf 3162443)) (node (node (lf 30239724216359) (lf 810733700471226396) (lf 30239724216359) (lf 30239724216359)) (node (lf 131955221397648) (lf 15839518828) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135043461982863540) (lf 11945869362) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3219847))) (node (node (node (lf 5033517067) (lf 107214463729708) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 1135030259721961512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369885) (lf 8560027917512914272268) (lf 8389369885) (lf 8389369885)) (lf 2105595)) (node (node (lf 14161240211) (lf 1135014320695902262) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 8855256909476329340980) (lf 12416639157) (lf 12416639157)) (node (lf 16577798375) (lf 828743699323617300) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 121506572230805) (lf 1134986279256391696) (lf 121506572230805) (lf 121506572230805)) (node (lf 1477237857281687560) (lf 8855446081551400173658) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194319) (lf 765703200144965670) (lf 16175194319) (lf 16175194319)) (lf 3539285)) (node (node (lf 57728185999399) (lf 1134992876326518812) (lf 57728185999399) (lf 57728185999399)) (node (lf 981902380672499858) (lf 81372987424776) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 1044936275599523896) (lf 16577650871) (lf 16577650871)) (lf 734172510832263184))))) (node (node (node (node (node (lf 155655) (lf 878297594512916496) (lf 155655) (lf 155655)) (node (lf 57728185999369) (lf 9150593952646429409308) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995624981) (lf 6567779555349635563528) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 115461069619256) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11476787339) (lf 109962102112300) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 95663149137964) (lf 31339638579237) (lf 31339638579237)) (node (lf 138553499295962) (lf 6789149493632830849036) (lf 138553499295962) (lf 138553499295962)) (lf 2056431)) (node (node (lf 10182981059645553156114) (lf 1008913531397734458) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1515701) (lf 9150422829054728552500) (lf 1515701) (lf 1515701)) (node (lf 16577781959) (lf 1062930883168141332) (lf 16577781959) (lf 16577781959)) (lf 3424553)) (node (node (lf 120956816408724) (lf 963849490866208784) (lf 120956816408724) (lf 120956816408724)) (node (lf 1908937) (lf 122604673794056) (lf 1908937) (lf 1908937)) (node (lf 16040714415) (lf 7453286337776762372134) (lf 16040714415) (lf 16040714415)) (lf 3359067))) (node (node (node (lf 1597587) (lf 1116999919636250640) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 138546786959400) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711950551) (lf 9002758780282980319240) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 15838576700) (lf 8389615707) (lf 8389615707))) (node (node (lf 79174300680324) (lf 810743601377476654) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524299813) (lf 1080963973643681836) (lf 64325524299813) (lf 64325524299813)) (node (lf 1585320401457348640) (lf 8560090967907697573900) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 2105593)) (node (node (lf 1237127) (lf 963883583041880142) (lf 1237127) (lf 1237127)) (node (lf 137451504287898) (lf 8265123228703135580212) (lf 137451504287898) (lf 137451504287898)) (node (lf 1117024664621465828) (lf 747687702123823140) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227955)) (node (node (lf 2214830097) (lf 8855446040869469945872) (lf 2214830097) (lf 2214830097)) (node (lf 7315628045) (lf 122606552842276) (lf 7315628045) (lf 7315628045)) (node (lf 1974505) (lf 127554489745446) (lf 1974505) (lf 1974505)) (lf 3309923))) (node (node (node (lf 1105927) (lf 1008913529384468508) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 1080963973643681832) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003407855771) (lf 1062924286098374664) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 127556905664586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892968591) (lf 1135002774548742190) (lf 13892968591) (lf 13892968591)) (node (lf 1098979476296319124) (lf 131948912214060) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 1946378259) (lf 1135024766928781398) (lf 1946378259) (lf 1946378259)) (node (lf 516143) (lf 9150593969139103825978) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 8560090981101837107236) (lf 15772246187) (lf 15772246187)) (lf 3547567)) (node (node (lf 55528894341157) (lf 810733698323677212) (lf 55528894341157) (lf 55528894341157)) (node (lf 16174932169) (lf 1099000916973879352) (lf 16174932169) (lf 16174932169)) (node (lf 68727597867093) (lf 1098971775351881770) (lf 68727597867093) (lf 68727597867093)) (lf 3277173))) (node (node (node (lf 22541129293829) (lf 13086916648) (lf 22541129293829) (lf 22541129293829)) (node (lf 16107552912) (lf 131948912214056) (lf 16107552912) (lf 16107552912)) (node (lf 6241869853) (lf 81373255860236) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 8707908158857985982556) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1204243) (lf 927848737836482614) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8264952088618760306734) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906709733) (lf 9002749779680795328532) (lf 15906709733) (lf 15906709733)) (lf 3473693)) (node (node (lf 33537050976269) (lf 6641530507245635469328) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 9298167932724164952142) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 120957285662756) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539277)) (node (node (lf 88859811120682653817520134) (lf 9297969746852769595420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618231379) (lf 6272523563778688778248) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 108863597101106) (lf 8121147479) (lf 8121147479)) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 878301992559493136) (lf 1106053) (lf 1106053)) (node (lf 32438747504683) (lf 95660598984744) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308438262509879316) (lf 8117306057544056471560) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710125199416) (lf 134152767569976) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13624500363) (lf 13086916652) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834773) (lf 900818886352863276) (lf 33538661834773) (lf 33538661834773)) (node (lf 138553297944732) (lf 8707610877302113878028) (lf 138553297944732) (lf 138553297944732)) (lf 1958111)) (node (node (lf 10537312403) (lf 1116999922454822970) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 9150485879449511854132) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 115458653700116) (lf 1908841) (lf 1908841)) (lf 3260715)) (node (node (lf 270359) (lf 1134986279256424464) (lf 270359) (lf 270359)) (node (lf 6107553867) (lf 122604942229516) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323242088) (lf 828753594928267302) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539291))) (node (node (node (lf 1409359877) (lf 89620667007004) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 819754091852234792) (lf 33538124898317) (lf 33538124898317)) (node (lf 1843401) (lf 8707628889501600137224) (lf 1843401) (lf 1843401)) (node (lf 16980599027) (lf 1062970465587003452) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171471) (lf 837765199141748782) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 102260219002924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1843421) (lf 8560117989505461846028) (lf 1843421) (lf 1843421)) (lf 3187075)) (node (node (lf 12282159239) (lf 1117005970372755534) (lf 12282159239) (lf 12282159239)) (node (lf 33539064504349) (lf 9298167918430513791028) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117024664621449416) (lf 8707610890496253411364) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506485)) (node (node (lf 303139) (lf 9298275985030361579536) (lf 303139) (lf 303139)) (node (lf 182526178721804) (lf 14966636582) (lf 182526178721804) (lf 182526178721804)) (node (lf 7852679219) (lf 8707908129171172032550) (lf 7852679219) (lf 7852679219)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 1134996726765027356) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 1080966172666970152) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675162) (lf 120955406614536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 127557442535506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035172900632860393480) (lf 837768497676632116) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 1117010363385823276) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925315) (lf 8560280119092047478796) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 6107389979) (lf 1135026965952036954) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 1117002666804412488) (lf 581699) (lf 581699)) (node (lf 8389501035) (lf 8117396144929766834212) (lf 8389501035) (lf 8389501035)) (lf 3260743)) (node (node (lf 125906229436549) (lf 85767544471580) (lf 125906229436549) (lf 125906229436549)) (node (lf 16174932113) (lf 129757338239036) (lf 16174932113) (lf 16174932113)) (node (lf 112434676557187077582389332) (lf 129753781469226) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3408249))) (node (node (node (lf 9740205152082650513412) (lf 123158389325864) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 63225610018867) (lf 1080981565829988392) (lf 63225610018867) (lf 63225610018867)) (node (lf 53332555767837) (lf 6125057699778824273932) (lf 53332555767837) (lf 53332555767837)) (lf 1056891)) (node (node (lf 10134659219) (lf 981891933365026870) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 963865983540953134) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906676901) (lf 8560036929110215540756) (lf 15906676901) (lf 15906676901)) (lf 3473695)) (node (node (lf 85835946946058649289785356) (lf 79167790317584) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489772093634) (lf 1080983764853276756) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138554573168868) (lf 8707755005684329529380) (lf 138554573168868) (lf 138554573168868)) (lf 3457359)) (node (node (lf 1035923583015338118) (lf 8265042150715703230492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63227757748243) (lf 8117197971152999383048) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986667575) (lf 127555295051826) (lf 7986667575) (lf 7986667575)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 927848735286345744) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 109955994976296) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856248672278) (lf 6272640657369000624136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 8707908139066776682552) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946296333) (lf 123156241842220) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 981883680853491756) (lf 64324987412501) (lf 64324987412501)) (node (lf 778327) (lf 7305676342096147333132) (lf 778327) (lf 778327)) (lf 8658067553)) (node (node (lf 12147990677) (lf 963880284506996808) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550665754) (lf 9150512901047276126260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642281) (lf 134150351650836) (lf 66528037642281) (lf 66528037642281)) (lf 3457325)) (node (node (lf 188431) (lf 8264952072126085890064) (lf 188431) (lf 188431)) (node (lf 1053962173398212802) (lf 1004403881905946644) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200706664) (lf 9002839861568947552294) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 878300893853155356) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 98961684070440) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794139) (lf 101164197019656) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 1099008059235991612) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 107214061338670) (lf 5301985295) (lf 5301985295)) (node (lf 99517816152213) (lf 109956800512044) (lf 99517816152213) (lf 99517816152213)) (node (lf 942181) (lf 1044912086343712780) (lf 942181) (lf 942181)) (lf 3285391)) (node (node (lf 1237129) (lf 123158389325908) (lf 1237129) (lf 1237129)) (node (lf 68723570860061) (lf 8855337975369133785142) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040960235) (lf 93469494558756) (lf 16040960235) (lf 16040960235)) (lf 3506487)) (node (node (lf 1351843) (lf 900805692213231644) (lf 1351843) (lf 1351843)) (node (lf 13893198023) (lf 122607492366386) (lf 13893198023) (lf 13893198023)) (node (lf 16443662547) (lf 8707664936990316838954) (lf 16443662547) (lf 16443662547)) (lf 3375473))) (node (node (node (lf 11208351879) (lf 95668450738216) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 109956800512040) (lf 16040452263) (lf 16040452263)) (node (lf 53332555817045) (lf 8560280116893024223240) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852565098911132447113276) (lf 129757136912476) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1224996691971768328) (lf 981891933230809140) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407855638) (lf 1135026961187029036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929278100447367282850) (lf 9003056020057410568204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065)) (node (node (lf 14698127515) (lf 1135030262339436640) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 8855446071655795523656) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 11006345252) (lf 8389533805) (lf 8389533805)) (lf 3424585)) (node (node (lf 1026919682161262724) (lf 1116978477548273692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16175079569) (lf 14966997074) (lf 16175079569) (lf 16175079569)) (node (lf 139104664461493) (lf 828760191998033970) (lf 139104664461493) (lf 139104664461493)) (lf 3506553))) (node (node (node (lf 900799099506311300) (lf 95668450738220) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133602945179827) (lf 1117012562409111592) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369941) (lf 90169349013516) (lf 8389369941) (lf 8389369941)) (lf 1007727)) (node (node (lf 12013723795) (lf 1080971125167358006) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 1116988373153251374) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047274535) (lf 7305712375291212873748) (lf 7047274535) (lf 7047274535)) (lf 3195173)) (node (node (lf 85837127663780156267462668) (lf 1008885487810969616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489704943750) (lf 1135039055815114836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 9003056033251550101540) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 22542605918217) (lf 981870486714220572) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 6124985639985762959368) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 9003056040948131495986) (lf 16577880247) (lf 16577880247)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 1008895936393117712) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 119852807585832) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16577650887) (lf 91268592222216) (lf 16577650887) (lf 16577650887)) (node (lf 16712114361) (lf 13556596796) (lf 16712114361) (lf 16712114361))) (node (node (lf 86321394720907) (lf 136347495268387) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638464533) (lf 1135006070465789996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827031) (lf 9002776796880513089548) (lf 1827031) (lf 1827031)) (lf 17249050873)) (node (node (lf 3691175955) (lf 1117002671837872200) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109979) (lf 1116991671688134708) (lf 138001260109979) (lf 138001260109979)) (node (lf 108807456308923179341512744) (lf 9003056024455457079316) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440943)) (node (node (lf 1826971) (lf 8855337954478412857360) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 1062972117538930708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177961) (lf 1098969576328626214) (lf 16175177961) (lf 16175177961)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 878304192388087836) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 1116991671687872552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510733439179) (lf 9002839845076273135624) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 129755660517446) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 1080959579020197934) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 1135017065582231596) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990885) (lf 111060070252556) (lf 1990885) (lf 1990885)) (lf 3383707)) (node (node (lf 1515669) (lf 981902379597906006) (lf 1515669) (lf 1515669)) (node (lf 68723570745373) (lf 900822185693216826) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943819) (lf 8707628904894762926116) (lf 16040943819) (lf 16040943819)) (lf 3440955)) (node (node (lf 1351717) (lf 1080949679992406044) (lf 1351717) (lf 1351717)) (node (lf 13893165199) (lf 1004418177570586674) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 11408998442) (lf 16846315731) (lf 16846315731)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 100066497314856) (lf 13356032135) (lf 13356032135)) (node (lf 1433745) (lf 1135017065582231592) (lf 1433745) (lf 1433745)) (node (lf 6241869909) (lf 9003056017858387312648) (lf 6241869909) (lf 6241869909)) (node (lf 141304224719069) (lf 134156257230956) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731940489) (lf 1080971125033140276) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 1117024657037197356) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258149) (lf 6789140490831622602772) (lf 7047258149) (lf 7047258149)) (lf 3277077)) (node (node (lf 14698111115) (lf 1135039060579942512) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 9298239987019668127816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110016824881924623630630956) (lf 1098968476816998436) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391821)) (node (node (lf 30239724199943) (lf 8043591149838238384156) (lf 30239724199943) (lf 30239724199943)) (node (lf 131956429406352) (lf 16376389748) (lf 131956429406352) (lf 131956429406352)) (node (lf 1117027414004498612) (lf 891810587452342322) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3375485))) (node (node (node (lf 9597722763) (lf 100066497314860) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 1117024657037197352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 139103322218715) (lf 8707601870102859120652) (lf 139103322218715) (lf 139103322218715)) (lf 2105591)) (node (node (lf 14161436819) (lf 927848738104918074) (lf 14161436819) (lf 14161436819)) (node (lf 12416639157) (lf 9150404814656219037748) (lf 12416639157) (lf 12416639157)) (node (lf 15638257863) (lf 101165002326036) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 121506572230797) (lf 810727101253910544) (lf 121506572230797) (lf 121506572230797)) (node (lf 180326886875144) (lf 9298167939321234718810) (lf 180326886875144) (lf 180326886875144)) (node (lf 16175194287) (lf 8560054953404329705510) (lf 16175194287) (lf 16175194287)) (lf 3408215)) (node (node (lf 57727112241161) (lf 8265105201110486532124) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089988771729391762) (lf 8117233999950018412552) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9150697582724241866934) (lf 1062950674377441336) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 89619861667856))))) (node (node (node (node (node (lf 155659) (lf 810737552788455440) (lf 155659) (lf 155659)) (node (lf 10920940896786378440740) (lf 9298167905236374257692) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 64327135158293) (lf 6789140484234552836104) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 120958627840056) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624270987) (lf 109964249595948) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 1008901980485435436) (lf 31339638579221) (lf 31339638579221)) (node (lf 123160135155868) (lf 747674507984289804) (lf 123160135155868) (lf 123160135155868)) (lf 2056415)) (node (node (lf 10182981059645083369476) (lf 1080966176089964602) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 900818887158333492) (lf 16711622837) (lf 16711622837)) (node (lf 16577781927) (lf 1098959680723976212) (lf 16577781927) (lf 16577781927)) (lf 3522857)) (node (node (lf 120956816408716) (lf 1008885487811002384) (lf 120956816408716) (lf 120956816408716)) (node (lf 1646729) (lf 14966390792) (lf 1646729) (lf 1646729)) (node (lf 8855513644349823500462) (lf 8560090982201348735014) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 1134996725959720976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 810743593928343592) (lf 33538124898341) (lf 33538124898341)) (node (lf 1843415) (lf 765686707470549000) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 16375513148) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771571798154) (lf 878300895061114926) (lf 85771571798154) (lf 85771571798154)) (node (lf 64325524299797) (lf 1116992771199516716) (lf 64325524299797) (lf 64325524299797)) (node (lf 12987084341976450695200) (lf 8707664920497642422284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105585)) (node (node (lf 1499287) (lf 981897981551394894) (lf 1499287) (lf 1499287)) (node (lf 137451504222362) (lf 9150566944242804670516) (lf 137451504222362) (lf 137451504222362)) (node (lf 1080992019110461640) (lf 91270471270436) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3277107)) (node (node (lf 6509830173) (lf 9150593946049359642640) (lf 6509830173) (lf 6509830173)) (node (lf 182526178721866) (lf 14966620196) (lf 182526178721866) (lf 182526178721866)) (node (lf 2105585) (lf 129753513033766) (lf 2105585) (lf 2105585)) (lf 3342691))) (node (node (node (lf 2617319431) (lf 1080953531236483100) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 1135007169977434152) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 138003407790235) (lf 1098953083654209544) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 129755928952906) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 1135014320159031342) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098977826827436180) (lf 136347495596076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 1946378251) (lf 1008926176385433690) (lf 1946378251) (lf 1946378251)) (node (lf 2105529) (lf 9298276008120105762874) (lf 2105529) (lf 2105529)) (node (lf 1941613) (lf 9002812838871671652388) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 819740897712635932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893181585) (lf 1826876) (lf 13893181585) (lf 13893181585)) (node (lf 68727597867061) (lf 108863060230186) (lf 68727597867061) (lf 68727597867061)) (lf 3309941))) (node (node (node (lf 40134926016521) (lf 117658683621416) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 136347495596072) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 8117234002149041668108) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910172) (lf 9003056064037875679324) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3422724115) (lf 107214598209590) (lf 3422724115) (lf 3422724115)) (node (lf 828762948696850582) (lf 9150395804158429397038) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16443580645) (lf 6567788569145960087572) (lf 16443580645) (lf 16443580645)) (lf 3490077)) (node (node (lf 51129237020685) (lf 702640712344371216) (lf 51129237020685) (lf 51129237020685)) (node (lf 113812943986823) (lf 1008923970718318676) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957302051044) (lf 127554355527716) (lf 131957302051044) (lf 131957302051044)) (lf 3359055)) (node (node (lf 100617059360903) (lf 8264961085922410414108) (lf 100617059360903) (lf 100617059360903)) (node (lf 63227757764691) (lf 6789032397843495747592) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147447) (lf 111062620389426) (lf 8121147447) (lf 8121147447)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 837759150552727568) (lf 1138821) (lf 1138821)) (node (lf 25841543503883) (lf 98959536521256) (lf 25841543503883) (lf 25841543503883)) (node (lf 1531287651155091476) (lf 8560027915313891016712) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16712130805) (lf 8560280143281303289912) (lf 16712130805) (lf 16712130805))) (node (node (lf 7453250302387237781643) (lf 117660831105068) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 927840484519739436) (lf 64325524299827) (lf 64325524299827)) (node (lf 138553499295900) (lf 6789167508031340363788) (lf 138553499295900) (lf 138553499295900)) (lf 1153058960071049438)) (node (node (lf 12147925139) (lf 1135009371618508858) (lf 12147925139) (lf 12147925139)) (node (lf 33539064487979) (lf 9298059832039456702516) (lf 33539064487979) (lf 33539064487979)) (node (lf 62129454243881) (lf 120956211920916) (lf 62129454243881) (lf 62129454243881)) (lf 3309867)) (node (node (lf 270351) (lf 783705505637187600) (lf 270351) (lf 270351)) (node (lf 5302214667) (lf 14966423564) (lf 5302214667) (lf 5302214667)) (node (lf 1657386792662171752) (lf 101166210285606) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 837768490630152232) (lf 59927477723179) (lf 59927477723179)) (node (lf 2040033) (lf 97865662087176) (lf 2040033) (lf 2040033)) (node (lf 16980599019) (lf 1098999263142838332) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973575) (lf 878304193596047406) (lf 1140973575) (lf 1140973575)) (node (lf 101716973740197) (lf 1008908577555300396) (lf 101716973740197) (lf 101716973740197)) (node (lf 17248821469) (lf 8707691942095406694412) (lf 17248821469) (lf 17248821469)) (lf 3195139)) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 9150666023434607001652) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315742795) (lf 9002758795676143108132) (lf 7315742795) (lf 7315742795)) (lf 3359031)) (node (node (lf 319523) (lf 85764860084252) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 122606955495466) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 9003056034351061729318) (lf 7718199347) (lf 7718199347)) (lf 3178861))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 1116994970222805032) (lf 11745452175) (lf 11745452175)) (node (lf 9224371956933029609626) (lf 127552476479496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 129756465823826) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1224988445433233416) (lf 107214463991860) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 1135024762163740716) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925283) (lf 8707854071681992327180) (lf 1925283) (lf 1925283)) (lf 3408145)) (node (node (lf 10537361555) (lf 1080987066810892384) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 1135017065582329928) (lf 614467) (lf 614467)) (node (lf 7315742765) (lf 8560118002699601379364) (lf 7315742765) (lf 7315742765)) (lf 3293511)) (node (node (lf 98967120789636) (lf 963856087935975452) (lf 98967120789636) (lf 98967120789636)) (node (lf 16175079625) (lf 134155384815676) (lf 16175079625) (lf 16175079625)) (node (lf 112434676557187077582389300) (lf 8707755008982864412714) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3424633))) (node (node (node (lf 9740205152083120300038) (lf 131952334995496) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 92487031301390908245950482) (lf 1135024762163740712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389402717) (lf 6272631652368769122316) (lf 8389402717) (lf 8389402717)) (lf 1056887)) (node (node (lf 10403094675) (lf 1008906383028650038) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 981880382318870574) (lf 1515577) (lf 1515577)) (node (lf 16443547813) (lf 6789203541226405904404) (lf 16443547813) (lf 16443547813)) (lf 3490079)) (node (node (lf 85837127537679366701088780) (lf 810727101253877776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7896134315035445444742) (lf 1080987063388209236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 8560280132286187012132) (lf 1957999) (lf 1957999)) (lf 3490127)) (node (node (lf 1035927981061849222) (lf 8855337961075482624028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026183699) (lf 8559919828922833928200) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130791) (lf 129754318340146) (lf 16712130791) (lf 16712130791)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 107212048072720) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 113254932512808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248573974) (lf 6567788562548890320904) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283577) (lf 9003056044246666379320) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3020038157) (lf 123158389325868) (lf 3020038157) (lf 3020038157)) (node (lf 33538930286629) (lf 1008905279020367916) (lf 33538930286629) (lf 33538930286629)) (node (lf 778319) (lf 8117333081340843999244) (lf 778319) (lf 778319)) (lf 8658034801)) (node (node (lf 12147925125) (lf 981894683016511560) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558541550600218) (lf 981883680853753908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 62129453998121) (lf 8560280123490093989908) (lf 62129453998121) (lf 62129453998121)) (lf 3506477)) (node (node (lf 86441664369572614215221262) (lf 8855247882485865283600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 122605479100436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 11140562982) (lf 16175194349) (lf 16175194349)) (lf 3473761))) (node (node (node (lf 9463472261) (lf 819744752848519196) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 981883680853491752) (lf 59926403915789) (lf 59926403915789)) (node (lf 67626072694859) (lf 8117396129536604045320) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 111063962566726) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956875) (lf 963877534318641198) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573477) (lf 1008916274136809516) (lf 134702322573477) (lf 134702322573477)) (node (lf 106994141370981130044981282) (lf 1062926485121630220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 1515671) (lf 131954482479188) (lf 1515671) (lf 1515671)) (node (lf 33538661785629) (lf 1080963973643927606) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846266603) (lf 7305676355290286866468) (lf 16846266603) (lf 16846266603)) (lf 3522871)) (node (node (lf 1368227) (lf 85767544438812) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 11945893938) (lf 16040714443) (lf 16040714443)) (node (lf 16443662515) (lf 828755793951522858) (lf 16443662515) (lf 16443662515)) (lf 3408241))) (node (node (node (lf 13355835527) (lf 107214061027368) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 1008916274136809512) (lf 16040452239) (lf 16040452239)) (node (lf 6510321755) (lf 8707854069482969071624) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792886373586534460) (lf 134155183489116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731956877) (lf 1008905283517022260) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 1080987063388209196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 9003074034455920082956) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 12550627475) (lf 1135030264486920288) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 9150593976835685220424) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 990882084149493796) (lf 68727060930605) (lf 68727060930605)) (lf 3457353)) (node (node (lf 1026919682161262724) (lf 1134992876326191132) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131956429406408) (lf 14967079004) (lf 131956429406408) (lf 131956429406408)) (node (lf 1135043461982863588) (lf 101167015591986) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539321))) (node (node (node (lf 1138699) (lf 107214061027372) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 1080987063388209192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241820701) (lf 7305649320498383061004) (lf 6241820701) (lf 6241820701)) (lf 974959)) (node (node (lf 14161207443) (lf 1116992774085738550) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 1135002771931168814) (lf 66524279119913) (lf 66524279119913)) (node (lf 6912794663) (lf 8560090972305744085012) (lf 6912794663) (lf 6912794663)) (lf 3227941)) (node (node (lf 85837127663781805736230924) (lf 1080943082922639376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1646665) (lf 8855446079352376918102) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 9003074047650059616292) (lf 7449731119) (lf 7449731119)) (lf 3391829)) (node (node (lf 57727112241189) (lf 1008892084881096732) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361344659) (lf 6567707497755597504520) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 12348522552) (lf 16577781975) (lf 16577781975)) (lf 10939293736)))) (node (node (node (node (lf 1204363) (lf 1008913528579162128) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422562) (lf 123151745122344) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430036119) (lf 8117315064743311228936) (lf 14430036119) (lf 14430036119)) (node (lf 17249018089) (lf 14093533244) (lf 17249018089) (lf 17249018089))) (node (node (lf 86321394720901) (lf 136350381572140) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864357) (lf 900819985864507436) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827023) (lf 801717703512834060) (lf 1827023) (lf 1827023)) (lf 17249050865)) (node (node (lf 3691175943) (lf 1135017068199903304) (lf 3691175943) (lf 3691175943)) (node (lf 138001260044443) (lf 1135006070466052148) (lf 138001260044443) (lf 138001260044443)) (node (lf 108807751456828358694338600) (lf 6272640672762163413028) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457327)) (node (node (lf 1237135) (lf 9150485859658302554128) (lf 1237135) (lf 1237135)) (node (lf 7315628107) (lf 1099000914557960212) (lf 7315628107) (lf 7315628107)) (node (lf 16175177961) (lf 111061815083046) (lf 16175177961) (lf 16175177961)) (lf 3162467))) (node (node (node (lf 11074117765) (lf 107212853379100) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856010252) (lf 1135006070465789992) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121510733439131) (lf 9127297032) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 134153707094086) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 13892706443) (lf 13892706443)) (node (lf 134702322458773) (lf 1008919572671741996) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876163) (lf 115458116829196) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 1515657) (lf 1008923977362178134) (lf 1515657) (lf 1515657)) (node (lf 95509714816837451367415836) (lf 8855337977568157040698) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040943787) (lf 6789203550022498926628) (lf 16040943787) (lf 16040943787)) (lf 3506491)) (node (node (lf 29140078370853) (lf 1116978477548240924) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040714383) (lf 1099000916571226162) (lf 16040714383) (lf 16040714383)) (node (lf 16846315699) (lf 990885382684377130) (lf 16846315699) (lf 16846315699)) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 102265520603176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1974447) (lf 113255335444520) (lf 1974447) (lf 1974447)) (node (lf 68725718605909) (lf 6051198665889813790732) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527069) (lf 7748542346939895201862) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9731940489) (lf 1135006073083625524) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669491) (lf 1135039055815114796) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 738671706776043540) (lf 7852630117) (lf 7852630117)) (lf 3293461)) (node (node (lf 14698373275) (lf 1135043458626453624) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 9298276015816687157320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091627) (lf 108862657576996) (lf 139104396091627) (lf 139104396091627)) (lf 3440973)) (node (node (lf 56628540203047) (lf 8264952078723155656732) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080987069697294480) (lf 5460866824533992112136) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1135041812513980596) (lf 1044932977064640562) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3391869))) (node (node (node (lf 10403029131) (lf 107214597963820) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 1135039055815114792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890977949) (lf 9002749775282748817420) (lf 123709890977949) (lf 123709890977949)) (lf 2105583)) (node (node (lf 1220629) (lf 107214866645050) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 837768492375031860) (lf 1515703) (lf 1515703)) (node (lf 15638257831) (lf 9002839851673342902292) (lf 15638257831) (lf 15638257831)) (lf 3162407)) (node (node (lf 121506572181645) (lf 819734300642869264) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646791) (lf 9150666047623862812768) (lf 1646791) (lf 1646791)) (node (lf 16040943791) (lf 8707628905994274553894) (lf 16040943791) (lf 16040943791)) (lf 3424599)) (node (node (lf 31338833158153) (lf 8265123215508996046876) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089990970752647314) (lf 8559955857719852957704) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 1098979471933276216) (lf 2039929) (lf 2039929)) (lf 107212047712272))))))
set_option maxRecDepth 524288 in
private def p23785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd441fa4f358922129a251c4910945129624884a49e5b06e47964e9f89363a7a786c3571e193cce182834883af06d40eb41cf836a073a773c1a9095114ce2998ee69db70d5476d4edd86aa3b72200c5c108013b1e1aa8ec6806713840194ea983763aa231dc3410c753a760da8e9c9cef120473b4e8980823a220e8c1b503a10f0624f83c0843b06e410e42218372088210fc1b9043d112624d8448873b0d541ce439786aa0e5a1cac35507290ac60dd82b087f30d5c1fc41ef836e07ba0f5c1b703d507c60db81f0844706e41114277837609da13dc1bb04f50fee1ab83fa83d306dc0f4437386a60dca210c49d084109fe0dd827e84f306ec13c427d837609f2112c1b904490dd61a9837486e30d4c1b8436d86a60db21b7c35306dd0e661aa839887370d541cd43ff86ae0ffa228c49b08a1113624d844c8897126c225444f8936113a738c3551ce103061a980c09e6313b47614f0986ae3c22779c1b91de50afe27782be9d7f06ec75f41ed8a1207b2797c4c50bb11c163e887048f031e6c3c047318fa21cc26d4c153030107560f481eb001a12e40ea4ceb99d636a2796c24f010a08823e3c6df0f8d3a7e0ae8e9e84b31a3c12c81a2818301742848374817b030405e80269e57005425f81d29e53131c00e8ed49b43049c17443fd86ae0ff2675cda1080e33aa793c4071c953c962038e4c816f057405b81a29e471a6424a8f2107ca1e143c387ed0fc21e443be84a7031a10523cec69908da2fe40b8c1a70f3a05c4374c7450dd13c860a6862b07ca10e278fc633064512ae24884aa9e3b127424c843285cf049c1734f1b89221a64253860317fb1e543e7c7d10f9d2fe624881a708da129a5f6cc4317de05945ff4bdf97f22fb40b4816b17bd2fb65fe816517d9310627f852497f32fe45f4816718813c6627681d287fb170407e83fc9e2f06640a047a78a6201e425b82170f4e1c463a187109e2b306c5fa816517c53c4e0d081409e230504787c19903093c3607983fe9e1709fc013821b02b60c9a784c49b093a0fe2783c5070a061a3a137c1b304dd3c1631983249e071a8c1a44f0186ae0ff277fc4f300923bf628f8efb80da1eb63d686c58f1e1b1277cc12705d51d6e0db84ff03d51c6e3ad871a9def02c41254ef58c660c9a779c545011a088a778c6910b8e19422bfc5830afe1352777c1b100f20862776ccc1198a0e7c65e4eeb87423952774c5b30b6e0c8a773c1b100f60862752c0e9006a0aa42038ea51d42041a36fc78f0dbd073e01f81ce83af00fc0eb463f8986131431f46bb8a121aea385c10102e11c0635483488dd71a8c33346d383521a6c2488575068a02c418687910f2e1fb43de86eb0e361fac36987bb1dca092c06880d30b22164c10584f5008e01e4015853109b20864387870b0f1e1f2435b87a30e02002c25b81e5023a17a40cb86790286188c1934ee58aea0d1405882489dc71f7c3f087b69dc315d42ab85908953124434d84a8857f06d415f8ee09d7b137c0178ebc8e471f6439142bb836a0aec770c04103a93b7e76f84e309c2397276fcd6909be35aa200c0fd08010b561a182d483db06dc02e825503d93b7604183969db705540a883969db31fb438d416f892212a40b78ed78f261b863f086e08c5b1d6c3b340ab8c5e18b426a40a7814e003c0554ed5836e07b235dc1b70d753b4e273861b0a493b460c980d09d9f18c424086669d9b052c21d4ecb8aea164a764c57503b6092a763c08307351e663cd87989d8b13a4761c03f03a518ee315814d062915e631d85790d1d3b0624d863d0d1d3afe2e080fd04f517be2d884d50bde17723edc06b0d831bd43ed86c09d7b06b4152823503953aee024806c9d7303840524eb78406071a019c1ad006608dc0e54eb5806e037c05247b18f921ec2759c58904c93ac632385d09d5f17ec09882e89d5b038c03a4eab802e003c03a4ea98b7e18f413e4ea7880e03a40844ea589c60aa40e54ea382123a8637c86dd8f661b7274fc63108993a7627481d09d3702040504e9986aa151404683989d2f020412682209d2b03bc07681a28cd7127c2c283c08cd319a433d866a9ce706ec15c8e729d2735941cf8d609d2313a42778e5a8e071c0c3a7c78f0e9d3a3e1cf8e529d1b19e42c987eb0eb71fb43da47478fb21d6a356c6ad0e8d3a2e37287618f7a1d82384c7d90e111eae1178d548eeb04a40d146b58d6a1dd2358c6b10f551c9e35a87268e931ac43a44e89836a0aec0e74e8789d2074a742c4e909da3962741c1b5039d3a0634b860683a706d40e946ff8fb21bfa392c7251cff1f243854e7d836a075a73dc0d50adb1e5c2b4c7bd0da504b62b684bb0ad104ae096812b004d39e60928123004d39de3188155089939d605880d28d7b156c04b83aa8d7701740f745e18aea1a6c24980b1035212a43c887970d7a1aec3c286d30f7610ec06883a30b210ac615880f104f5176e2f084bd0bb539ce07885b704f539c60a881550735380e70183a31c15173626d86010b9939be70982a51a99071e0d681c69a8f351c7378e731aba0a146f14d479ce20a6c14182971a8d39ce144829f1a8139be7378e719ce20a3c1528d3e9ce3354c1458dd89cdf35246ea82931bfd39b6340805500b2068a735c03d0231317e7358e6d005600bc62f4e6d9cd62fcc0198bde9cd700b4018803517c1) (q (ReplayFast.packedGroup 6 0x15d4316c5590b210d964cc83650c5a169c2cd83cf07922c3458a80b30f3628f454d86cd00ce025c067479b8ece3b6412f8ae70aee3d14760824a8c5b1e6c1b28999165e3e540c78701147a18b4216813d161a0624033851701220df406787598dae1d62316c36513323e5451e818f165e1e6c23f8483164e2ccc34985550c5a2c541e18b0d00ce145c2c78f970f713e56597836513323e540598b1507862c3454d8a3d012e15647c84f9586ca2cbc4cc8a3d1f2a0f0c586851700ce034c3688f978eaa0df27cac3651f2710b41ed4f918a2e019c2c787c101a93e3e0d182e504b518b62b9838d0c591bb62b486ec9e870f94725462d8b2218b41d847698f0e1da258ec7b50b210d963cd899916560d942d385a31536025c58e8f43035202c406886cd0ad23b643cb8f350ce21a541248b33041608345828f8d82a63bd258ec46f08ae2ccc7678b2686cb2cac1ee83e104ca03142c28a9b165e2c742ac8999012e1a6c0d48ee70f2a1e4c3cb877f0eba15a43dd83ab01a216441c581950cee0f041ac8365082e2c8a775c57501621e443cb8ed90ad21eec7728eeb01a117860a6862b0bc13e2e33e86830ccd3e263508f878c66199a2f9c5f30d1d3e161c68f5d8aee0ec22ddc5bb0d1d3d162bb82489dd708c42c84ed1808239f274bced1030d1e6e4cc89e31d2e3bac2d3859b079e0f245868b150f363d0e12f8ae68f37069404a80b301a21b343b38ed90aee1e6c1248ec187660ec41ad838d16463b045934f378c6211f43334ec1947a2a6c0ed820d15fa2c142fd8ec09dd7278c7a18b2f1f0a2ccc74b899913c602540d28a3d1536029c2ac8f45160a3cdc58683c31dd62c54366857301661d9c7ae4f37834a145c033858f0f823cda7a2c3311e8a32ca7c2cb2f0aaa19044cc89e3012a2a6c053812d067a32da7c1c0b10aea1fd274bc99913c6025459584711d2e2cbc2d3859b034a097c5738a3d153602c406886cd0ad23b643cb87f11e6a2ccc33882490f36082c10681db160a2bf43198ef50646067478182df0d1d3a5e0d2809508e23b9c3cb856901a206543c986e11d4a1eec3ca87311d2e1a6c51e8a9b0ab20cf42c8858f166619dc0fe82051e060b5c17f8afc9ec706943f883351ec53e0605880d09eff1e5c3dd85690f223b6405885751d961e6c0fe80d29efb14ec10f4775893a1dd27bdc7570f2d3de6089810d004d0c5e10683169eef1dfc20b4f4787a20f2c5868f4716293d067a085909ebb18cc1d8838b071a2c9c23e8f5c9eeb15b42554f739db21b327b8c19f02813dbe315838d08753db617781409ed702d41d94f698f8203427b3c63d08a13cee0d380931dce3cec3cb81930ad203427b2c5ed0242105a7b1c14908e6069c3c986e1012a05ca7b0c4bd04f53d7e01e80a29ebb057c22747e98dd21fa2790c1731e4203427adc14d08753d660288ed49eaf3c2c79a44ed89da07427aac155089d3d4e2b983b09e9f14241b94f3b834e3d3a2cac6270fa215d410687b51db21cec79d82488b1f1654338858e9ea3194c33a8590963b11a458e4f4f9dce3b5c0b94f4d89ce14a27a5c14902e53d260b98ed71e693d1e2b9835b07653d160d2847d164e02540a581730dca15a47758b0d00ce0352775c3c31dd603427a1c47716393d0679184aa9e7f04d40d14f3d86b60dea79dc193062d3ce602780748873052c31283e508713cde04a80d49e471e643df4f218ad21b92785c6531dff1f143c94ef78ada034a775c0b316293b8602084e91cf93b460aa8b269cf706a404b8e7b1e69013e026804f03453b3635b86ee8e331c643f44ea59da205ca74bce7b1dcd1fd606885910f831b5c3e0476f8c4a1dba3f9c03b1d051fc634a84731e691fbe07e85c104f91fb6006801902311f860dd8f0a8f4f06c43d345e188ae17823efc5e51e451f661bc8efe82df069c0b744a78d32129a3e8c6931dc102de24d80b68f93124c79047bd87463baa3cdc3451ded1e3e0d68ea48edf124c766474583723a5a124c345049108660d88218842f06c410b4391869e0e421b0c34d06c10b5e1a182d683cb06bc0f241e3835e078a0f0c1af03c1092e1a2824a85b30d0c16c42d386860b4a168c34305a1091e1a28246839306b40e441cb835a072a138c1b304e10fce1a883f286bb0d341ae435f869a0d7a1b1c34d06c50fc61a883f08877124c21d43b1892e0ec235cc7450d711cde3a287368e331d1438c47078e8a1c1a36bc7450dad065e3cd81968dcf1e6c37347638f361d8a3a1c79b0edd1b563cd86d480171d0c00546fd8e861bf2363c7430d8d1ade3c786b68f771ef43dd476d8f7a1db23abc7bd0ead1c7e3de871e8e2b1ef438a47798fa21de23bfc7d10efd1d563e887548f8b1f843ef47878fc21e1a3bbc7e10eed1d763f0875c8e531f8439447138fc21c4a3d0c7ed0f411e163f687848ecf1fb43b3473b8fda1cea397c7ed0e5d1ece3d987c48e731ecc39c46cb8f921b2a378c7d90de11aae3ec86aa8ee71f643b946798fe219e23f5c7f50cf11e963f786788f471fcc33c47a18fd619e225bc7a3096d1e7e3d084b68de31e7c25b46ef8f4a12da0cbc6ef032d1bb637681968d731bc40cb400b8d72002a35bc6b700151ace359800a8d5f1abc00546ab8d56002a18ac34106290c5e1a083168873124c21c4415892a105220bc495082d0ece24b83b287eb) (ReplayFast.packedGroup 6 0x2e2422d8f311739116e2a3909b08b53a6e07083dc9737116c5c48b9382fe424a5c4c0f3171d1b260d884d92019116e364845a8f5f03c415a8f611da11b2674490a68cc303c415a827d097a39f222dcb9b0d922e743d78b9f0c8a1a1c340866101e62e2401f8b9b173a03cc5c4819d030a2e5c22d822f17262ec60708e9a88b7126424d845b13ad1ebe0798b890de300fc7fd46c981e63c647988b8881e742648418b9917b22f6c84c90bd01e6136484b84990936127c5d890af17aa06c403c82310a620d4437886c90f5e04ec2428487170e19040b1802b0aba42a404d50bd874a2f5a777c5c916e92b5639482ac8de314c438486f11dde16bc2d5830d177642845ee445b95b6116c56a50bb89ea011c0fe81e29d6f137475b50b581920ddc1ec5099a16a426285cc53b04453c660208f18a15b0a9485650b781c60f6285ac13d214f1a041a45099a132429a859c0b3216306a47bacf7501a542be24e849f09ea13cc060cbad01822f42856c293176942ae07183dea15303242c483dca14f429c5eb50a38d36428c25250a787422f4a852c13f1785428e79185908d73032c35c50a18b6e03c415c827c9d4f012c27b835e8f8f16ac3e38ea6a13f2ff4305509d8976088a84dc6870d02126424d86630909426604890898932067424d9088a12f126c24f808d0a8a0e7284ac5b704f9424e24c849b090d424624c849b0909421e24e849b210d1f1e3e385d09e8b02d47a2508f834e3cd4846cf230b2503ce24e849b01e5422e2da8f08a113060424340f381e60fea843c3570801421601d8f18a107126c24f90818a720e524fdc9fb08b227d283fc63d02be0c9a7a7c05d1e9d41f6248846b0b8a129c83dcbfd0c0d402e07b8f00985b08a46164ea384663a8a1f8d00b07e141e615381651d4d41de3188448a0eb14ec2b35073898a07ba751c2a302ca3a8c0e550718a720e62837c22109863b52836c545073541ae1f086410b121572834c2351971419e25683d6a0cb04dc0d15063890a05542475061890a123c82fc15508a14176279837900920d7a777c53104623bba82dc2db03dd416631986629f4f13d47d3505789e60de428f505585b609ea829c4ad09093f16045808d064d1c9e2fd8fc48e1b005c1cc44b5806a0c3c07382190e1a1c2439386f304e212d40e54fb185723ec2828c01f0149413e07080a68dc71f3c371504d89d6177a825c077044941260038270a08f0e1429450458df6410e36f8102a08318742ee503f8c3a176a81ec4bb0996175a81dc6ab0db140e62cf8566a06f005c0525035898a12f429450338022007c051459d8b3a14aa758c4070b563ac2818c0df00e940be07080a2a05b13cc28e502b8b6a3c02814c4cb0449409e0bf80a2a04b1d3c37750238986158a810c4eb0bae132c2b1501f8b12147280dc0492035407601a81ff1fbd406e1018fdea033132c2ec5017895a0f82360c37900921b0280ac04920271afc03650118a8a0234112500f8d82071a806c5310de1402e35a874c8d831b0403650098a723b1a803c0170145401608a8486a0070ed474c5001895a123a7ffc0fd0b8209fa7fec7b10ab93fee27781d29ff316dc13c4e6b82fe39aa7fbc65f0bb53fd6040821c86c30de4279804906c13fce13c82771fe312f47f7c0111cf93fb62b68fd49fd700ec7f4c4ef1cf93f9e02881e89fcb15d42c84e6387ca0e3422e8e628b7716fc2dd4fe3895a0f627f0c095034a05ca7aec0b51eb93f7e03686c103913f760af863d08993e7634a8f9c9fb705247ecc62706293f5e34a84591e6926660d489989fab06a42554fd38bda048416b4fd188e629a27e7c7950f2e1f3c3dd860b0cee162a7e6c5730b213f2e33a858a9f933bcc0dc84510112056411184cd004d3f1e2ab86569f8b04c42104fc38bca181a7e0ceed0f7a390a07bc0fb01ee068a7dfc5590aaa2b827dec46f08e211a44fd4fbb860a05027dcc15303453e560908f949da30ad47684fb781023ed629d82209f67054c7824fb18b6e17727d7c14b08c21c2a58ec19b1e5a0c9a296c7a1163914ae29584b90a593a960d286d50dce3a927d6c095034a1fc63f88fab8ada034239ac1210bda065c39a82d48ddb1bb40684fa9806e02827d2cfa502b209da7d3c04703c93e9675f8fa504f13dfe0d387f08ca7189432946d39efe1b4a7d2c5bf08993aa63418ea905d13e8e3b687969f4309a431d4f9f81e209da7cecf351f373bfc3284f578d2a3d5a7ccc35706aa112a7cbc15303093e562f682d49a33172c0808d189eef1a4c0d285571e8f024c3fa476b9eee1daa597c7e902e52cae373873e964f31146cd81f51ab52c8e25d84cb0bb92c5627781d0961b3a0c0e8800f09760882582c77f0f2918be317822295fb082c1934ae789ce177254dc56d1f0128f63c3879293c70bfc3804999816603423cdc12908410d961b2826306ca1e6c1e58b1507a22c3424c8b2f04ba036c5738a3d15360d1405a85170ab2163c3df87b50e863b647a38f851d923d145918b2715fa08340988b0502be068a3cdcb2f16561a6c1b2879b034e278c070825d13322b9c54d85750ab23b062c887bf0f32128a74bc71b0b211e6e597879b16552cce0a78151004d1e6e34d83650f36278c070825d15ce2a6c2ba85590b221efc3cc8f351333114c22b8e968f371a6c2388f350f2e1eec12e8ae71536))) (q (ReplayFast.packedGroup 6 0x18ec5958faea1af1a6487346c18d32435c360515584f6134473c408f8332067c0478e78a2a714f41db8394862b42dc0c883149ddb06a48a947bd9dda3f043de83a51c8d454e04a84711e911cce3f7872683cb012c0f2471f8e3e1cca24bc45d092d375667d8dd5052235228a8c7c50c9903360668f34a29f1a642f2909e81fb03f41ff50ed822a0502174c27305d20c927bdc1a921d937ce1b5805e86cf0d9c02f4d179a2e35bc1488df286f73dec1bd514d8b6e09ea05cc0b900bd2ce62f285e7167114fe29f8224a29714041b645878972161a6ecc28d1bb145266ff8cfb052a37528a3c5c51cad45162568e528b0f12ec2c351438a7a0e628a0c07f00fa068a89fc00d001e031a89ec2691f2944ee04481a285d30664174513983524392869d0d30c111fa604c87e8a26f11c40b75135910e221426a427585fa09d2893c4c50996161a24bc4971ede18ac89351339f620ba2447c35706a61c9c447513182b60882778c691034e3bc2385c149065a1c2a897c15304e60c92896c53f1fbd44ae5fe86089de30cec23985c71de23cd2894c6850cfe198a893c7870f49449634885c50c0d448e00a8023015131ae2e48101012a31aa890c89f1142135244bc895112e1352337c17d015109d613a8da08c1b144c28c8a208c1318343378608a23f1794305511d82aa0ffa88cc6952231446e06381a2a0f71a642e4846920f5446623784a2a22f17242e38a689de31e543c987cf0f8a181c3398ef08d871b0c2525115810a08823b4cf6f0ed23e121d9c0b502420eca887d10f15ea444e2e58364a223171c2e28a34a21f171c2e28ae2a21b11d42e58656a203171c88043b386b617b41d9507ba0f6128a885c51906f93d562408f548fd30cdc34885c70ab611ec0ba87e90cad442634c84aaa20f007c00c80c6882b048420a5105866e171c77f417182e23cd2881c69914f91b0e76b86c29ec301241b08f6100d5440632786730c0d1dae34a846b1e690ece3b583b2a1ff11dc6604f4b813211c47a550fd83320bb27a5c1a706623d2a87dc44f0892056478050f9866e05d287bc69b095543d634d84a29abf0de46af50f388de2b22701ce03195543c632586471c253ff60178eb706f201243ed413182620baa7e3cffd0ded03362b680cc8c431cbc16b418b82962cbc32941778c4214aa0bac175031605da3cec1010f393bfe2398f7f1dfe3f1a877c05903dd43b634c909ea1d7057c1944e939d2635a2874c05d1da9438602c90e0a1cf171c83d84aa9ddf171c77750e58bce41f2871c6910b8e181a803c00d200d438617081ee9ef73dec25550df8aaa2a7286ec5e70c0d38f61bc8e3ca1b72a4456485c7158d427e84f84aaa1b3179c30550d797fa12aa86ac1530649434e3e787b88b171eec2c54d619ac20e8c63a50d181020292084d03b0211433e2e585c915c1433607a827aa19700dc05250c99442156c53f426f81ce09ba863c01704411f1e20387c6a017422c80544b5851a12d239ac4950e691e9e11887a69d630a9c758507d8d2241f280ec29d20393f1e3498fc68b2b0ccc2ca4d1988f23462849c1a92125426e26e909aa0f300c483c4f85816a3e127b7c14d1edd10e6230843883ab06d40ea44a78922129a764c3451d91430e11890c29d6f00bc75b4fa783fa3e9a7edc3351fb52e6e07f8b9aa18b1a8c7994e77893639da861c0790a62085a74ac43d073513ee74a811889f313e427d868ea17f16dc15985dca16f179c16a4523898e12fc29150ab8a020dc202bc0570345078e27a81e2a14f127c05d81a2a14b38841cf8e1ca12702c47d58ee6a0e7155c34985909e3316dc2eb4ea38116110c1cd4b9d8102088a36ec4571dcd1b0e0d381728d831a647e1426f8b5a09ba1efc499093e03841ef450d856609ea200c499093e42da083c50d0d822f6c78c8107174e13748458bd5080203a401a86c3171e3a8c5e346c38d822e745ed46c1818241cc0838ba709ba1b0420080350d86071c37d86df006a422c5ea80e90932126c5e382a30212058c0b4848717ad1b065cc813b170e00bc3608eb70d8708d45e341078a1a116c2009073211603045ea80e921862e1c1bc802d21262f0c75d86c30dba041c14c8bc6a127116c37a803f171e03fc0ce8bc7030205944db5073a0e613bc8618b87040a43145e149fb93f627da839d073174e080c8528b86a0e708045d3501b850207425d6c4ef21891bd627790be8d631ac45d082a317691ac6148828d1749146e151829d17811006200851b0a3f0a8c5e3451b880200d426e80c10a362e1c1bc901a8a37100401a84dd027e2f0c10081c90a3617fc5d6451b8dea1ac426e90af0932127c28f851b06ee16248554bad893212741c384328803424c5d38401093a126c5d68bd507f63c240088019098a12f48538e7c8803068424e868b09362eb45ea835708020fec78482e9003241ca849c407174e2f7427790c32126431615e81d0a08313bc15e9040a18713bc85e50c18cc6122285fc2bd1cf9030624e849f018142f601d81d29fd70af47f55031806e40c2854c2db04f6006482d50a785fa07ba84dc2030391426609e8b98a12f05fc243509381fe3c4a806c6ff0d7d3f7e0408220850b3f7c142829717693f7e5e0828b17653d8636387509e3303cc768cb9d171d3a6e0238fde973b126424f85a31d35116e5c486f11736) (q (ReplayFast.packedGroup 6 0x16946f691ff9ffa14aa8fec5b907fd47ee04383b9072d47e6221817b090d47de2d2852aa32f10f41ff45f18502465a181c5f10605221e2f288869f07069404a8f82a38b052419a81728317119c0c54ffd8d4a4712399c7331d5d1e2e25d84cb0bbd1db61018ffc8be703941ff443b893a17ca1d8c38d0c5605347b7843b0f16063c3b683b081ab094c76a40cf819e063c06a47779e6a103c3bb8792a3eb115c1c6843b9e6a28f421d51f386fe0f028f4c6330dd508fe04c855b047d091e2ba81db23d2091a863c1eb03d2130c86351f18d4a0d228f7cf231dcd47b671a82311b890c561978314a3d7168c09651b382aa17ec24081852366061a89dc21d010a44ea8f4c71f05a5479e2ba908d8d36423438d4eeb8d363bac38d5111a22228fa8f2c5390735478e26784c10ad547868e182c2a3bf08e463851dd837a0a4c8edcdf1052234527dfc5590ab62dd25c1cfbf15ba156c5c151d9898612ec29251d7899213042924563899a12fc2b151938372464a8eacb330301474e8bb8dcd1ad208a4662509f895a1ef21d9c5770765188634c851905ea076c86c909f0f96063431051d181063ad26c8c1af1b21473e272859f0ac9438e12f83da862b0bcc13485e70c4e0c543e590e2862b1cbc39d83149f3b11cc0d38f9c9f973f2c32751cd82aa11fc0c2477d8f0e1df22c1c5830d1d3d260d38f48a38313f41b6415d82ba4702597c2b7064919465978650a3970bec38051c782be3d9c1fe91c6a393057c8e3c63d064947161858348a387130426985d6a3730d5427591b8a383056401343f787ee13528dfc19f084146f631884509ecf057c7b351bb8c6a18e426a51b98a7213528dbc5970d1d46d62618566a367020c01e80a4a363058c05351af805601aa816c6f3205946b63a886ad0dfa40b63d48eb70ab240b28d5c57308da423a582d0f7160a105a083c64709be157205ac0b5020d41b601d805100e941462f8868e9b8f0234836405d80ba46aa6afc01120a13386009802101490a4e67082a9052633ca614cdc71b960de46144c0b9816357c6b351ab8a120dc2670cce1052a350a8d4c4c3097614a28d3c5bb04f123868d3893b12be172447051a7a22624e42e388cea227171488945b98b7a16e43474d638806358a8d2c4ff03dd18ee134863aa34716cc2d8868e9f37069419e809302e51896312845f0c993d1e0d28f468b971a5423585cb0c4e3e6c25151a18d4a0c1c1a4430386063be28cfc0411d051c6e34d8fd48703145434b80b11d961c6c76440538702014a8cec6971faa1e543cb87cf0f76180c33b859287ef00841cd4071837e08fa037c3f708a10006038800100dd46268c48a54a3370db48a585058a0a1a3a8cbd117232d4666089810d017a068c0a88f78a32f0d9453385cb150146562898a3aa32706dc12d51919de6096a898c5151bf5092e34b9130820f15dc7ae81070495463e0938140a08b00d482281c8910f144c3054885910a221c013518d8b6e09fa811c4b9204545560dd8123024e45528c5c19b0309014e0298074a313299c2898a648e87069419e80930315042e2a08394820f1d0c3904105820e2f62001c10b00060412847c69b211d461e07480e71bd146168318181091d460e1db8e98a2e329c453d84671375426e23691709d63137c75847df88aa1f7a7b5c5771ed53d56017909a84eb17d413a45fb8c623d52098c5fb026143a628490e8a1570eec8554d31846e34c28add17722b5460655081db150945f64a0894907ca24da8bbd17d22ed45fe29e83949ba335cc6e88cd2a2fb08e4117823518dd45de8bb8c73045632428bbc23722ed45ee6cd8d5b03ee38c25b5c46508e22daa760c407197d36b6636822d1a3d3636119822720e207dc64c4c7598ea089c1198c9297bf2f7c6c6816b0406348a6c6cd9917da45cc0b28ce303ea33b261cc69b1d8130366068c39040607d46d545038a0607aa62dcd8d186607d46a44bef8466326a5f1cbef03f62f8a611cdad18b607ec6114dad840a07e46d651799aa232bc1148dbaa2ef08c411c8d32a2d345a411882371805303e6078dad1ae607d462d4c0f981e30440fb8c22981f080c60751758a32145c5b94c759a6a08b463a50718466089c6404e9f9d3e41c2606cc1f181a07dc62a517398f607d4645517188aa26e26cac1ff03ea36528b7c1f91a5d34ae6958be1045a300a6c8c04b1d9934ae6948229185534a65f181f717dd348e63d81fd18d930e66b781fd1a51306673c8140981f34b40fe8d72980f348c60c8c0f180207ec6034c19983208040f98c209833306461c4d239a4608140fc81ff1a55348e6c88d2303fa353a6c8c20303ea36428b2c22722c930660fb8c18a2db2fec6298407189530ae61581f7182936666cc8c43181207dc60d4d999b3235640fe8d249b3307d41018d98a2d7358c67084071ad51b0e0d386c28f371e6c2194d7d9afa07f41018d1e9afb34ec0fa8d7ca2d32f941158be09ba308a46e84c2d97e230b460847db805e1f6c0e451679ad237341138e2481fb170407e516580f612d28b1c6850cfe199a8b0c20d19253e8e7d18f5ca2bf050409484329e831a6c7a0515d996a08dc6ac515b996e370c1148d5a8d1b1a348acc0f707f5455e009802101513d062ac8f40a263144c2c950e7a1ea3c8e791858e9e0b1a6c7a04b2b9e3e44c4782463b865a) (ReplayFast.packedGroup 6 0x10e451e8f349baf168c2b14db3895a360e1aa8e429ad311f449848e784ba239a6b0c4bf099a159a473c53704be12b44734d4385c607ba691c1a92145341617f8f02985f097c1ee4bb9837e0ce46044bb7860a1c02478cd23040645ca40cc8f10e4e24fa406c80d0e4e20625a8c69909452d265a489530d3625625a4c6970d32254241cc8390e4e21024fac6d501a524c61aa835720ed11fe23f874a91cf1ea41ee47d98aaa16423d4c58506a60d5406283c08f4f0d5c72584071a1d1e7e1a983550af60f023a7c74f09a212fc2eb835306ae1c9c012879f0312395c0c288e102a609fc76182c68f3f134425f85d7022a238472b477186ae3d0a3a7c74b0e9b11a422e89468e93168c7e046b58d6a1d223a5c1551f311d261aa87118b46427a387c47508ba2532381c3531ca631341bc8e388a6f1ae429b46fd86a60d542b785730782248a29bc6ef0b4614da377c3550f7914de25f84cd06aa14da35cc023002a3ae235bc42d00e918861a98355016202cc31046b5804600541ea80a48cd7031433546b3822a0612357c8e70e4e24c2310c9230cd622d2088c14f022206122f9c555214517366b08d688b4f34146ad82a91c69163684d91708a9f122c3de454d877a44fa29bc5670f7914d617f82e68a3b179c31044f3829211c419880991e9112de17f813086f714641bd44b188ae11c423489f4887b11cc0d38f56852711bc2348a6880570a4c015441f8a6a14dc3474413a282446a1fac4bb20310fc62da83fe87df1a8c82c43ed99c60a346a243eb9e320b021f4c5b52371090e1879049043106be63d816719c5021e29d8b9c80d706a4884404b9dc61632019c12721dd00ae8ee8d6a801300cc20f8bbb074a37ac1d18de7001237a421e91fb001703dc21e9159232e106c26586ae801300ac2588ded00660ddc1d28deb0746379c1f18351001237c41218de5009201ac6c1804b1a860afc6799187035e36cc0d880790d66002c73f8751010d06be2a2808d049a3a8c220901080d712c46f682431bca0e946f583a31bce01ac6d98545011a3a647518441075e4044120839280d712c46f681fd035e00cc1218de500560ddc03c806b202a01241a886ad0d560fb41b0424386fe00ca035c04703fa13d41a8802b0d92404a004c03307de16ac2588ded074a37ac1d18de7095a01ac004840719e647e40758db3011a3a6422083af2022090412683931b0503ae02484f306a200ac26c81b100f214c43cf86ef0e921adc1f4836080d701242798351005613641d18de7086a371c6d981b100f214c43cf86ef0e921adc1f58360801312c46f6804909e616ac1a8802b09b200cc1bb8bb717720e8c6f383f10826002482e83af1d3236cc0d880790a621b243d386ef0d7e02d41218f5d0d6e07f43b880eb0d7201aa004c5ab06a20f8c26c87510e9a1d3c37e87b30d6a0fd400491870dde33cc2a7854d1d6e17346a18e891bad0fc61f8836089630e1401942bb89d20aea20fc387185d0fbe1bf8de485c33bec28e4087a1864172025c4d9040646b4816905d0e12430a019c3a31bce48041708033010e022c5dd804b07dd0b8627a84f31b06480c6f2404b80560e946f584ad0746379c01980870116005c90084d91776012c21985ff20ca375c10287d91bca0ed41b7404b874a37ac90084d90746379c019808d1b6606c4298802b095a007c00b8411009637941a683610b4e1d443a481fd0e221e7c6c185a9240a465c170404b8746379c019808701162eec20f81a28067480426c8bbb074a37ac1d18de7088200cc6c184f5009630bc015804703fa12b42588411096e37942d3c37906c23d8435680c90f52407c1f044b788820ed420e914320ce169c34744b1895a2eec25883791bca0ed48cd85a720cd12c621985ff1df9012e1d28deb01c63f8c07183a31bce0e946f592010066360c2588db30a6201e411884f5035e110426c8bbb075e0edc1da8de5069a012c2f98de90e061c3c1b18411095a0f842c485a70d1e1d2c6f885ab096e1ec40838dda8e97183c219470f8746379c1d28deb0066360c90084b11b6614c411884d90e961ec4256906b20c517ce1a6843d1d2a132c7868cf300621c3c3a885f300151c3e1b1841107f11c0e1d18de707722eec79f44b188822eec2a28e9920063a8c1d783b91bca4044120839307df3cfc6174393a0ba1c0c85d42e18e4e07a2019c3a31bce480c6f281d9074a37ac2209201177600cc2618f071d460e6425885a7075e0ee41f080c901c6068c7368c2f06f2012482e83ef0ea21c3c3639205235e07a410282e11bad00ce90083a31bce480c6f281d907261c3c38486f307de30bc02880e320da01d46a18039006633cc1518dda8d5f3a8c0d143ef8e9e13cc1a684d9074a37ac1d18de70056012482e8361075e02d474c83971b6610f40d880790f4e37a41f686b6872707641d18de7074a37ac22092051daa07ac7ac8045003230bc86183931b661514751901087270e8c6f392031bca480482e87510dfa1d24015837909e60d340db84d9074a37ac0d8823100f214c475b86af0f3e350c2d48b4907260ffc6f4872707da0fbc5a843938b520d5421e83931bd213542d584ef1be12d261cb843d1bd21c9c1f68b48a1870e8c6f383af016a3a64861520584820934861d0c31b6511062a084410735480e1da805ca0230c9480852019bda)))) (q (q (ReplayFast.packedGroup 6 0x8c075801506ae39dc0518de7028635a40c784d1004a12fc86285dd023218a440f8809065a1e72314d0c518d62364279887a8c43229c46581db10b505be075893108a6379c0cd8199028635a40c78935102e188434c81a71dda0254066832d02de018446780ff1f7503ae31480eb0cf21194376878d0a461e9c3d483c3004600540b180a308ca063c1aa84ad213e151c4018805102e22d43ec8936900b109c3c34803923622c440987d98d2e3e0a3d3c023002a058c051846506ae248c1ed8815012a12b43ec83e51995148e0c783d10796148c489892b0a2645123c6c6290cf211943d380ea8ddb008c18680250cf2058c0b0862908ca053424980eb09320d0400e83c907aa097c06381a302361bb47b787690f1a201443b86e906623f82376c8150dda22ca3d3c38d1b6519e633c84530a6d19e607586790f4d1ffe25f8023099a00541aa856720291e9e41f84830a6d19e631480eb0cf2120c3d347d98786108c49247a786ae109c21687871e8624523c3c18f06ae409c72583e5124a0f248be85230a26394a33cc62901d60d5c213884107ca12b472543b1831e0d4c1ab83b08c5318a40758679095a1e1c2168949031e0d5429189170a261e967478e448f0f25240c7842d0a46245c2898e588cf33584314c6b501d7063c0758629128e224c131881b0d5e239c45c462981d6098c314818f01d61a6422b88e70cf21f7c011814d0c5600540528f2b0f0e1a64012801d0046005443b8803111e214c0d4887f23ea147444583c511091e1e7948023061a13341128787116e22ac40288570bce3dec21488b08f0f083435787ff101a076c6bd8725a0e236b2357c1a900d6025c54d467980460c342668225002a22d4446820d04c6205c05288651e563ca473d809718de07d4640462981d624d447388bb00460c34266822508ba134425f84c7002a1da449483cd103e225c052809722c1125e1f28414876317942f386ae81d70ec40c780eb126e25444a487df1282092e21483e081d718b439287a916920d040c780eb092618ac24b8819126a3d8433c87a508ba1eec3c3824b0f922464214893e892f18ac24987a916920d040c7845709461e6424b87a30aea22d41f087df085222da24bc5e50bce22ac2f0880c81d70d040c7835306aa0d5c49989471172125c40d84690922128c05891e70aea06a484987910f2e428c76c87a10ad20e8c124862901a638dc0758e408c5b0ebc1ee43b18e061c9447383b10ae615dc45f43b196920ec44998947129211a487a87970f7618b4449449786a60d5c2f285e711d90ec624b84570761125e1a0818f1032125c49a472596920d040c78923125224ac49384910fbe115431588e50946179c3cc87a30aea239c459470386a60d5c1e38f990d121e6a0c7c18f0fb224320c7ce630e060d541ab8f67031e12143d3418f86ae0d547b3894b0e06254c7318959127211a487a87910ece3cfc3928825109624b41c68f53031e3d04450484b893e02ec8628ee28fb31c0c4a98e6312b224e423490f50f221e1479f8b490e4a209448e849106a60d541ab87d912be17ec4a58f6f0c5624b43d083c70bc61e6a3ecc70312a6398c4ac893908d243d43cb87bb1e7e2d243ec4725904a1c0c49c88c3090e252c39283cd204e24b2392c84b1186252c0a58e550e4a1c0c4a9893908d22d240b781011dd743141b248c390961c0c4a984d1097e1334263835506ae3d9c4868e631692230a731c2631049395642584d1097e1334263809922411c9638189531096069c412893908d2134425f84cd098e0d541ab895f091e1a543b587a70f220f343c2892d0e4a252c7b3890d118713cc8904825904a39543818953127211a40d484a50f2e15a404b8f8111861ea44cc892c9cab134425f84cd098e4482369c35506ae1144831844886970d2c0d48eeb0da524761a288e711851c0e38183d50e060f244968939123a11fc4a58943895a409a48ec939104a008c00a884b0146025425690fe8e0724e438183c3125a12b42118943123a252c49887a6923b0d541ab8e628f4f256449c895f0ac611d42aa8e548e0724e426884bf123a148c81685d712be407c4a5847f109611e42568e570f4e04ec381502d9ad2407c4a5502786aa11741c68e42a03f24e41ab845d084e12b47a189429ef7146417a8f7a9bd30d4c1aa83570d061a146f450198aea423a7ccc35306aa3e62418c8e71061405675c87bc9df70d4c1ab85e51df53bae0d48eeaa0271a9c1a4481986a60d5c2f285e71031404625f84cd06aa15ac891909e91cb0d4c1ab88e50e4e2492406c35306ae203277dc5e71df522ae1a9835711561c9c45b483986a60d5c2f285e71071400e191893d8cf60d22476c93d0e4e23b27f1d1510f253f0631986649f570d4c1aa83d707c23e6605d83c09ec315cc2ba89290f5222ea7aec8d9120a04546d4476f879a025440f4725871a1dba376c1a5016202543764533833a1a3a138c30f04e21c942994f5982a60c827abc0e920893d260118015204d3cfe2ba8573125a1ea446146fd83361bf278cc48f0f79079627b81e49e1b1a0c3314efd812e033a77dc8fb0e4e2512771c023002a3ecc8aa8fb89d6f115c3b44e958046133473fc2211f1939b622a84a69bd7151c1d34de9a37e0f026f3c35506ae46f26f2c1a901a128f60d48fab1e6910e623981a70d2a) (q (ReplayFast.packedGroup 6 0x12fc21b43a7871a0e9a21bc6330d3e199486285dc874f092c13183a68817054c268802507623eca1a0c487068212121d3c18f0d32128c3cb85691036224c04b899885ab251c1c6892884970894075818f06a60d541ab849112123d9c4a4849308ba148c5a48951049645f439388f50686179c251879105aa10dc3d0856f08523eaa16ac2250922148c5a4895106ae0d5407589091ece252422e84a30f261d7425784bf1c860e9c24285470ac5092e248835705aa250429184af044a0d5407589091ece252422e8e4b1c8212141c6892b1096092a16ac4910a4625445a484af044a0d5c1aa80eb12123d9c4a4845d031e0b5425187950ef2102a16ac5e506ae0d547b389490b8a17244ae88dd0c663ecc897826711ea048424b87830e6e0b54296c2ef1e05148e1ab835501d612444848f67084e148c4958225129211741e1891b095a1e1a291c49106ae0d5407589091ece25244a18224895f12441ab835501d624247b3894906a612bc4a8852312560e34213917d1282397c1ad842d1235148e24884af12a20d5c1aa80eb12123d9c4248023002a148c0518821012a109c8be8cbe8a470ebc112849106ae0d5407589091ece252422e8522895f12441ab835501d624247b389491092089422e818f00460054250869917f2121c3c8876711ce22fc7c2892b0e06028c410809519811246075835506ae1ffc22984910d7212bc84f8537090e3d9c29685591105158e7d986330d463c0c85f86628a6f14dc2ac849101d6008c26688831f1a239c110453786aa12442fd84af0d72427c3ff8453031e14dc2b18c3921ce15cc28a88628ac70d544948947071a391a29bc355213e063c34b80eb0f5214dc61c8591120a22ec3da8f8d10963b641058ee5103d14de3d48355213e063c7b0857521ce145442b44af89221ffc22980eb097e151c83a84ad0a5a121c7c68905187215d42b984ae8a5b0d4c1aa83571ece379c482819b187215bc2b983c111f912be47e87a9115d1246112818f09a212fc2eb8563092217142aa8e5c892b03847a444918ffe03ac1aa835712223d9c82943b18d6609ea1a5c62908ea1bbc4274225831e0ec449b8697044a24ec07588ff09220d2c47388b4869714dc241893508a6128c3c8876706ae0d547b389330ff23e141a589231096205a248c3b1044a24ec1ab835501d623fc7b38933107e11942488935090e069c24a91230f79125649b84bf0a8e41d485186fd1de91246112893b0d420ec407588ff0c6612fc25686670cca41d478f847fa17e3c0a1d8c22512761a7c07588ff0c66063c25f84cd11ce22d413188171656223435789350e0242fc2d186628683239c74a422582de03ac47f864106ae0d547b384850a6d05be256853681d7124424a84af092212540b780eb0762063c348883f08fe24cc2318627044a3d6c3c287dd0ca60ccc4464225907e11fc49984930c4e0d041c689230f520f2445a89370aea14b2075c0eb09a212fc2eb8491092a15ac47084af061a13440128023099a239c1128537090a1b4c33d8dd7069238946e682fb061e09fc6f7456b895e375c72e44af8ab6223224ac49109a212fc07585d7031e171423a8e57031e124424a84af11ce0c3401284d104fe171425f80eb0bae123c2b584bf06aa375c2bb8ec302fe0b1a2b5c0eb092a12440c785c509a212fc2eb83550ad6375c2bbce5d1c920e8c66344af831e03ac24884d108ea171425f85d7095d15ae00e84c703e200941ab8e6b1c4e33ac1978620895f12b472b4495892211d40c785c509a212fc07585d71cae12b425780eb004a1b4c33d8494895f124423a818f0b8a134425f80eb0bae395c1a983570e4e12440c785c509a212fc07585d7090a389c257832f06920bec46888d506ae0f947284495824e3ccc17f8ea8892303ac1a9835709221c9c4a2816f109e063c49d86ef092a25343ef8957095a15aa24ac0eb127605bc42786ef06a60d5c2488727128a125433c818f1df60d0423f87a312ae24bc34c85768ddf114c3a5870e892305bc075884f127612444ab847f0e1e03ac0b7884f0922255c23f894d031e0d0449d867911f61d3c4978efb1ede1e243bf86ee8e9f124c77d87a90792231c4ae879d0d2e1e32248c0eb02de213c0c7893b094212444a687df128a12143a74491831e1a6424880eb02de213c33c8efb06821d2c3d18453125e15de25187910f4215dc47388c68f4703ac0b7884f0e96063c23f89570d321244229835506ae417c33c8efb06821ea46f488c709461e4421987a1078a15d44ae479d8aee15d449783c912b91e363d187810ddf125c21389448cf30d541ab86230c56417c4a6456b92762534213842d0f0e24820b7c56b02dd18a623d8477127515ae0b180eb202113ce8528e2482df03ac0b1848f097e13342b591230ddd03ae27980eb1ad205bc3148263061a1c0c1ab8e77224618c400e84bf099a00547e48f2b0ace19e4376c33122b519e60c784d1097e1334263888d112e226c4458515235513ce31480eb1ad2063c436869909e6214a314c16f01d624c422983571cee35a40c7884510561a6425187970f7618a413188488c531454765883082df03ac1ab8e771ad2063c0b78845107e20e4862883520f60bdc415416f81d60d5c73b8d69061a063c2688025097e00540b78699218a39f42ee811904fa00ac46c416f82de) (ReplayFast.packedGroup 6 0x35746f18d9d1b8a07740ef802f038a09ac1368211041e3b3219fc33f0d4e06ec0dc84af0a4213347fe853711be134419b8f591099148603086a704c206ec0da80210372004c24b859f0a42456c0508f59069215ac106853705fe14a22b5c1b5036e06e46bd81f51a6514a613081b5036e233447181bf03b63492266c33d0672183c2b78832895f098426981bb036a13040db88a31ffa14dc1a4889f0bb221e417f85c710fa076c6c58d9d051634ba19fc4d30982133c264833f095e15ac266885100ce44d2266cce10026006c03a84c1099218544308ffd0a52133424b4615867e12bc2b581b50372019c2c886208ad7004c00d8075098213243fe8ffd0a6e14a42b58496895f11841d4833f0d2a004c00d8075004218a430a80a10b4612ba32ac83b0126203a314c261100202c48584615837606e47ac8013003601d40da861510be2ee4466880f04c206a473a856d0d2a3f5c79a845312020554359461584c206e4199820d184d0cfe009801b00ea0cfc451446184c2090430a8265114611841e7833f867e33848f184ae8c2b18541308241036a06e413284610c52125c4288ce123c6456a314c2610482169413244618036004c23046218b46456a30ac261036a00840db81b90026164430a80a10c420cf419c87251066076c8e588368c431854380882d06760c1443c46158d52183e0dd81b91eb23ccc2684591837606e4428833d066616422efc53710b1164642f8f59105115ae0dd81b9100e0cbc19d880f1eb21fea1d4c955075215ac46b856f9ffa14da2b5c1bb03720cbc19d89031eb2210a1d4c3a91129158e26084c9092e30cc180c3010a490ea6435881d036a008426781b90026158c4a786a707520284421915b0126473c2488c72875309840dd81b5036e06e47ac8903041a35ec69981db037e23bc1d488d68ac709841208eb288173ff429242618816097413044cd836a06dc0dc84cc8a6f06ec0da8305218a4782266c4cd1a5608b46be45238a4614dc4408337107514de195832d1059148e43c88cd066220ca268c4d110f2233419988de89a31344197833911011346451832b121d125e0da81b71b310986205849704c230ba257c1b50372008a130c40b092e09842578ce1099e00841cc8710899b06d40db84c791e234a45f044bf8036004c35b44af84c2125c7c94261899e125c010839904c2038426784c10ace427a24bc0c50b0a464a24ac77d0f9112460db8491190e07dc65a4491836e06e41148d7b03ee3702230c3cf00e9112e3188664881706ec0db840b0a6a22a2205cffd08162154460844b05ea404c45e91d72261102e225840b115a06ec0da8305114a21541348875037e3502225c40b115a112c452832b10e9112e18281bb036a112c45282c3218a46848e1444b881622b41978f031189102e0dd81b908160c8c33d8f32881706ec0dc8f59105e134c26088a51e3e0c8c462867b06760d24205844b0bbe06ec0da91db1ab9112e462840b105e229419d84d3036a13040db81391ffa176442a84379b3a35740fa8c46881722942e3830b11810b560af82d487a70c2c18285da8763195c336865487530bec1a443a78cfa0d221abc32506420d562a18fde86a7183c30a868e869707f4675434189ee364219fc873104e019c48f432988c211e42368b7c85ab06ec0dc863d065103360d38471012a0332125c451089618c42474225987e0de4711418f86163c0a0b7c3791c0103ae2f68496804b11b438540159ffa0052011d169185900763428664802b0894011801d0046005411280eb031e134425f835506ae00942eb8d83090a3d9c48885c51c91009600a824b044a063c2688025097e0d541ab816f0bba360c7208e49080e17246858e6b197a387416a887a82df03ac112824b002a05bc6c1833f0d3e008c0c784d1097e1334263889711062d4431987930cc61d746f5433f86aa0d5c7208e49080e342c24a8cbd1c3a0b561aa82390b46391a0b7c01506aa390c2e182810c82008c00a822501d6063c1aa83570cbe39047238e1d02de0b5465e834116a21e543bc840f01d20594018833f20861d021a0c28101d60d541ab89051ece3d7424342d5804600540c784d1097e1334263809107521d843cb8b51112d05be1aa82390d7232f2011c6b5049500560b78225002a0076229874d12620d2a00ac0eb06aa0d5c0118f67120a0b541ab83551ece03ac73b883d034e379c0a18631031e1a6425187930eba1b841ab83551ece20f400e801511063f24891809919260eb4117817285ab063c075835706aa008c7b389050d32128c3cb85690f261f14125822506a61b4c48886830c461714326879b07460f141e988fd13322042011c225031e134425f82d50046251c1a085d7090a451c4a6402384960b543d4822501d6008c26683a7120a0ec42058e7f090d102e1a983cd004600541ab8771127e1c9c205884501461dbc87f43b1844a063c26884bf0bae12148a38956874f092c16a879f033602b41e28353079a03ac0c78023002a0d5c34c84a30f2e15a41a084850f3610cc3418727074e024405183b11bca20421d8c4d1004a0ec419243a786aa1d221a0c24b0f3e066c3d48023099a0d041108ef48683092c1e687a901d6063c40888af0d5e220a16ac0eb05aa0e9c47e8341031e089426884bf086e175c8a3892e886f03ac47e824b09a2))) (q (ReplayFast.packedGroup 6 0x4760258f03042209840dd81b5036e132408e87fd04da202c13481db1a420a946c58ed30316361a08ec2610aea033402591b304220d1408e811f0d2e09b442e88eb0a2a124c31585e11d1a23bc2f2842711d1047e066804b236604747fe826d11ed047600a82610162134c26484c1099e0fdc0258f0305de0d141348247031a04744388869029a178439a886b084a219a08ec26904c20d140dd81b5035606dc0dc81db1d922eac6bc8d211b0a1c74390821504260c440e181c1069e1cc40cb82d3023e04742f585e91d99063613080b100963c0c177818d0602076c764871f05a10c067fe8870848f09842ba83450d2e179c123831306021fac0c68737216d0c4e1308493070221a2123c2610c560c4c12388688603179c34b8261016215d41a281bb0fd61e8436b87b51fca0024068421184c2201c46d885904da23241c0820f9ffa0d92066c20f019a20b410881b50982133c0dc91572072456a108c0cd041e08440da81b701c636644144211841e03340da81b710520cfc6cc40cd819a0844180826308160f2c4444301819a012c1089157060206ec0dc8f1f04c206d40db917708c2026424885230e4a076c8e588e2892306d426084cf0372456c63985670b3e1242230c2610982133c0dc820d0662370c2308566881706ec0dc804b1e3e220413084c1099e159c135889108ca1da2180c1bb0372012c78f81b50982133c10882630ace455c42f86ed10a1084618081bb0372012c78f82610042004c400880f01420842180c0210026032410783010142102c428821104c1102e130824104ca0cfc2d28496867f12fc0664301841e03240dd81b900963c7c1308241036a008400980a11102024c8ad8c7304ca06ec0dc804b1e3e167c248885e85db168c135c6a11e6d08461068210831714547fe8822819b083c066818b036e365a0c5c26104da062c43e424584da21f2066c0cd037606e40258f1f04c206d401081b70026083441d8903041e09ac114822b05da0284407915b190e02c412285a3120e1a6c7a342ed837606e40258f1f05da217c190859f22ae1242176c1bb0372012c78f84c10992038442f840b092109ae1078261041a0084009902f037606d40dc804b1e3e20ec04c8c72841f06ec0dc804b1e3e0bb2066c20f04c209ac131882d112a214440080b106020cfc39082490ce2033219fc85104c620041808261016220b40d389f4860306ec0dc804b1e3e0bb42b5426b841e09ac42842cf8c621baa135c20f037606e40258f1f04c206dc2b785231af60c040ed887c841f06ec0dc804b1e3e083c48181bb0372012c78f8261036a00840db8013059e0284407865522ee09ac6488c9b18de241c2cf8d8d10bd0b3e0dd81b900963c7c131885f05da09840db81b91af6076c19f420f859e0cc40dc9157041d11860dc81b51a6606dc6bd856b03ee309c6e080dd0b3e456a19fc1b9036a34cc0db8d7b0982132419f83a983ee102c6e0433f84da2172167c2cf037606e40258f1f05da098413181b7037235ec41481db060220da167c1bb0372012c78f80210026028410887fb059e0bb6862852285ab06d40dc8bef1a790b3e0dc8097192109ae2ba869b1d2e3b92108c1b90662083e04c8c9083bf456c0708ce08317076c428404b837606e40c5885100960c8c33d84ae8097062c130804b10a2076c0dd81b7110215bc2688879038b09a46c0418b8096071426084cf0316098c2b28261036a06dc0dc81df041e155c190859103b60b3a107c1df00961304267818b04c6159413081b5036e06e4439890f03b608346bd8d7f046a347a0efc04b038a1304267818b04c6159413081b5036e06e40ef887303b6083c130804b0316130426782630aca07140ef887303b606e40da81b70e4a03747fe821123ae303c1178d7c83bf06ec0dc83230c463d6416a82cb04c215d40da81b70d26155c13581df059f34b41138d7e84d709841a281bb036e2f2c6cd8de103b60b3c43488290f42119c3ee8652809709840e285750982133c0c582630aca06ec0da81b7037209ac16a8f5905da23ac41b885d11f221f4233833d0d26155c6cd8d5b03ee012a135c1c50982133c0c582630aca09b447c887d04d6155c1904301836a13040db84c9037235ec69981f703e637041808db6864309840da81b70372456c6cd8d5b1b8603741068c4503ea217a0e2c4c1099e062c131856504c206d40dc886f12b622640e281db11e60bb4483820d066634cc2b5915b03e603742b142ed837606dc0dc832306421a0c87e41c5837606d40db81b9038a241c7ac8847067a083e6bd8d250456366a0e2c261036e06e410683331af5012e02586528317098412082650d4e062c257885083170714353820f03160bb409f834885db06d40dc8c271812125c115859f188909b60dd81b70a69062e23083a9037606dc3fe887303521a540c5885f04da14d442e418b8ffa06ec0da80210372004c16a8f5910d2028441491770126062a136c261037606e41068db104d23ff42ef420f841e15bc268426b91f20ccc4714211836a06dc0dc8c01044e3052107c261037606d401081b70372004c7ac83230642028434181990e4a0bb40ef887303b623e20efc2610b220cf40ed8836838b1a9c19f885110e6164443987f704c2134c0dd81b5098206ac0db81b91ffa14dc1a4887110b2176417f85c710ba) (q (ReplayFast.packedGroup 6 0x198c1d0909117ad06ce76281b31d3a0af426083a117ae1a1c3408499033a126c0c090c109d2167c8ec8566850b0e1429541e3833a06041d08bd70d0e1a0424c849b218106ce1848e9c823313142ee40f381e6046428f909882332e9c08c8281162a2f7208cc11908b60a9c5e3411985023a72079c119050203cc5e28bc1054a0a9c5d18b951dc2116a079c11901e62ecc0d0868b036604140ec82eb1ce6133408c80f3176616dc140868b034206cc08281d905d609ec0088fe883670e24273811901e60a145d940f3823206cc147828d0516078c07984b51729078e5cf8ba905762e6a079c0f30c361252079c3a117ae126424d845b173203cc84b8b8a8367099c0d9811905021a1c0ce84c901ce0a545e086b1064a2f3c8458feb17922e142d7802d06ea2f640828feb170a011c0fe90af07422f5c8458bc906a2187478e90411fee0ddc2658bcd00da1afc36481e3175d0dd684584ef09321a2c30d8e7d001a0dd41c2879a8993099c26442bb978a0aec5d444c982322f045cb84d109922e9415d845a89a313445cb83a117ae126424d80f3212e2e32268c11917820a0430d84e715ce131482341198502046474e811908b60a8414c84d1020a2f3a268c11908b60a641508bcf0232116c1438299050207641778bb509de1a2c0d082eb0b6e3fbc13d42858c323ec208cc11909a20bbc0d0868b020a139c30c838922660a12268c2ef099a0bbc34581a103b20bac142811989a22ea414d8ba4807300e408c44d1853e0a5c5e7428585de39cc1428ba105062e921e6c3cd08e611644ee44cf973200b45c344cd899a146c5ca8297172d13365d18b9105322e921bac49d093e13f41ba44c9a15a2f3c1458bbe89830aec5cd4383893a127c1c191c0897f144c28b89be896b0afc5d143898342186478e8389028112be2d485ab0b5a3c245de44978c3212561c28f1c892700dc81b807488c7132c25e856687430e842318bd287430e7c1d08ed117b5118e84184628183011c02480c08923003481b44678b5616b45ea90871775118e24d849f1dba2f6c1d28b8e882b17b420a42e985f60e9c49e82e888c316848db42438b5a137c32385310ba21f0c38487230485109683f827e8817057c31e907f064a0c841fbcebf1ecd0f56237846316490f364ef846716490c5e1248675062d0ea604987f087031b847cd405b834a024c7a28f731f01015e02d805686cf119c3a14345812a3a921a1c15f0c7a3f741fe8324867f084c0c14321811a15141104313a0120e6c2a0866686033c5c0c042d584fa351a169c13d1e050b460618026813f06640c0809d813a027c0dd426da04a0d7a134c6310cc5098623785f2848f140428241e38dfe078c35582412095091624a80ea802b00548dd415d802a057210ac01523a9084e00a8b32842300548cc41df802a3062047c015011d077600a8f78838b00542bf41c3802a1f820e0c0150bdd02ae00a80aa8257005409541bb802a39e2013c015004d06ae00a84d4832f0e8c6cf418d9afa30ac6014025834e00920c5c5e71ef505c634b888682b30bfc8c7406f82b201ba05ec0150482098405e414d8d22440209cc1a702e1047e19e8efe823b16d480540cd844e12d2025c3430e69008623b8b6a8037030c1b340138372004c08e814d036a168c0ef401390a2053401083cd023a006c0da81b7002616941e280751b31008602580cd099e00841cc85fb029a047c130888911223adc44a848307aa168c6708138829b062c064811f023a09840dd81b5036e06e40a6818d032e08346bd8db11a66076c0ee82691ffa475c4388dc109ba144c3ed80e3184d065e0c6811f023a09840dd81b710a2076c6c082690ade21e20c6c26d023e047413081b5098206dc26481b910fa21741068d7b075234ca0c5c18b029b012c781811f023a09840dd81b710de0c1446d826d029a23ca0c5c26d00963c0c0c5885d061604740da81b723ae04fc6cc418b80961a8c0c5818d1e6609840258f03032e21641c0818f06c9065e177811f023a09840dd81b704d23e846c0873d0e7e076c3988799227a1b74433842710d50636066804b23663c0c08f811d04c206ec0db8869060a076c0e288d28317047c0258f03023a09840dd81b70ffa0c141368807101605360ed81c4823f062c0a6811e831706ec0dc804b1e3e217c34f8881023a3ccc1368528829b06ec0dc804b1e3e098c483811d0982133c44085670ab20c8208ec11d01c200540dd81b900963c7c0c58881031a0c3c26784c1029a16242b380cd09a6132409c848107ee324c6e683a31b91063626784c1029a16242b381bb031a37bc0048ca0831b038408e418b829a162408e81b50982133c2b3855901c20b54113822d18f9053608e80e1029a06e40da8c7511310536131811c8273061c73887bc823b012c08e869f029a04e4428832b1e66216209cc04b023a1a7c0a68261036a06dc0dc8ffd0316076c09c826103b6134c0dd81b5098206dc799887904d2348415285dd1b15062e122832b1e6609b4464414d809606ec0dc8f1f04c206d40db826d1102217c47181db02733384392411d823a047e13081bb0372012c78f880f120e217c13688e307023ff4485411d80961a8c799804b1e06084408e886f023e09b4479411f84c206ec0da81b7099209a40ed8d21054a0a8c6c58ce71da6361c1018139182d) (ReplayFast.packedGroup 6 0x1024729441f89d6196c20f85668f3f12e48da479d8f3a0a8c1458cf68f3b377c1488d0284870a3c1214215802608523cdc55921bd1e0e2388782884b16dc212409f8026027a11fc33d047d198602086608a1b16dc28644cf824e133a377c6a31f8118d634c8bf88b7f16fc377406f8c6a01ba2e5c6971f9d0cbe19785ca8f1b11d450347899f7a1e0c4fb478785460a9467f4405880a39423c2c4c3002e3b523c1c47708f62dc23b8c46f0ee11df6134816088cf395c793849a81ef03dc23347718d2a3c2c88c476f8d2a3f8c79a41ab8356041234fc69f0ccd1d3e01e811501511d3602082b51d05174660585d1054608923a5c08b072d1d2602c8ed48e871c74561474180562a420edc1db15111cf634c85c922562fe239cc30915cd1cde31881048e6b1cd40ff81f91a491cd660481f318351c9639287351ab207fc62147358402081460447259bf635241018c328e3f101c70f461b9fba0ff430d41a18986132c2fe81a0816b2a1c50f8aa3157e02d4568471d88d243ca388ca5d14ae11cc4da470f98f208b469c470b8466089c64b47039fa226da37ecd991a5635f411688f08ddf0c7407c827e8ddb0c9c0ab8521064508a66df8cb30452355a375c15d09f51b7661b8e0f04063532369c27305f91b262388469136d1b1e2e28a548bef28bc5198a39144e3adc51b450b8bee142a362cd8f1a9607dc70446bf83f6080469346b988aa28022ebc4b9098a175a35bc543043d0d061a683408d6b150c08246b3846632ba1c6c235046e32a205ac38d01691ac68bb8dd08d3b08140ff8dd118f608c469d468f8d161a3c6698bf103fa3232347c22d1b991a2e11c822f0cae2f940fe8c808d0f3894658868187463872337c66f1b9a19e61168cc48cdf08e41178c928caf08e41178c988cab366c62281fd1c61194e6558653047208b46dd46539bfa08c46db46518bd630a411885a88c8717ac2d48239044918f68bc863d046234c231ecc710456323a315cd99181e08d411c88f117c10b1e1848259058d173e2e78da08c53022411144e589ca159a15dc2bb1da5188e34b860a8c4303d4290461b8c7a43aa2b2c4eb07ea159230bc47101321b0a30ac3751e01015e02b83728c230c242ee84b90bf9183e02c81e8889b11343de45fba1f60fe22fcca5914ba296c51889b5220a295a175c69d05d5164674181d1001a16422fac12500bd0bf617e8da08be7068c0f745ef834e06944ba45eb9976330c1bc8bea88770b8c08241ab887617dc0d545e98bce0bcc86b45e18996088a036d00d00d9177e01f90d08bb303dc78045d19a222fec1bc8d088b9f17e42fa81aa8b77088c265827e8a83150408245b9899617f22d8c6110c2e04122d7c5fd02090ac612c82b089a3067c26881408b53396471e8c508b4304cc0794225844a386a1abc08106ae0872050c07f0141164625c81ee8b07141c6a1457f80fe19ba2bcc6c7000104ae0f78213025603ca2b7c17d01e515ae6ff82a919f5158e1548cb88a6f04d4079453585423572294c3830149149604180a481af035c0794523811603ca282c5051361148612c827a873b111c1ce44fd89fa148466482291b9d1486115823719290e762a0839c888b111429944d589aa25f228fc31f0445146e31881608a0b289c5198a3f09f228e227ecc771ada08c469b44fb81160e6a27ccfa31efd138e51c8a35227228b226aca971512062c54644d3824e03ca07ed07f01f90dee34c81a900ce0dea268c10f022e02f2267c2fd21d913362e284790761132634886730c861812260c0bd04b512d6126832080b3016402a80f2895f187425c85dc893f04c41fe426f852a09ba24ec2bd02f203ca24dcd0f1a1a100c68a4499811203ca24bc627066a3e72230c4611572155455e44618ab2156c5ae444d87320e5c2a0844c80d313ac826878b0b6216cc230856480af01a402b424780d2091a230c06908c10d4e0348352892b01a48d3441380d2104a20fc069083d119e03491fc88b701a47dc440180d241921efc0692275002e034800a874301a42c1438980d24562108c06904210e0e034914086eb01a42dc430980d2468a17cc0691e710bae0349050857b01a427d42bb80d213e212cc0690b7503de03480f6839301a47c7404f80d2013a0d9c06904b1068e0348f06834301a42bc410580d21a3a079c069034503060a486270ca102d60ed80b480d301a41c3840100d32e1c0d98377018201a408281ff005e03cc24c849d086617fc5ee84e303921be43d9873905f20b2c08284e300d20bbc78980f307422f5c0d0849909361214243864121da04342e785a904f612ba0d9c49b09320e845eb84850c820304034810503fe00bc0798bdd08ce138c0e486fb0df21b143d985cf0c022f641c18ebb17a103060d980ff0182125c5c441b383423db40344105820a2e9a034cbc3213201a407f82ea80d32e1c0d9806881830e845c98bd680d32f640608bc3020a03cc24c849f027a133c5d382031eaa1bec362806d216a01a20d9c3850365078e25e8524836716941ef419d805e07d474d4105820a06747708b9a820b04140d0814107422f5c24c849b20090676789810589820c2415d81e3057606cc22d8bd9098203cc0ce82bd020a06045c78bc706ea2e1a15dc30905750dd60fe816513610c262608f3105d70e848448bd6857700fc37a86870d02))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c0d3869910c11e1e05389b11472283c4b78a35101e11dc34c8a3d09ea02b42ec431d89da1e7c231812d005614d41ee81370d460bfc2fe831c833b45ac0ce916c8a0f283c54888a115310c761328585018a0c7227dc37f0cd503e613d827901f23bd2225c6a108fa112a222c09712c9021e27d84910f3e04b421685071f66021c78182ff04ca07bc2224507825a10b46af846304f609f40938f8d08b61fc47db44fb89f60b4c09644fb91321f6c22d818102a242e409687a309f610b41328f0305fe141a385c70b045109165458a9315222a541228a888ad742048f285851016005c0f7429f9aae0a7c71745358ad622c43c3853519bd1e1e14d829919c915ae2b587871aa60a9c66e47ed82761fb476a8c0688071b7420187888dbb313442c86dc916739bc6fc48b1853a0a5c14f8d0685130a248a448af81ea09da452c47b114921ae4358d988feb069404a87f485a31aec33582d0915b004482a84c520b522ae83f839a915334041548e26914f2d2c28a8b4c8b1b163438148a588ca2df21fbc3f704f1017e02f8026914719d485148a18a2a215a43ec1a7095521ee5408a7908e626fa303c6990c0d218643084aa90ef11dc23489ec804312c443b80208edb38e43b68c4c8807100c43d820310f9227e8f983dc9133066c0c042df85ba0b7c18ec31d0a6603ca441c8831131226e1538ce291330a9444acc5d03ea36ba441c2a503ef080c0fb8c2490d72254441828f10d634840fe8d448a0707dc5fa42d1a1d207a42818055078102fe05f82d0803b19fc00e489796722cec2f68b788a173a7c840436986d2142a44acd99110621b2425cea31095224e21783e09123123c831813d0301223e0378276911b351469081fd1809222e0bd80f291130a8c1528d14910f30740fb8c4e833b0674675431d81e60c743fd488593b6119458b424588ba091243ec87d1ac9220e14582a51862080c6fa488197be303243fc47708ea270243ecd631ad5100e72684031cb521ee625840318a5116658f8459162d1c0e3818a62804312c401048798a2a163a43bc45d08ee27fa22fca0708be27fa43ac515229d218628a85ca8a0f21841ee4445901a0f72210d0e903d6183c28185070332066c222842087ab0f542348b2c90e73ef43c189de82ef0e140bb487183d6183c2df81a290df41fc7d2486d982635d40fe8d2e90d7304c1478c0490d30254067486799c60a9c6ba486590ca09e4893849490cb0c9c376819b224e2082431cebf005513ee29c84fa90c3203435d866a81fb03f47ff421183ce049c108814090bf05f402c841290bb07740a0441382fa104a28dc1eb034618cc0f581e90c1e068c00b80190a35216e62883a517d521660ff82051add215e72d8f251a21215623a87831381214e6298e3f06f2396a428c9f70126268228fc0890a3d1f763ee82c4909f07ec1028c1e909b004400f909d03a5205e2f8911106c913d66328ec1198d126615f8f17165d0b8602384f505c10f661da8f18875306a41d442a184c60f62144c49905420a2467844999a0e0a1c6f140ab8156198a02fc1bb00bd0216042849885e3205c178836505ea2a22386c13307063d7a1b7c36d06de130c386444d891e1132425c3b901e521268788e190c923842423d03b020521167058239195504be1d08ec6818704bc0618df28d6b1ad45ce416f9c1205bc61a4839941e20e451f484393760cf453d48419b7a08c4712483f996238941d28e20907b0a3c1538cee90770cc45a34771867a0ccc4f546278ab6189c3b84839867a26c241bc19b00bd20d67048c350406352a419cc3b1b2607f470a48318706028a417ce0b1c0e0e94655437586ea0fe20e3cfc7038d058600c8160905b145c56e482b94421554512482784fa00aa412c099012e259a411ca590aae29723a4c1a30e91208607a827a89c728fc271896e903f290c53c82f314712076809881b9e0604b240cc611020908962d4823504490276009809c902f288c50882f3141d205652d8a4105e628c2178c2f705e22a9a409c5850cd603148c8481181623bda407c099012e2582406c5851017031412d46b38d661e165f1820503f2322a10fc24d0ff20ba410f878504391a7634e863c884b109416047f9849a431a0b0c01702c20162359ccad17ce07f4642438d871a1fe43598d50901303d413f438d8ff20e348ef43678aae1a4c1b3480789d6118c2ee44e5a3b21392402cf230e35200e6ca8d528d3b1a7401148018aae163a3ffc5751e091ff607c83268ad715ac6a447fb81ea09f23fccca91a9208dc6fe47f78ab2432235ccc6d02ca3362194c32908d61ae23f8c0c507b91fae1198cd28fc345747184247848e0dca010c02113ed1f761fe8404838703d40e1463f8f3a3562123c63f048d1f6e0cc818089370574228446789723cba204c41f02591016233849b081210123ecc2a70d0d1f2650a8abb0a2a2ae23e1cc651a260e8c68547a987420e52222c44501ed1e9e8a680f581f203d4079473786ca1cdc518851516151cde28c91948cbf0e841cd45678ace34422a0c6a30e6d14f68938308874314f42a0414d8f9e1f140a641b3874243840d945658cbe1592004cc83001236220cbc1971911149e29384e48f4712040c447a1863240a413f4527898612ec293465b9432145456341e3898a078a25fc4bf141214644de45679cb6) (q (ReplayFast.packedGroup 6 0x36c1318f03025a123c12e8023080a17641c484bd0b7a113c0e8838b10c6301c2824023891e1e2441787bd00460e2c52f8a63145226dc27c8a6883f30aec55a4023909e31540fc8daa800318f43588023040a000215dcae9167a2d2c2ca8b4e848702247fe915e823312e408c415ba0fe3bd478f815b090e3ec425d839b0f7908a631890fa816f03cc05b808b0a9d0006358802309fa1d4426d800120ad05ae358802309fa1d442bc836082bb123c7ee411f8bb614f42ee86590972161c2d7408981b610040b58089023e12b4259826302ba42e40969075063e13ac332415d823e036c200816b02ba427a0b5c11f095a12cc06d842f084e04f41e58263060a0bfc12e87c9048605ac231812d09da112c2ec86ef0056101412288850451090e2178427027a10b412187a90bb5090e12191d300560eca121ce8303a2003c25d8399213d047e182811e835f022407a83190b750576779815f1b8d047e09b826305fe0c2c12e811f035e2c542b2815d0486474a0aec34704c606bc08f830b0bb6196415d825d05fe119c58a8453002604f417780db02ba10041ce83c70866121c02180c3087e110c24d439d8bb6196458a853d0bba161c0828611083a10a42e8860d0a3a2aec55a873d156d06be08f825d05fe04dc0d7824387be102c24341af823e0d1c09e80db080206bc74184ed001e00448c283ef0ef906be06d8401028605dc08f8453068e097418582ff027a098c0d7900108b23c7c015815d0a361bf44d88a3904ae185a0d7c45304ba0c2c17f826323a60574015848b115d05761b289c515322a0c54b8a0f0a2a406208fc34704ba0c2c08f85db02d6199c31986b7023e0c2c2ed834704ba05ac33385b30d0a1ce417f813d01f2036c0ae840082d7098c403415d8bb6119c58a82630cce474c0ae83c7073a1ef20aec8650c1a14743ce81af1175047e1a3825d06160bfc09e8263023e1d6c0ea87f90a3607ac0f4887108421314811801900563c048e9850706c9047e12e82ff026e05741ef840b0dde2c34185813d04c6036c0bb8401118200ac0b58a35136228fc5078a3b1472444c08f415d86160bfc09e815d1d06074474e84ed001a003c00884b9097612f413d8243078e151e1cc87bc8487098c2a3860d0ace090a2a3c66904c617e43288371076a1ef20aec30b027a0bbc13180db02ee05742a3845900560d943d185fd181a366437e8bdf1389116617f826308c620820aec0db080205dc009825d06160bfc09b813d04c619a48e98459078e0dfc021858101720574015816b141d11668e986690a3a1834432802b0c723afc437858d17be1162432c36510ca283a21dc2550875178604483190bc21fea465d2030f791ea67c5826b0f521ef2464c5b701f11f2607a87c8852b0a5471943a785fe0e9c77c47ad8f5a344a460c319115d1eb61538e5c844f089c11a8dcc80031eb4000481b84c6206a41bc60d105a11844608cd2905b23042f547c99042449c29047c394ae20dc5ab460d8c1a1f0a31fc1f31b4918363e4860d10590fb63ce83ed0c7d14764e189af139227444ea851d138d202e4058838918f110c3a5448b87de102c245468f8d1e3a12462cf4f04b620348a548c39986230672c83a51ca522fe7188d1b054e39a245ece590d1f330c1d18e448bf317e43478841908221aa233c1eb0a36119a45dcc0d0f86345a44dc19b01ea14321d9ca8d151e2a4c54483b315051d46358802306f213f226dc4dd09b613646bb45798af21d422c0c26305fe09741a385808c7335bc73382a51c5511267ee8ef3044618e4224486595062a2454b851d151916fe441889b10d916062c085bf10c922e67788a24906f146428a8b5488b3116471947d9847231ea315d1d30ff218aa3e1ca230c1a28522c0c0f301ea1602272c821222a1392228c451106e126a195c32b067229423c3c787135d15de3e187d90aed22de7138ddb10770a5468047718ee220ec50548b58d2a12aa459c22b1b790636607818d045e3662435c86b196922c64e88adb066a2aba121ce231cb637b46e582431cb122966288c4907462faa431c8630809228667482951b01224614782a719cd1c7638e847515b5108e185842290d72fa40fe8c8690c32a845638ac915220c5455640c780fa031a405c787067227023fec09314150d2e8b6834b10ad0f3608a848e82d730342638d9910d60f340b589e48847168c1328423010d1fc619b832b136517f650789b1147211b4114442389d60dfc009812d0f3e118c20f91b90cd60f7421185dd05f617f23d1c7a314691da65068a13142e1da450e47a18862176a385c6910c990ca638583288f1f04f444881888e1f1c3c58c847516591c3e234846f163d11666818d590f1e38a21f5c3eb05910a7e459829f05360a5c6b843d587aa1162385c4711149160604487a0848708bc12143698b020da20bbc5a502ed0e76045839c825706dc09546118cfa184224ec1a51e4109b61a6826c88bf00f424e431381060c4a194c9fb0652117a22cc459163108a6385870f04511e1e19d8337144915ae1968a1289cb09ec3fe8278810f021c862812c863b371c2b54087825a0b4c04342579362283c1988a2e810f139427680870f3e118c0968547085a10a418e83651e060994177813f05fe17f43c387a30fe20fe42ec82570a811fc642b916b040645b23d1cb1913b6) (ReplayFast.packedGroup 6 0x120c076916306e60b4c8e686a1062606140cd83c11f1602241e183b3084e23121d9c373079609921b9c42d06e50e7e6898d0f073e342a113c2271d250dce1b983da87631304132437385a6120c070818881db168c24182d3031203847c982d3090606140cd83c303120f2c1e480ed0f3e007424883c1084e0dca076c2d3090614e4738818481af03b406b401d8d12007420f916283073b743a58182873b25f45468067141d0e66000826485bf0b7c4104395897a12e4854437d8002224a150c2a107ad0d6e1ce89d106b610bc4ea435b873a27441be89d3079e27241e3835b221626ba1adc39d13a20df44e983cf13920e544e5839906b6109c4e743998ea61d9c1ca89cb06fa274c7b5825f13850e561ce89d106fa0f244e9437d939a0ec4338867506fa275c23a855507321edc3e2864d0b8a0e521ccc37d0732275a1bec9cd073a27441d8857313960f0c4e486770ce20f1c86289c51ffa2754289837d0b921d5c3e9860287630e541d88697073a27441e385930f721d541be83b2878f0e744e8800112c626bc03383b3885a27221cecffd073a27521d8c515135d0e76000896303520e744e986a70762275c1a482ef05fe271c87289cc873b00041ce89d7076326bc86289c505ee3c0c17f89c70bce41ec4e6439d92c611bc34a81a91e6a1e5c3dd83998aaa26bc43c83959ffa27521b5c36b0d36440a1b5ca770d2e29e21b4c4c71b321bf411c8fb5181d076e54181db141d0866298821886c3165458f435790aa1c0a190c96f012e283a18fc56d019d0c56017900e837706e40dd8223044202f422d4303895a0a8483342bf81c20f8215ec5a5050903f624f80fc8577093410f8b0c84c30c1427640758022006403a425d80b2160a12bc7f71055090e45282030b9908f6110821d0a86435208fcc630ac631ca07fc8af1042054c31b80ff064d036e4548d5481b312b420240c3951a2af454f8315155502ee20d85d881730594662409d9f4e369a000c263000202748ff409f9636155458f409d870a000607180e1013e04cc09e8001022a027413180b9084e0f5c05d90a708b60544009885d06d6030c39982d11ce2130c1b040b9813e04f4380809d013e04f48f8843281572c3c2aa8b0a813f3ff404e8001013e3c5c8af84ad0305027e182809d00020624256843304c6419c3c782ff04ba0d1c21083690186085405c809f015502e62768042815700040c0815104c602740c480130cc602ac22080430d1e15dc39b409f962a010a04ec4310002027c08a80b9013a036205cc3c7013e036c00080b904c604cc079888b1db63c0c09687bc813f02e4000809f0281036606c845e817304f40708305047a010c06d800108520f1c1e8826305fe36a412e8347115e027c0c48181042a05541bf811f017200ac0f585f7048a1e7c315423d800210a41e3830505fe36a412e84ed162a2c340c48181118e05542bb86870cde0912100c6730c0906d65fe862282730edc045c08b027214ca0b7c4bf136a27c428a89ee82d746248ba88a68003038c000415fa226433c54e400181c2000208ec3b10e3208f207fcfdf06ae132c4104089811214ca05bc65d0cb214ca044c31f0d69017612b87f10ad626ba000c00104c60174256808920ea04b4275825d0dde3df2044c00100ba0f2c74c909e80bb0174044881a811f08e4611405d84ba000419080891e063c62019c4d909be396a011c2391811008604583988003000404487008003098c0008021070a186429540218002022413180211ffa3c0c81040218002036c044805d078e10a408e8021057e3fec0078f171e061132010c00101b6017421883c70b860224131803301fe16848e980231e06123c36e872500423ef40af88b08067463c0a080430246474c009808f016e301c01984c3023210941ca40b784c63c0c0b5405d8002170c0448263048603fc15f91d300ba008c05b848f0dba056e38e8742816f098c2e180ff00460afc04480b7156a21dc36e865d069102de0b78c0b040207fc627405d857e098c05b83d900ba0c0a05bc2bf23a603fc2e18263016e10ac7a78c07004502de15f91d301fe170c13184330046301c35d8eaf02b64282011ca19143e26bc51081a708da1a6c3bb400181b6022401181330b4200041e38f0320c606d402081d30976098c09680b70a8d06d606d80230b42000404483c7070a10a4781906304c604b48e9816b04ba06d416183fd080506d62d09063057a1fb400784c30a8d05ae5128a17143e26bc5108573034e0982000c26323fe000209cc447073500061318001057604b2000c1b501b6008c2d0814301fe022415d9063000201040e9874d09723ff41ce400184c603240b585ff08563d3c00083b308c204e455e8ab5106a11d442c8c56876716a42f58c0b105a0e943b6416b84c603242198411119620dc34e816a873b10cc757836184ba07aa0dac26323fe022415d80db0046168413183d7025a418c4068361036a01040e984bb1ffa10cc06186eb0f790d860968c0723a6289450f89af144228340d385550ffd04e650a8a5d14ae26d43888695067a04e2181cc0723a6289450c8a17143e26bc51084790ae6423c7fe860c826304c418184328577022478140238112463c78b8243078e0e14011825d0c1d008e0a0812904c60aec862812d091e09743ee8022857705040948f17231e))) (q (ReplayFast.packedGroup 6 0x3362e485e70c0d02de256837f016e10cc065c61d23e102de256837f06060eec20e80b7077a1dd205bc0b720c502e632c865d034500be0179166813b0c1474e409b8d46093428d4007800e026c09e8305039e36a204dc0d71b9a389418281cf198a08b406b8dcd1c4a0bbc1828177027a001c06f80e11bde1fbc05c80e50622397472785ab1a2603a422181630362396403c803120f2033436c86db0dfe1dcc36583f3013602bc09f8c5100c6032c04e804b145903962218afe81c3037c06b8dcd1c4a0c1418781cf0cf22a2a003c13d01ae37347128305000d02e618280b881bf04f46898e25060a0a343d68def01731bd40089094800f073c66280b9000d027616582db0139035e18281cf1c4a05dc72c80d718a20aec74481d11d062c546d380b90976003c3d681fd044636a44d840d7860a1fca066ce4f08860d4407481088177067c05d40a9845e08e464e40a3826e14a203dc03f176101de38f8e26809f05a40b28cd08093000421140359b8e47247794033807e02a2017c02f046a22ca017c7ab1a6900b62f38aa480472f840118c10800f08b41ad40058cda0802001ce450746330c0708003005200b42708e450f4a00f46888033006a072c37b87b10df21ecc37987230d5a001472d8037189e00342978e231d62041c7268589095a405c1ee837706fe0ebc71d866b00923a9c1ae835f1b4a104427883fd03e237b4165826e800b00b401a802f1c8a00b4001803d1a2200dc627852f000a07fc0fa8e091b4a388c15982eb1bda45946e540059c8a0014726802d0f4a000c01e8d11005200cc27081cb0a5e00bc37b87b10de61d1c070800f095a001c24782af090e19042ea85d300f6092c7b381c71b96066c0e285890781001e0b18f56800b391401687a5000600f46888037189e0044014803309c2072c297800d005e001437986ad035a0d3c8158411095a106471d80490d560e3c1ae836306ee13c427b82a11b4a19ac76a40058de61d1c003800501d2039c7268ded07e20acc21a8e09072240741d78377060500be070802d005e00d611a8e22805f00b40018029007a344401984e103961bec36f802f1bda039c8d88102805f000c008803d006e16dc8a6918f000600a401684e10f4a004401e8d110066072c37982cb0dfe00dc627905505ba36940fa804703ca078471d82410a9a15bc05340038f4a00b40018281005e3444019c2a31c4500be0bf80d71cd5000e722802d0066000c72d87a509c214bc017801300ee372c03d8e230146058c0bf817d1a22013c01a80cd039637b437986fb0b6e1c2436f821902060c34072827f004e01f426940a381be3ea403f807d0a6d01de06f90d0806708ac2918dca805f00cc01684e11c8a313c01781cb0dee1ec437987470f4a12b407080a300ee0aba019c02d09c23914627802f03961bec36f86f30e12000c72d87a50a5e058c0bf8d110026388c07090d11b9601ec10b80cd043209046f6830d0b6e040c07280e9212a393415983fd0a6203f420d80bf10bd000e722802d0066344415480ef189e09c482781631c46000c75e42af8a5e123c2438641086a15741c885890c5909c6711823501c23c9486885251b9617041388dec81df037c09a852880671e940bf83d8805b39141d18d67198600b41e58d10805b39141d18cc30de239141d18cc31c4603bc1578e090532177c6e5822f007e396c019864704e237b46af802d189e122c1d8402d814e058c01687c71c9a170429242af807e1bd471185df1b9608bc72d8271055e37b2138c2a701ce16b413840ef8746038466140d781de035c8194531817615ba292c0a50a5201f405d437d8d1218420e2c1b903890356218837c80ab015406a45238002434228ec8811b31141e19986268a0b00044b644fd83263bb2110c085044113e65078a1b144617945118a1f20f6286226fc80f06b602544b644c58e6a316a257c4c5095d137631f8d6689b73fb46f244d986ca0bd457c44bf807e03842924493870e124a24fc25f05fe3f9a245c0e1070e41b2241c5a3025a0384827808907c2108c78143f79d7e0fdc7b3888e82cf399c66a81671a390f2e1e58115039d030e0618aba88cf2b543e6446385060a6c6f844618cfa1a0c34481c087630d24809867f076111664248dff1bf219146fe444f80020f6a226cb9d0c520602223d01307c1110e7278e5d080e344a21fc6bf0d8902e605c8d12884b1ae469242df84b20b7a172c2e5046e08d464342e59b3608cc64640f5836e03d41728523004d107e0f784c510110c8613183208807404c13243558d32019c7ba42eb849a1d1410f87f906aa44b43c582eb1645086e00f800f043613021ecc001026620c2157c2af039d0f5e809852a87a316948ff437980a240c218ac4dd04060de4024831487970004386435380763ab2001cea1000507060828353164607021e3c83d1bb233fa1e0c89f07c10ece0f3827e838b071429f43738cfa3c3219fc00107c1036e44480da81db0e1c17c408981da120c0448668844f089c279408985a60cfc0ac8089079e098c16984830926062219fc2d30906062404483c905a6120c1318019084e40ac73b8183067e0dcc07686a11fea1bc41cf8e9309e6089c1518f330489071e27081c6867f022413183cf0792438a00cc013002200646af833e86e703b435084831f0d022616984830312) (q (ReplayFast.packedGroup 6 0x1d7416c8a810ab611ec1d642d9944608744df826312f2069404c825f14563e0436786e1218a299c1b2824908ee43e2124c365007629e404489bf0202299a10ec03b003229e201dca230492128410e887b150226fc01d8a7d04c625e416ac3a91efe064c1c08792807708745408249137e00ec511421d944609244df82d5043a29f412489bf000225e416e8f3a843b09244df8a2305ba0b6453a826312f2288c12489bf08e20d14390873f218a097c51580b1043a293c682840a85b3098c4bc8a23049226fc238809302960bac24e80b105b10bae12489bf14460b7619b8eea84930004511824914fa15644bc81a9012e0b7417584a88607025c77382eb8f261d741d642dd88d2299a124c26312f206a412f8a231456025c0588f810d9a15a476c8797116a2a048d98a7508ae3cd43388249041608347c68a4e85b3097c51542d588da299a01dc33d034e11cc2ab803b0cea10f211bc4ed162a19a2119c6a307de18bc33141f989da2c54894402383f2008c11b823318890b3e3c1878d0f11038e2da85fa80eb038c03a42cb8afa15ec88342c5961a07540e784ed013a2102157d1190aaa172a0afc15f21b50a6e000840285333a642a2884a852738b46ab823719650a1e6808dd5053a0a1c6a0428380021c04223427f8fc208d43f58d72846b08d43ec40b98172175a13ec127219905a604a816884e3163c3e0886884df0004043424b888a0d6a123c29b0532345211fc47b047e0d1438b40158c3e184c00a422f8026126c82f900681f703ec88e41998502066429a422b852629ec23a8a62843f0a0416a416182c207ba10ec149041a0c5a018c0311a5a08e469240058d2608743e780050c0a1f9433b858a843b1a4c3dc87e31f95086633d8324842f0c7c03542018032029a0fdc69909b507e65f88be1046a2fa200ac105002a197a0f8c459153907964be8a97150606a4408806a83c318cc1918251020907764098264839700044b7414f8b6e072c2ea81dd04fa053c8508d5f030107760a98f8d0396175425d8f2d09a61e9a0ebc56d0e35072e0c7847e838f0eec1b641bb810a06ea0dcce93073e0a8c27941b187f63fc41fc405980b207ba01bd18f024e00dc294419985be00aa0cbc6190579060e21785da82d3025c1ad411b81c641b207fc001134101e63cd8a990ab62cc200cc0ff07920004213842d096606c40cb84ad02d2046c2178089003204b45db85db01b2060c0dc80dd1f2e09dc43081990cd607e403c8fbf03ae13a42d441999d8e130c0cc41b9824e05641c18eb483333b1c2dc812e81ff000421683db04be03fa0c1c11b095a062207fc11b095a062421681c702a2054c0cc81b9095a06c408d818300020f6c21384b3032e02242948eb5043a00fc788815907a62edc2d180ff01b2089c3a041c78372000421683db0802404a0dcc4ad0236462a0cbc38906ea0efc1ed857d032d06c608d91cc80f3176c03c802b15fe0d8458d41978d1a441c1fd4169895a046c0c2842d0966109c044815302aa091c08d8189026b0004248411b827a1c02076cc591ae20c5473040e98112176a029cffd0002263c029807901da06a407440ed80f2014c57a8001131e0f3c5788a850d320f142d18aeb012e26642b487971e6a114c22b846f15de0b3c57b40e9879e2bc203cc053085a2bc457a8af314521454000898f0352014c03c8ae305ee453c2148aec80f32bcc8628af708de2bd451485150002263c2aa91ee80a700044c7805315d602cc5748af500f22bc4000898f03520d545144079884e2bb45748001131e014c5758af514522a140338519012e3cf43ac80ce80a7014c5788001131e2bd434c8fd50f2e15a45148001131e2ba40338efd1509014e02983c915e5014e5db8ae90002263c51480670b1214ac57a85130e02014c0448af70bb6443c09f8c5c80a72ba4000898f1452019c4ec813f188604f42568bff02d23152026c20b047501162e38e168077155c851403185ca31b2005c00b210a046a005c13f023600ec06e8135105e380c071838706a603b4029813b008a0134751800b0976151473e82811bee36e46558e0119fa38140b281b100f20d3401880e8826b046c06e803b070e03b409a8197217903a60748846832f12ec0cb81fb11861a3c4258302832f369c6448197074a3a8c6d1411b827e046c21f84dc823704fc36240dd81ba124a039c0731ffa176a039cffd010201cc81e822280e7000404084910372029c0ee90131f2e405c00081b90102029c24881dd014a00dc7b88f170eea10b40008d5f2056020405280730e9e177c05380910236139c1f5411b8282046c78b84cf0002087c8098c0704ca0dac12b8349030a090433d82c108a64184133838b1d320ebc1d5875f0eca1d843b1877f0e621b5c3cb87bf094629ac53c8a1f12ea29ec53b8a430bca105c067880107260b620e2c7c314ba296452d800112e206a40e284a90f2e28543dd882320e619d4363876e838b11ac52a41ad88e6069c7bf8ed72389068e799919e833f03e478f417f821237c41538cf282130a341478d14820f170c1f74103876a0dba076c00101d903f618283951cf903be18282c481cf039c0778d5d046e38d2077c233047235da073cc7f20d2335a054c0a91ba608b466b40e5852e0a0c14c8cda81c326f40498a20800b001432740df8dd21dea06bc305039d) (ReplayFast.packedGroup 6 0x2d40c484b11819059e0158365048a2a444be8a89152e09a40d490e5153903b66d486ed081618cc1ad848d0652176c0af80ed02cd06861ef81a104410616159903e82f702a48f6403980d200e20b1c83910161e1a06fc025146a0c8427a40cd8b46474a056c1ad092900965328025137a006453b80ad14e61154000897703523ff401d84a70f2a1f3c06f8a7f1e06431417782ff1476033452240df94ca00944de801914ee02b45398455000225dc0d48ffd0076129c3c987c506d619042e282570c4902b60008977004a26f400c8a77035201a4532815501be29fc23586950302024445a87930eba00b451e86bd0a0e02b41c58a4d0eea471a06fc15509020612012ca65000225dc0d28ffd0076058c52680df14ee11b425387930dc200947b182111475058e06f8ffd007629941238a3b0b9204040fd8a6d000225dc0d2816314ee0dac23684a702f61e541798779148a103468283e307ca0574539424783f629b45328163218a29fc06f8a77087229cc247834283f7109c0008977034a299453b846d03f629fc1238a3b085600ec1b584a70b921e543e786a31a0a0d2452282ef21b9091e0fd8211a18a29fa0fdca77000225dc51080e188e60b5206fc02d01be0cdc0fd40df94ca3ff401d802d01be29fc5db8a3b02021fa206fca651ffa00ec0b1800112ee038403790c514761724080817501be103a0fdcbb7147506b613b8211115d05a605881fa82a3150c28f40fd9422284c50e8a0f143217bc31d40fb84461302064c42907f900de18280fd001a22b2016c0fb06b603245658ffd15ba1794000898900322b5c0d48069158a00b456f803720fa3c3c071818905de05040a890ca81f72b14000898901922b2c0b18169048e2b5c07d8adf006e10e40d68ad306862ac2123c4ad02c60004053898902d243fc56240fb800226240d28ac501922b5c23684a50f2a1f3c8628a991a0a3c0c7fe889705de03ec56e421788f60d12064c0c9084e2b5a07dc5c90c0d032656280c9005b43140c78f0315322b7417782ff005a41ea064cadf0192085c17780c906b61a540008989035212ac3c8873b048e2a6407d8ffd154a0a3c56e421786b62b7c562821706160c1456e8ef11531085e34a8001131206a4255879108561cec56e8ef121ca2a6407d8aa4819300044c481a901920bbc18582ff15ba2a948728ac4819301a40008989035204a40a08ac5085610a4030876b15ba2ae410b8797012215a406980ad08b62ac4510832f0316032455240fb9d5e099c1398fdb1561032654c80c923962b5a064ca99158a1f6c44c8a2104ea3ff4269845b15ba055407d8ab115a61f7c56584290e4e2ae41ac837a806f2b7c250848f20c600dc7fe8adc806f01a40d480c905122a641828181006e2a94872828f85ea2882144c0690bd20cbc5528ab105fe00dc6d4424786760a4a115c20503fa0b5a114c247051108767de82ce838f2254436406f80de071c0448453043a298c22b810314c1087603781c70112114c234845d020629c20e3c06f003208aa081c15501c701a40c2406f80de21fc4db847b14d101be364806f08ee298c001c06f08ca11dc53082ed00de11dc216842f0a5605ac4f1800280df1b244dd842f0d9226ec037842d136901be01d89b708ba26e436489bb1052114c86289b10b920a3c1bb84270d4218c40819077045201bc0718615206a071c429410386ee109c350810304d60ddc10e859d10a5087608c83e9043a0edc285428f85b209aa11ac35b143e069c000896d091e137c50c8235051e03440c980b1226e283434d825f14410a3e2b487970c6a0a3a149c69509fa3eb2147cffd007508d608090c5141d087e058825f1419084e42d8c4c83e320341cc41bb8bae07ba0bdcfc317fa129a0bcc109116d0456084883a822716dc404410d821a3454680828f19ed04360868ddf054e37c2086c28d052902f63518ece810f00041ee4069821a044c099813d00d2116c05e829a80d304cc086811300d203cc05e813d053501a609e81130026084c14d83490cfa01a40f38ef880d30b4c08a8ffd0bb604f4809815502f205ec0348133233e043408980191f3e351c1b283d503e2474c1c6808701ce06ec30091d9046a39920f8c2f103e1021e0aa817902f60b4c09e8069026604548cf810d022600648e981bb09961e2c10f83d5052501a6188830f022a00047fe8f03202601a4043431180920c3e09e8282861b176c0af815b1c5d0bae0768e6685bb073c182901284bb02741eb41b384ba06ca0f0c6a303c1091e12383c681170e8404541c78a02071a165c4e9188106be0cd81ae84c7066c2f0421184c60b2a0d9c1b30e9104e61d08138836f06dc10842d9827e2072125c1a51f21092640480ee843b0c248dc410b8216092a04cc169131602644b5410b82d202644be4003a09e08743808bb700021aa426f8cb500060e6421690e3018a161416f8ca5051a0a2c63481a318f5000e827800109be32d45db805d176e097c205904f0792168c669800302163f141cb421d976e00044b789b1012a28d423b84ad199900ee51182d914fa156410e89bf013200ec54090c514ce0d941248477075a0cdc7458174807708744df800112f2288c16c8a7d0ab2026401d8a79067a11ec3498ea514ce1f9c5db910d06c90b66511821d137e0264131825f12f228ac0d28f810d9e)))) (q (q (ReplayFast.packedGroup 6 0x27e40168001134603845b7401f867a0cdc00f8b748093114c01690c516360cdc00089a3012606940248b6f0096064c06885691ffa1e5c2538b72809700044d1802d01261b0a024c453218a2c6c19b80011346025423e8b6d029600044d181a502e61b942b4849d019e02cc5b183c31696019c0124029a18a2c6c024802916dd012601690c516360cdc00089a3012a11c4659401180222b12014c0250002268c00c842d085e27e45a5816b16e6019c17b88690da21c1410481bf1589007e8628b1a80230004012826504820044781800701122dbc3518ecf16da115c00089a301122dbc0d48f0305de025c0c782ff16e62cdc34c818b1e6a39ec5a587950f2e10a43bf87310ad22da44cc914f1fa60e4c7b24011804a004458d80011346025c5ba8fbf067201c438b879900322dbc0d488b48023431409680011346025c5ba8fbf002232dc1998b4100d236a2008c00100220f2c01f8ec3060a14a405284bd06921c0478780bb010619ec1178484802300042498fbf16ea46845b980250022356c1998b4105d20c1459b82f51aa1004600084911f7e2dd4008801916dd00468d08b730d22009400089a308de39ec0ff81f504060c142678d93234a3852005c069028100260348300800f3ff409e82ff000247ac00383050b46201c02483db0112029c3cf85270d420984132844b0b0a031418e80f703320b4406c8a350216002c26340078b46000402483e0800704f4001801f000e097c182830b026e0024591822080133a0c2d180010a52474a001c01f002200a400c835b060a001c741800904be1a9c17f830b000204fc09b8427207e0464591837d0a362cac7a68529009614742cd83c9000615043b4404b9fee196423e83c9213e45fc082402984be0c1417f80010a1a1e9c1e491068023007c182830b0bb60c2c00484330002001c094813f0a5204a4000830b05fe0c14004801f000e3a0c12f86a705de2c8c21082210b36232478f81191e9a00443538029020a150432c818906b6147407e40298bc610742e88168803f0c140038e830012097c35382ff06160004009801f0052012c008802b015a014c02781670ac218cc2af85970355013e01580ad1b520d6c076815f061a013c68a4053809600a418286a705fe001c74180010616002400f8011005602b46d4835b04be21c409b813f05de068402d816700a647dc05b405b8056165c2cf8259016e03e4029c03b1172287a025c137001204fc014801f060a001c74182ff06160bbc0258e8304be168c353802b10e2474c07381670442021440b91a906d1012e12f800106ca03343fc8221010a14ec8d483690466138a014c0070002028a00fc0010032029c09f8029016a006418280071d06002412f82ff0616000400f85a323a618ac1e4820b12de289c4d8805b1465007e741825f0d4e00ac056801f0b3e46a481a91d30636139200fc25f0d4e3a0c015887100960da4315801f0b2e1482025ce830032012c0b185a302cd012e00c8001101e047a014c019060a001c741800904be1a9c17f830b05de00041ad802900a600ac13380ad10e2102c05a80b70a0a284410f8a1d034a052c0258427143502de6cc84c70b7e220c0b2842503fa2fca05ac00901230c2c8fb405386ca283c54681db073a146478a875b17d900a600c8305000e3a0c004825f0d4e0bfc1858001093e0be40cd91f70b3606641b28a0f151a076c08585191915001e09f800680230d9426a8a0e800f097c17f800d03d2004400486a7060a0c2c2c48001005202d412e81d1175a09847448b0d097a09ec0488053000e02a60bd80a91971001e00881d1097a2c347448261175a00340f48007016d031e6da822d194d02de40b826907fe037a029c1d109762c347448bad04ba02dc08a80c7007617c42e48b2b00a629240bf820d1b61031e5d68e89022a2c3413082c50d160a9c67c40918022074425e827b04ba00340f48091016e057c08a826907fe031c01d834b158d031e2e48ab51432460428c8d86816f37c40848e26812302441b240b5827a00a40214091941e2a340ed839d0a323082014c483018e00f421382dd04be0bfc00681e900220024353830506160bbc00091f70b361484014802b07a62c8c7ef80910cb202dc08285d10bc602d40c68169956e2ad483d8aba816b00ec52b907b14a9024616e869f1f1618c409781b8805347dc048800d03d2003c1b28029016a063411e904e82cf1a9c01583ef015903b62ed84890056102c05640c780020804004830b086502d651c896f02d2289a014c365073a0792004c3cf06ee097c353830505fe0c2c000813f00120b7421180a70922357c034842903d200a42cc87390a42185476f802b06ca06740298a9113261abc58c402980020bbc1858305079e04fc00482dd0846029c034842904be0bfc24881e90d4e0f1406381370802104c0d0845b1db60554014818d03720912014c22709f1002609e8049027e0f3c1bb825f0d4e0c1417f830b0b120bbc00085a50b3602d40e88e83175a075426b84bd002200a42148f010a420024076803b02ce45b442b82e119d5059e02989730d5e298a076cb0d03aa001e162868b000d002627c834b152246040bc8008816b0f142cd85a5009204fc1e7825f0d4e0c1417f830b05de0004214813706fe06848e984f901da02b40b383d30232206431881eb0cb2) (q (ReplayFast.packedGroup 6 0xd9454b825d01aa2cb42ab809905de075451c84d910f21ed4093873b069219f477c8da104a6093413380f30286039c580845b20fe277c1b38b2481cf0ccc7ec40d58a5a026651c8a9704ba156404c830b06ca097434b851505fe2be443c87b90f9e436204cc0d5013233f461a825d03aa28e40338b0902b210c42148af906ca2c8458c86970a2a447c3ea87cb0f021cbc20a8fd3080e07640298e9103a1026612e8ffd06ca1a5c03489df013207542148b210bca28e428a81330c161f4c3dd80291d962c4c57280c508be0254655409983aa035461a8099161103561c382048133019c51c406d8b8a039a023d0bb008e01b200ec4ad00390226827883e803b08bc5db86a1003a18cc7c480d50cc90076044904f031e0af43808007027a04fc11b866904d6046400e821f02b20584315851d06b500760ee86a1003a1c040038669061208dc09e8089209e063c15e89e304f20fb404c842d02d611dc0b741dd8e0204fc09e81590e02001c13582370112413c0c782bd084e10b4122827704fd070628c80508273040409c40458a2a0112098c1dd012604c20c3c7a1025f04bc01a8186825f1a8c06f8373225204bc04581de830f037c7c59163017a1a8c189808b030d04be06f86a3017a0dcc09740d589d603542c281c085370c142c842958122155c00140918006297414d830b16be14540488295161e0a4c5ac801913e6388c19b8abc85370a4c3808b58852b0a4c5db8b58852712841024291860a0a0a0b3c17f0a2a059a05dc18f14f5014605d80248007000c028411f8006047a052c003014900460018010804b000c012428f80062e0a016c003005902ae00180aa80f3000c03c41c580060712144c0030595027e001809e803b000c00e420d8006083212bc00304ad0a1e00182be850b000c7df416f800605ba0b5c00302d509ee001860c84ef000c39b41e38006078a13ac0031ddd09ce00189e084df000c57d426980062c0a132c00316ed09860018a0284bf000c5bd4179800605e20b9c00302e504e6001813884bb000c5944131800604c212cc003166109260018b4283e3000c5bf41dd80062822043c003170100d62568003010e0ee41da82590492197478181dd05be00d40f841dd80060acc0ee80351e3d096632e8f330cba3ff432c8b231d4606cc781424980060edc8a9847d010d091e1ad832d06762acc1f78ae082972b843fe814a84870fbc35182ff09290816001833e83ef000c04341c790da07dc0e340d3840a230a00ac4ff1d0e13a40078014815f02bc069401f858e007a02fc05f04b508961128c0a847f30fc1018e22847b069c81742338b620fd2117c0030731046e1c3811a840b084c10280ac843b087424786dc845b080c6d242118ae2348a0dac515211a43dc33b81b483af1794582819503ad00861d08020822b170c08a41df80d2060205ec0df0179030619a80c0834f01a40ef419f9dd2067a0d0c1a7034a06820ebc1d71bc903562d1844f0b46035410885a304dd084627585a304221022113c0070e0102666518c67052231e202fc43b0be5004e009805e8003000404c401580260052085c0010215077600081dc829f00040a742218002214210fc00109bd077e00981de8423004c23041c180260702106c001078108260098450817f004c05f4201800220920ffc0010bdd07ee00985ce8143000405041f38002357a0f5c001200d07a6000899283cb00044cd41db800226420eac0011329009e0098026837300044c141ad800226320d5c00112f906860008986833b00044c54193800225fa0c5c001134d05fe000897082f700044c04179800226920b9c001132d05a6000897482cf00044cf4165800226120b1c00112c90576000897a829700044d64139800225a2098c001135504b600089a881b3388c1028c3e80a7301c0cb8053187a036460940539b2a014a046c08d0892371a08dc13f202604fc08d412985022c5208fc37f089d029e0008069014d046e000870107c104161488d008007000c80940519ffa0414380801116b601444f78b55023604a458590c516ba171424b8b3f05d2047a094cb5b02360bdc012411b820a046c7818b5c823704143808b5b0022171402889ef16aa069c83e8ef1092e43942f18b0b167e1b4c59a405196b604140088001003201a44ce8b5522be06a408d8f0300a22d748728b3482372d6c08d811f966a0bd4012411b820a01a400c915f00a3006408281310236000455c805105b20de48e94105860a04144f78b0b05de00440008019133a2d540d48ffd05fe2d6c59a85c921ca179c5ae86070faa46cc3cc8e6d16a504165858105066e00b2082cb0b0022040409e8d0081fb0bbc0348f1080a301441268eab20dd03e6140815e81ef0c2c38040ed803201a48af40e5850e039467e82a3051a34fa06fc007103901de03b8d0081b307cc61240cd91461dba010c1390041031e11c80c68177144c28b803a816f090c45e40b585b60d1c43840ad903a20ba052cffd0509028e0bf88b680b705742444053a2de200a027c04f00a634541528bf280a70a8c1538c12809f340421b82a91811012e2aa846f23dd012634c860517fa3cd2014c5730d2e164a00fc2fb049100460248b1b004a00444fc8001134600b401481bf003e08fc5ba4049976e43140258b74805300444fc80010092029c014404b8022) (ReplayFast.packedGroup 6 0xf4404c80df01163a2406b8305175a0744741822f0c8600e425c800d01460dc485580c505bd022e05583d1001e00ec0458d990472413c26340ab807601ec18282ff00d200e405080ab175a3fcc05140ab80f6006417f80ab07a2037c143862a815704fc03dc07b023603b203dc701045e00ec8fb800f1e06046c0108c070542203403d86b30262155c0a540a180e636a204cc11b040a03dc04c801d052a47dc010803a8133081400e8091052a03dc01d80990236017a04cc3d101be003c8bd83050131027614e8d0080bf037c007809d060a017a04cc3390071022e06f800f07a2303a02fc0390672195201ec11b052a008414a800302fe1c0452b871b0f2e1eec2c791f10389008606f800f184620ca007c00f0042017c01e4037803a060a007c00f044e003c35481a3057600843808bad006e0c1405480390113045404480c71bc208c46d84089822a327c1538c608107094c3d3405f849a08ba007c05f0a1201540f6800f0419017e00781f70cd608ba010c021060a0084117825300be09540078083061602240f5811903dd022600c820c81070bfc010407f8582039401c402180be008406e8017a09e029c0398f71002d017e010822f014e01cc12a8253003f027c1a3801e804308bc12980731d8612f425c86f1039e00fc1e5805f004201fc050811101de0ecc09540218796073c117825304aa3b0c25c86f10576008402c405f845e094c12a8ec309721bc40e7803f07960aec09a857f03de00860e480ee803f066400f8038802b03bc01c400f801e037c25a822f04aa094c00a8bad068e474c041904f026a160c02f80ab0cbd005600a822f04a6003c25a8021162a13bc7fd82b7001a3c0c2eb903d03f607ba010c0df23a6474482780a700e6005e03e82c1099e044a00ac0cb001f00841178255001e0054144400f8042003c7418305069200840078e83060a12fc25a80df0ca602a40e984bb0972022c11782530cfa005c0f380f51b41005e35186a5097e037c25a81ef00b2005c751839b20fe022446186010ee1003e010822f04a6046c25a800d001e01040ac859103de03bc26188ab083d022e010811b001208bc12a80d7068e0a6c1718e8901160602010c021013102ae2208102813312d401ec0df23a5008604c80831d7200f409a904f013e3c3c8c583470b060084079409981063ae401e904f02fa110404f8347036501f678180a723e2073c0554073814e00ce0398ec3007e073c25c82e9013207ac03d8033014207bc193807d0d0a096c117409980e6073c06b82e91d8612e401f811b02a60d2402c867f045e086c0d34073a09e3e5c256807280ef45ac444807680e701cc8278153015e1002039d04f02a6026404f83490cf601cc19340b1849e08ba057c22f018a07da055c5db013f14d41648038813318cc35180df0cc6413c04ac14f1f6501e6174803880eb1a4c23d833d042e1efc3f38f5080c30cec711404981ee007401c84ad085a04f415e85db0092019c028803b222e396a024c0f7003a176c01c8091067634640b58e22807300e4008804900ea0f0c07b836500c21a4401c8099003a027c58880b30ae61fd400c89da80eb012407b836500722c1c2898099003a28d4033801913b6027c1384061816200e6024842d0072012407b8079222600748f585db23ee09dc0558e68807301e401c804901ee0d9404a85132226018400e85db136247dc23c80ae8073012407b8365012a144c889801d0bb6026403391f718ba12b403a80390acd01e60308049012a026400e809113ca0694067810b00f23e4204ac0490032012407b801d04b2444c2ed827308f20254216804901ee0af413b8e66812b0124380804904e6007412c84790132069407b911306ca1a4435482ff012a0304134848d20fe47241fb82992306188204ac273012a0262068c5e52249033e024801d147d02c6024801d163d026602480f7039602641b28173009200740f285150e0205dc1778e230c9619248698878813302c404c83648163072c1b281730a2a0d940b98049003a07942aa870105de163c3dc87b70f9e1f14264870b0b8a07a2057c4ad1ccd0266024801d03ca05cc0d585570032058c04c81db0a2620043db87c5099a07a204cc42d0091018600c80498092283c04c81ab035201847fe83650a2a4674058852d02bd018e03180ae816301840248099035606d4507406b8bce0bd428a862280c300b4024c20f016205cc04b8025013206a406f869900c209cc070847104b23cd451e8e7b1e061e543c9819505de0bfc39886e104de3d2c2f3822b04d2041c02440618d3205cc0d4806900d61e543cb87310f9e15a406780d100c206540ac826f0bce0bd4115860a8163156406a8453016221cc071815507a902c6073858f0f7e1e643dc87cf01be035422986690b86063c1b280b101321a6c8ce860910fa0e1c07e816281cf063c1b2851500de0352058c0d508a6037c058818f0cd2170c073827703b6170c1b2919d0131039e0c783650a26163c3dc87cf0a5a1822058c0b1013207940488ffd06ca144c40240d5813202c418181e5031e0d948738515039502c604c855701620c0c320870e816302642ab91190f2e1eec0e58879041d026604c8ae51ffa039a04cc0d5165a2a5c04c82ef04ba07542ba80b10fa216547bb87b51602277c76c834902a63b9433d8afc81cf))) (q (ReplayFast.packedGroup 6 0x21a2018c047002e0ddc8fb8057176e00740d6802f80c200e2014c017003a0ddc8fb8057144a2edc01c8029008e0182014c01906ee015c1ad40279112219a011c3770521007e2e2919c801f003c04f401786ee0812009c5110aa2163a007d18d00fd002646182030425001606f8429003e01cc2188013000a474c1c68347045e0c1409e82ff049e094401c84010332054440c40058026007c03980df001e0e1c00b83050ca60d2400281330e9a010408780850432009c0cd837f0be9001600f8017060a0e1c1a4867b0932431400284a10012022c01480c900b5005e218801f0852037c00b86a307de18cc68281f91031005e009801f00e6001421480090f42128406f8fbd091e0d0c0d880ad027a10141428201199d004e00f82ef001e0e1c1a48017004600a4099802f200601ec10c80850082066c0ab8012805f00a400480050942007c781842906860ca400783490cfa3be403980df01e21ebc8e9829f063200e42d08117017e07da014c01f069219fc33d800509420e1c0458f171ee20324193808d0419008e1778f030012400200bc2ef003e01cc1c38197002e008c1a4867b003e10c4781903d163a176c0078387057204cc08b810f20060214009c37f0025008e1a4867b003e10c478185db032e01cc06f838706ee3c5c597822f04fe09040114017802e0362010c34705bd007e1178031000a12840fb4005885a001400f843103e1007e0368387003e00bc19e85570052017c1c28020805f0014036842d045e0e1c026809300a6019401c830500de00bc028406f801e13141988ffd16890196117800f070e0cdc03283851b310196007802f014a21aa029c04d0126003c03980a500a203144354051801e0c14028404d8316063c096401f800a01b4216803b00de02ea002c06d085a007c002806f0049001600f806d085a08bc214800f070e001401c804d002205e418285c50126014c0178051814a1aca026c557060a0294010402981be003c5934005867a0bdc2e380290aae14540024029867a0044132817908f2040406880930dc605d200fc06d085a10a400f8011010e05e401290c50126069401c8337037e0bdc08085c9055a1cb439586e70e2a05b47d781750476052412f84530416186c124401f80ea1454036842d045e10a40048387009a00e4862812d012606940288b65003e00a2028c305001e0e1c406838500a2388a014c02916c9013628a800f066e06fc17b8c3f00fa08845b380ff0bca0694032862300e201343e6407d82021724233860880e30bdc0df83370a2a179431187d50f9a1f5c3e986e70f021c4c39487070f7601c410385530a9601f4080802916c101f60b682ab055a06440a281470b5a0d0420b40758bfe01b4216842901be05a45358a7b03fe024c2f290c514c600e408083370b9201d474087d50dce05d40b68453029247a45254075a18a341440f406f8aae01d40b4406d885a10a400480df001e0e1c4dd89fd086228144fb806f05de0bdc17a803913ce43140ac82e905ce281c05382b90cc201b2037c00904c2145434b911f0faa1f2c3c0872f00de01f47818a0680fb037c2ab85c50042065c70c406f860a0bfc01c89e7227a3e5407589e904ce47244ff401f81663da200bc0df001e023c3c2400980ae005c00f8387060a002200fc01700de037c02b807d23a608bc127825100d21e84050801e80fb005c01c80df162a07448cf84bb097a028444c844d0ff602240544017802e025c01c822f005e01cc053806f00fa026412782510102088c0cc85430465026600b807d007208bc006838700e600bc05380df001e07cc04c818d032e3ff40f18826813300e403780df04ae0cac81f85a6802f08bc0068387005e0c140538017013d025e1a3807c80df015c097801d0079015e006822e807b08bc27d81f680630034007880d1de613ea017c00d097e13ec06b870103ed003601e800d0bfe037c8fb8047050600c40178e2301be0c1406b8bad1d1200e432b88be807b00f40378294807f0c1401c403d801a17fc8fb800301be00f401c803f00ae14540df8e151ae62eb474488be80af015c037c01d0409015e01e803f00720034001869701220ce42e3805714a63f343dc814d0f6d015e0bf800f101a082c04b806f023900fe00685ff23ee037c007803f074e205201fc11b184500f600685ff23ee003c018880d176e0a82018c09905de00c4781803c80630264177811b049e003401880a700e600fc78b80c1173a1dd4261805680630bbc2ff803100a2011c00783490cfa3be4781870101be0024421864306b2087c01280df001e334c64585571382057452381ff059a075c6528a6f035e1dd2028c00f0042301c11c803f0d65011e2ff81c08063388c06c80508047037c007802318be011c1728030807f00fc040823c813300342ff800f013212dc4f184328133093c04c8401060a04f41318039014600ac01b8204814700e458a80a28133093c78180ab018e00f40578098818f037c1c680a700e601fc089809e81573c0c12780df01560e340538073115e01fa055c03d039e02660558098818b0cdc01c40af84a23b0c0408073109a02ba060c0df044902be00784bb039a03ea055c0df1089026606f811b0c863894658811f076a1a02045c229002900367fe800c80f70b0c6a38038809b2034389804c801b01ec09f807b068e) (q (ReplayFast.packedGroup 6 0xb40018023070e0564006871b0f2a1f3c781802d15c2003c512400d9e062b6a002c3d10009002606f800b000300041c3800300463ff4320800d004a050480d808b097a009a000cffd01be00b40018001009247dc13d8abb000a0bdc0228129001100360018023070e00940ac80f9003e0042001c03f0005002e0bb800480071c0402380a50032006c016800b1ffa000c28281ad033a145400a819305ea0aba001c017005a06a438d87950f9e0054014800308520034570800f80d62aa2006c02d009600b438d87970f76004c0d4856900c61e54398877f0d361454287800d113a2a9c566846b024210547b285ed04560f9c859826d0a920842005c01b005a3ff400b801d001e14140d6819d02f6301c28a8429001606e40b2835b02b617142f281a11e35003e00d8ffd003a06a40148c07043a002e0058021008201a4091800e805300b4512803b143217142358257019900761c382928037006450f802d00363ff456c8515002a2a8c17a8e08802b046c00a81590cfa068a00dca1f005a3ff400b8ad9156e14541c3800905ea2a8c03c801b1162388a00ac11b02b2005400e40238502008a013c28104f9009614087a0804306dc117401f85020bc200ec2fd0071006e26780388033431401c4015856a00e2004c0091a9d00460048d52800b04fc0298005007e005406b80110032063c02b828100d20bfc6d48ff3162a09ec08640198022001402b803f0502006a00ac005007e004400c8057031e01a400a827b029e0fb200cc011000a00fc14080910032006e17f830b0082030a00cc009052a0ce46ad4015850244a4121802a8023004400282048023001401f801d012203dc1408057005e0cec1ad400d8cb600b2002c387001a2eb400a8011007e0a04011800d01ae06040aa88991b5200141408023003210c417f801f115e00c200ac03f05020094006c005007e0a040118011002a006c30e903f003a02f404a814f001a007e214803b143a284c50d8a1f0fbe286200dc281004600ac00280c9004d005601f8281004600540088021005612bc02a90e10ade00240c38e92802b00fc140802300221f6c00f80290c3a03a40fb801b002900a644c8da9050200ac17f88ae803f0a040118189004200ac30e903f01d200d401e4011a09e00a45d682ef007e0014214842d086200cc1408023003e00c4064834b00220d6c5638ac11586068443a4033807628641ad8a1f143617240ff86c0805300fc14080230086001401f82810046007c09b82ff0052032401381851ff247a41bf8032804f009c03b8a1880530bfc21884290502008c006802b045e40fc1be81e100ba00a2019c01d006a196410484868063043401881091be20a9c44881fd17ed00c661f81fd11423672013c0091b32009c02781c703fa0a9c66c400d801236641f6888d051a0032014c0091aa9007e01f8281003e008c0108029004a00aa014c3470c3a176c32c82ff0c3a146c2148028803f00fc140801f004b0bfc2c8401f807e0a0401180210056187401f8281004600840158429003d008605a825304aa008200fc2ff06fa0f4c257809b033e458c2a08160802b010c10a400d97e607f466c400981be0054004800d037a065c03d401580120054012806900c2029c10f8f03003e0d5c12b8cce804b00c400ac009001a06f403f4009802a009401c8307004a0af402d803905f6003401880ef001204d486281ba8013046c0de80b7001200d405c903d1d460162018c01f014e0022012c2810046017a004c11b0011005609e800d004a065c0288014804b00fc012804d006615640288281001a00dc018804d0f3a0c54102837f1bba0a8c67a4061885a10bc024405f801a4774018819704061e72026c28b020900ce0068de1054633e2018c00d023630fc151828b17ed003600683d1070a00361178031000a0032018c22f023600cc0268039068e018402f8065006239cc1588255110500c601c82a31112020c018406580c200cc16d805a80c300cc026806500460182032cffd00920bfc3d38ff9113602c477a87a080c3014401c405f823608fa018c11b037a00c2026c3050067013402f82b90b6e08bc08d81bd09a23eec0ac8123024a0d24007867b0066010c0e1405f837a037c08d82c9014e007c069870101be046c0de82c9003e19a45128ffd14321c74024803b06fe1714175404d8046013202dc05b03ea08b202dc11b110d00c601882030a05013601c804d19fa0a8c6fb405386160002028c1bd01b501260008048809b0a5c04e404980ae2852023c00500ad010603480a08063338c67681f517fd007e00f842d004643141e6401f80d212b400f8001031e123a00fc4ad004643147fe80038122000c02b8abb04f605ec55a801f156d00be0018e23187e05bc024816680470c3c2168431000a04f401c80231e061e840ad815f053e38bc709874d08c5008e09e8f03004500a612a881880470e142168431000a04ec09e80690f42057c06f8039233e08d470682f7048e1c92000c023002e006400080230076005c00c801d06ee015c014819d06b60a3c125402986ee015c0164023802e006400e837723ee011c0118025176e00e417b82750022176c70b813f027a317468a80670271008e00b801906ee015c1ad80310052019c023801706ee47dc02b802300720bdc0178427003a2b3c0b887d50daa) (ReplayFast.packedGroup 1 0x8e00040018007085a0012001c7010003037c005800300023c0c0d6400381be002c7fe82050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23785 : (runProg 6 (evenMask 217) (s23785,get4 s23785 0) p23785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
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
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3986 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z5186,Z985,Z985⟩,⟨Z2135,Z6748,Z2135,Z2135⟩,⟨Z3086,(R (R Z7643 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z226 65),(R Z4266 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,(R Z5312 u84 84),Z1288,Z1288⟩,⟨Z2384,Z6917,Z2384,Z2384⟩,(R u127 Z3251 127)⟩,⟨⟨Z478,Z4494,Z478,Z478⟩,⟨(R u96 Z1427 96),Z5528,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2632 113),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3501⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z4789 u86 86),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u104 Z1851 104),Z5870,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2849 127),(R Z7321 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4040,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u86 86),(R (R Z5205 u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2241,Z6776,Z2241,Z2241⟩,⟨(R u108 Z3117 108),(R (R (R Z7693 u34 34) u94 94) u98 98),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4308 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1304,(R (R Z5345 u86 86) u106 106),Z1304,Z1304⟩,⟨Z2454,(R (R Z6961 u34 34) u98 98),Z2454,Z2454⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z531 15),Z4588,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5573,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2690,Z7175,Z2690,Z2690⟩,Z3542⟩,⟨⟨(R u79 Z753 79),(R Z4885 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1933 38),Z6184,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u88 Z2900 88),(R (R Z7356 u34 34) u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4168,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z5237 u84 84),Z1129,Z1129⟩,⟨Z2329,(R Z6835 u94 94),Z2329,Z2329⟩,⟨Z3177,(R (R Z7742 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),Z4362,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1335 u94 94),(R (R Z5397 u86 86) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2529 113),(R (R Z6997 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3352⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4684,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5690 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),(R Z7216 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3603⟩,⟨⟨Z878,(R Z5072 u84 84),Z878,Z878⟩,⟨Z2029,(R Z6452 u94 94),Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z7441 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3832⟩⟩,⟨⟨⟨Z141,(R Z4214 u84 84),Z141,Z141⟩,⟨(R u88 Z1218 88),(R (R Z5293 u84 84) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2355,Z6888,Z2355,Z2355⟩,⟨Z3224,Z7793,Z3224,Z3224⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4420,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1375,(R Z5417 u86 86),Z1375,Z1375⟩,⟨(R u49 Z2548 49),(R (R Z7043 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3452⟩,⟨⟨Z669,(R Z4751 u84 84),Z669,Z669⟩,⟨Z1789,(R Z5819 u106 106),Z1789,Z1789⟩,⟨Z2790,(R (R Z7249 u34 34) u98 98),Z2790,Z2790⟩,Z3675⟩,⟨⟨Z938,Z5112,Z938,Z938⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6714,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z3017 u106 106),(R Z7586 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3996,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z996 u24 24),Z5190,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2155,(R Z6753 u94 94),Z2155,Z2155⟩,⟨(R Z3095 u44 44),(R (R Z7649 u34 34) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4282 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,(R Z5327 u86 86),Z1292,Z1292⟩,⟨(R Z2397 u106 106),(R (R Z6922 u34 34) u98 98),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3257 127)⟩,⟨⟨Z484,Z4504,Z484,Z484⟩,⟨(R u76 Z1436 76),Z5547,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2636 113),(R (R Z7128 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3517⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z4796 u86 86),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R u108 Z1864 108),Z6032,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2859,Z7330,Z2859,Z2859⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R Z4122 u84 84),Z35,Z35⟩,⟨Z1082,(R (R Z5215 u84 84) u106 106),Z1082,Z1082⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z6783 u34 34) u98 98),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u63 Z3137 63),(R Z7720 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4318,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1308,(R Z5351 u86 86),Z1308,Z1308⟩,⟨(R Z2478 u40 40),(R Z6971 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4636,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1499 u95 95),Z5581,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2697 u84 84),Z7184,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3564⟩,⟨⟨(R u15 Z767 15),Z4900,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),Z6232,(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,⟨Z2912,(R (R Z7361 u34 34) u98 98),Z2912,Z2912⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4180,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R (R Z5251 u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2342,(R (R Z6840 u34 34) u98 98),Z2342,Z2342⟩,⟨Z3196,(R (R Z7747 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z353,Z4370,Z353,Z353⟩,⟨(R Z1340 u94 94),(R (R Z5402 u86 86) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2533 113),Z7007,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3372⟩,⟨⟨(R u15 Z621 15),Z4700,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),Z5762,(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨Z2755,(R Z7227 u94 94),Z2755,Z2755⟩,Z3644⟩,⟨⟨Z888,(R Z5078 u86 86),Z888,Z888⟩,⟨(R u104 Z2064 104),(R Z6512 u94 94),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2981,(R (R Z7445 u34 34) u98 98),Z2981,Z2981⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4234 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1236,(R (R Z5297 u84 84) u106 106),Z1236,Z1236⟩,⟨(R u38 Z2359 38),Z6898,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3228 u94 94),Z7852,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u1 Z415 1),Z4446,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u95 95),(R Z5466 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2571 113),(R Z7057 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3458⟩,⟨⟨Z690,Z4765,Z690,Z690⟩,⟨Z1808,(R Z5840 u106 106),Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7255 u34 34) u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3682⟩,⟨⟨(R Z964 u84 84),Z5134,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2087,(R Z6720 u94 94),Z2087,Z2087⟩,⟨(R u63 Z3031 63),(R (R Z7591 u34 34) u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,(R (R Z5195 u84 84) u86 86),Z1027,Z1027⟩,⟨Z2189,Z6762,Z2189,Z2189⟩,⟨Z3101,Z7683,Z3101,Z3101⟩⟩,⟨⟨Z247,(R Z4294 u86 86),Z247,Z247⟩,⟨Z1296,(R (R Z5333 u86 86) u106 106),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6935 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨Z491,Z4512,Z491,Z491⟩,⟨Z1455,(R Z5559 u106 106),Z1455,Z1455⟩,⟨Z2660,(R (R Z7134 u34 34) u98 98),Z2660,Z2660⟩,Z3525⟩,⟨⟨(R u15 Z731 15),Z4816,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,Z6104,Z1897,Z1897⟩,⟨(R (R Z2883 u24 24) u40 40),Z7340,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4132,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1086,(R Z5225 u84 84),Z1086,Z1086⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6817,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u127 Z3153 127),(R Z7730 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4332,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1317,(R Z5360 u86 86),Z1317,Z1317⟩,⟨(R u104 Z2494 104),(R (R (R Z6982 u34 34) u94 94) u98 98),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3320⟩,⟨⟨(R u79 Z557 79),(R Z4652 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1508,Z5585,Z1508,Z1508⟩,⟨(R u49 Z2707 49),Z7190,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5059 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R (R Z6312 u34 34) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),(R Z7412 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4190 u84 84) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R Z5257 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2347,(R (R Z6846 u34 34) u98 98),Z2347,Z2347⟩,⟨Z3200,(R (R Z7758 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4400,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1362,(R Z5408 u86 86),Z1362,Z1362⟩,⟨(R u113 Z2537 113),Z7033,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3394⟩,⟨⟨(R u79 Z646 79),Z4712,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,Z7236,Z2764,Z2764⟩,Z3651⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5084 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u104 Z2074 104),(R (R Z6536 u34 34) u98 98),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2990,Z7486,Z2990,Z2990⟩,Z3861⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4246 u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1260,(R Z5303 u84 84),Z1260,Z1260⟩,⟨(R u38 Z2363 38),Z6905,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z440 65),Z4456,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,(R Z5490 u106 106),Z1396,Z1396⟩,⟨Z2594,(R Z7096 u94 94),Z2594,Z2594⟩,Z3467⟩,⟨⟨Z694,(R Z4774 u84 84),Z694,Z694⟩,⟨Z1814,(R Z5849 u106 106),Z1814,Z1814⟩,⟨(R u63 Z2808 63),Z7289,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3688⟩,⟨⟨Z969,Z5155,Z969,Z969⟩,⟨Z2104,Z6729,Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R (R Z7596 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1048,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1048,Z1048⟩,⟨(R u108 Z2217 108),Z6767,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),Z7687,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4302 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1300,(R Z5337 u86 86),Z1300,Z1300⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6943,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z510 u106 106),Z4576,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1490,(R Z5568 u106 106),Z1490,Z1490⟩,⟨Z2667,Z7169,Z2667,Z2667⟩,Z3534⟩,⟨⟨(R u79 Z747 79),Z4824,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),(R (R Z6132 u34 34) u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2892 88),(R Z7350 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R Z5231 u84 84),Z1096,Z1096⟩,⟨Z2318,Z6826,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R (R Z7737 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4352,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1324,(R Z5379 u86 86),Z1324,Z1324⟩,⟨(R u113 Z2525 113),(R Z6991 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3327⟩,⟨⟨(R u76 Z605 76),(R Z4668 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1518,Z5640,Z1518,Z1518⟩,⟨(R u113 Z2732 113),Z7198,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5068 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R (R Z6411 u34 34) u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2952 113),(R (R Z7424 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4198 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,(R Z5274 u84 84),Z1174,Z1174⟩,⟨Z2351,Z6880,Z2351,Z2351⟩,⟨Z3209,(R (R Z7766 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u104 Z383 104),Z4408,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1367,(R Z5413 u86 86),Z1367,Z1367⟩,⟨(R u49 Z2542 49),Z7037,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3412⟩,⟨⟨(R u79 Z657 79),Z4724,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,⟨(R u38 Z2769 38),(R Z7245 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3660⟩,⟨⟨Z917,(R Z5095 u106 106),Z917,Z917⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6560 u34 34) u98 98),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3013,Z7577,Z3013,Z3013⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4258 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1283,(R Z5308 u84 84),Z1283,Z1283⟩,⟨Z2367,Z6913,Z2367,Z2367⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z449 65),Z4466,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1418 u12 12),Z5517,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2621 113),Z7105,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3493⟩,⟨⟨Z702,(R Z4782 u84 84),Z702,Z702⟩,⟨Z1828,Z5860,Z1828,Z1828⟩,⟨(R u127 Z2834 127),Z7294,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3710⟩,⟨⟨Z978,(R Z5175 u106 106),Z978,Z978⟩,⟨(R Z2130 u106 106),(R Z6737 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7639 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3946 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3988 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,Z5187,Z986,Z986⟩,⟨Z2142,Z6749,Z2142,Z2142⟩,⟨(R Z3092 u44 44),(R (R Z7644 u34 34) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4268 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1289,(R Z5313 u86 86),Z1289,Z1289⟩,⟨Z2390,Z6919,Z2390,Z2390⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z480 u12 12),Z4498,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1430 76),Z5529,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2633 113),(R Z7125 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3505⟩,⟨⟨(R Z719 u80 80),(R (R Z4792 u86 86) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u108 Z1852 108),Z5872,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z2850 127),(R (R Z7322 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1074 u86 86),(R (R Z5206 u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2273 108),Z6777,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3124,(R (R (R Z7694 u34 34) u94 94) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R Z295 u102 102),(R Z4310 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1305,(R Z5348 u86 86),Z1305,Z1305⟩,⟨(R (R Z2475 u40 40) u44 44),Z6967,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4624 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5575,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2694,Z7176,Z2694,Z2694⟩,Z3553⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4886 u106 106),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u38 Z1934 38),Z6188,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7358 u34 34) u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3769⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4174,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1141,(R Z5243 u84 84),Z1141,Z1141⟩,⟨Z2330,(R Z6836 u94 94),Z2330,Z2330⟩,⟨Z3184,(R (R Z7744 u34 34) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z344 79),Z4364,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1336 u94 94),(R (R Z5399 u86 86) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z6998 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3355⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5702,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),(R (R Z7217 u34 34) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3613⟩,⟨⟨Z879,(R Z5073 u86 86),Z879,Z879⟩,⟨(R u104 Z2061 104),(R (R Z6456 u34 34) u98 98),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2965,(R Z7442 u94 94),Z2965,Z2965⟩,Z3842⟩⟩,⟨⟨⟨Z147,(R Z4224 u84 84),Z147,Z147⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5294 u84 84) u106 106),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u38 Z2356 38),(R Z6890 u94 94),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3225 u94 94),Z7804,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4422,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1376,(R Z5424 u106 106),Z1376,Z1376⟩,⟨(R u49 Z2550 49),Z7050,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3454⟩,⟨⟨Z671,(R Z4752 u86 86),Z671,Z671⟩,⟨Z1791,(R Z5820 u106 106),Z1791,Z1791⟩,⟨(R Z2800 u102 102),(R (R Z7251 u34 34) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3677⟩,⟨⟨Z940,Z5113,Z940,Z940⟩,⟨Z2083,Z6715,Z2083,Z2083⟩,⟨Z3018,(R Z7587 u94 94),Z3018,Z3018⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5192,Z1023,Z1023⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z6754 u34 34) u98 98),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R Z3096 u44 44),(R (R Z7650 u34 34) u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4284 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1293,(R Z5328 u86 86),Z1293,Z1293⟩,⟨(R Z2398 u102 102),Z6929,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z485 u12 12),Z4506,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5548,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2645,(R (R Z7129 u34 34) u98 98),Z2645,Z2645⟩,Z3521⟩,⟨⟨(R u15 Z726 15),(R Z4797 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z6036,Z1871,Z1871⟩,⟨(R Z2880 u40 40),Z7331,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,(R Z5220 u84 84),Z1083,Z1083⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6790,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3140 63),(R Z7727 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4320,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1309,(R Z5353 u86 86),Z1309,Z1309⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6972 u34 34) u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3317⟩,⟨⟨(R u79 Z550 79),Z4640,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1505,Z5582,Z1505,Z1505⟩,⟨(R Z2698 u84 84),Z7185,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3568⟩,⟨⟨Z811,Z4901,Z811,Z811⟩,⟨(R (R u38 Z1948 38) u40 40),Z6243,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2920 49),Z7392,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4184,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z5254 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2343,(R (R Z6842 u34 34) u98 98),Z2343,Z2343⟩,⟨Z3197,(R (R Z7755 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z364,Z4372,Z364,Z364⟩,⟨Z1341,(R Z5405 u86 86),Z1341,Z1341⟩,⟨(R u113 Z2534 113),Z7023,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3375⟩,⟨⟨(R u15 Z622 15),Z4704,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,(R Z5771 u106 106),Z1659,Z1659⟩,⟨Z2757,(R (R Z7228 u34 34) u98 98),Z2757,Z2757⟩,Z3645⟩,⟨⟨Z889,(R Z5080 u86 86),Z889,Z889⟩,⟨(R u104 Z2065 104),(R Z6527 u94 94),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2984,(R (R Z7450 u34 34) u98 98),Z2984,Z2984⟩,Z3858⟩⟩,⟨⟨⟨Z164,(R Z4238 u84 84),Z164,Z164⟩,⟨Z1238,(R Z5299 u84 84),Z1238,Z1238⟩,⟨Z2360,Z6900,Z2360,Z2360⟩,(R Z3229 u94 94)⟩,⟨⟨(R u1 Z424 1),Z4450,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1392 u95 95),(R Z5481 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2572 113),(R (R Z7058 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3460⟩,⟨⟨Z691,Z4766,Z691,Z691⟩,⟨Z1809,(R Z5843 u106 106),Z1809,Z1809⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7256 u34 34) u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3683⟩,⟨⟨(R Z965 u84 84),Z5136,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2096,(R (R Z6721 u34 34) u98 98),Z2096,Z2096⟩,⟨(R u63 Z3036 63),(R (R Z7593 u34 34) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1037,(R (R Z5196 u84 84) u86 86),Z1037,Z1037⟩,⟨Z2204,Z6763,Z2204,Z2204⟩,⟨(R u108 Z3105 108),Z7684,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z261,(R Z4296 u86 86),Z261,Z261⟩,⟨Z1297,(R Z5334 u86 86),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6936 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u76 Z496 76),Z4560,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1456,Z5562,Z1456,Z1456⟩,⟨Z2664,(R (R Z7135 u34 34) u98 98),Z2664,Z2664⟩,Z3528⟩,⟨⟨(R u15 Z732 15),(R Z4819 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,Z6112,Z1911,Z1911⟩,⟨(R (R Z2884 u24 24) u40 40),Z7341,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4134,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,(R Z5227 u84 84),Z1093,Z1093⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z6818 u94 94),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R u127 Z3154 127),(R Z7731 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4340,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1318,(R Z5361 u86 86),Z1318,Z1318⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6988 u94 94),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3321⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4656 u106 106),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1509,Z5586,Z1509,Z1509⟩,⟨(R u49 Z2719 49),(R Z7191 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3577⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5061 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),Z6404,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z7413 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4192 u84 84) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R Z5269 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2348,(R (R Z6847 u34 34) u98 98),Z2348,Z2348⟩,⟨Z3201,(R (R Z7763 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4402,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1363,(R Z5409 u86 86),Z1363,Z1363⟩,⟨(R u113 Z2538 113),Z7034,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩,⟨⟨(R u79 Z647 79),Z4716,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5780,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2766,Z7237,Z2766,Z2766⟩,Z3652⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5085 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 Z2075 104),(R (R Z6540 u34 34) u98 98),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2998,Z7488,Z2998,Z2998⟩,Z3862⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4250 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1262,(R Z5304 u84 84),Z1262,Z1262⟩,⟨Z2364,(R Z6906 u94 94),Z2364,Z2364⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z441 65),Z4458,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,(R Z5491 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2597 49),(R (R Z7097 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3488⟩,⟨⟨Z695,(R (R Z4777 u84 84) u106 106),Z695,Z695⟩,⟨Z1815,(R Z5850 u106 106),Z1815,Z1815⟩,⟨(R u63 Z2814 63),Z7290,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3697⟩,⟨⟨Z972,Z5156,Z972,Z972⟩,⟨Z2107,Z6731,Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z7627,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1063,(R (R Z5202 u84 84) u86 86),Z1063,Z1063⟩,⟨(R u108 Z2219 108),(R Z6768 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3112,(R (R (R Z7688 u34 34) u94 94) u98 98),Z3112,Z3112⟩⟩,⟨⟨Z268,(R Z4304 u86 86),Z268,Z268⟩,⟨Z1301,(R Z5338 u86 86),Z1301,Z1301⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6944,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨Z512,Z4580,Z512,Z512⟩,⟨Z1491,(R Z5569 u106 106),Z1491,Z1491⟩,⟨Z2669,Z7170,Z2669,Z2669⟩,Z3536⟩,⟨⟨(R u79 Z748 79),Z4825,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),Z6156,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7351 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4142,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1097 u24 24),(R Z5232 u84 84),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2319,Z6827,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R (R Z7738 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4356,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1328,(R Z5380 u86 86),Z1328,Z1328⟩,⟨(R u113 Z2526 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3335⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4672 u106 106),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1519,Z5650,Z1519,Z1519⟩,⟨(R u113 Z2733 113),Z7199,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5069 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z6412 u34 34) u98 98),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2953 113),Z7432,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4200 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1181 u95 95),(R Z5275 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2352,Z6881,Z2352,Z2352⟩,⟨Z3214,(R (R Z7767 u34 34) u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4410,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1369,(R Z5414 u86 86),Z1369,Z1369⟩,⟨(R u49 Z2543 49),Z7040,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3415⟩,⟨⟨(R u79 Z658 79),Z4726,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,Z5786,Z1770,Z1770⟩,⟨(R u38 Z2773 38),(R Z7246 u94 94),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3661⟩,⟨⟨Z922,(R Z5108 u106 106),Z922,Z922⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6564 u34 34) u98 98),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z3014 u106 106),(R (R (R Z7578 u34 34) u94 94) u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4260 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,(R Z5309 u84 84),Z1285,Z1285⟩,⟨(R u38 Z2368 38),Z6914,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z450 65),Z4468,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1421 96),Z5518,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2622 113),(R Z7107 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3495⟩,⟨⟨Z704,(R Z4783 u84 84),Z704,Z704⟩,⟨(R (R Z1843 u40 40) u44 44),Z5863,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2840 127),(R Z7296 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3715⟩,⟨⟨Z979,(R Z5177 u106 106),Z979,Z979⟩,⟨(R Z2131 u106 106),(R (R Z6738 u34 34) u98 98),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7640 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z990,Z5188,Z990,Z990⟩,⟨Z2143,Z6751,Z2143,Z2143⟩,⟨Z3093,(R (R Z7646 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z232 65),(R Z4274 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,(R (R Z5320 u86 86) u106 106),Z1290,Z1290⟩,⟨(R (R Z2395 u102 102) u106 106),Z6920,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z482 u12 12),Z4500,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5530,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u113 Z2634 113),(R Z7126 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3510⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z4793 u86 86),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5988 u94 94),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u127 Z2852 127),Z7324,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R (R Z5207 u84 84) u86 86),Z1075,Z1075⟩,⟨(R u108 Z2274 108),Z6778,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z7695 u34 34) u94 94) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4314,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1306,(R Z5349 u86 86),Z1306,Z1306⟩,⟨(R (R Z2476 u40 40) u44 44),Z6968,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4628,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5577,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2695 u84 84),(R Z7177 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3557⟩,⟨⟨(R u15 Z760 15),Z4898,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1944 38),(R Z6192 u94 94),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7359 u34 34) u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3773⟩⟩,⟨⟨⟨Z88,Z4176,Z88,Z88⟩,⟨Z1142,(R Z5244 u84 84),Z1142,Z1142⟩,⟨Z2340,(R Z6837 u94 94),Z2340,Z2340⟩,⟨Z3194,(R (R Z7745 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z346 79),Z4366,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1337 u94 94),(R (R Z5400 u86 86) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z6999 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3357⟩,⟨⟨(R u15 Z619 15),Z4692,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5703,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z7224,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3620⟩,⟨⟨Z882,(R Z5074 u86 86),Z882,Z882⟩,⟨(R u104 Z2062 104),Z6492,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2977,(R Z7443 u94 94),Z2977,Z2977⟩,Z3847⟩⟩,⟨⟨⟨Z153,(R (R Z4228 u84 84) u106 106),Z153,Z153⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5295 u84 84) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u38 Z2357 38),(R (R Z6891 u34 34) u98 98),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3226 u94 94),Z7849,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z406,Z4440,Z406,Z406⟩,⟨Z1381,Z5427,Z1381,Z1381⟩,⟨(R u113 Z2568 113),Z7052,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3455⟩,⟨⟨Z688,Z4754,Z688,Z688⟩,⟨Z1796,Z5834,Z1796,Z1796⟩,⟨(R Z2801 u86 86),(R (R Z7253 u34 34) u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3679⟩,⟨⟨Z941,Z5114,Z941,Z941⟩,⟨Z2084,Z6716,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R (R Z7588 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z5193 u84 84) u86 86),Z1025,Z1025⟩,⟨(R Z2159 u44 44),Z6760,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3097 u44 44),(R (R Z7651 u34 34) u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4288 u86 86) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1294,(R Z5330 u86 86),Z1294,Z1294⟩,⟨(R (R Z2399 u102 102) u106 106),Z6930,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u76 Z486 76),Z4508,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1447,Z5549,Z1447,Z1447⟩,⟨Z2647,(R (R Z7131 u34 34) u98 98),Z2647,Z2647⟩,Z3522⟩,⟨⟨(R u15 Z727 15),(R Z4798 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1873 38),(R Z6060 u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2881 u24 24),(R Z7332 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4126 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,(R Z5222 u84 84),Z1084,Z1084⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6791,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u127 Z3151 127),(R Z7728 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z300,Z4322,Z300,Z300⟩,⟨Z1314,(R (R Z5356 u86 86) u106 106),Z1314,Z1314⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6979,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3318⟩,⟨⟨(R u79 Z555 79),Z4644,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1506,Z5583,Z1506,Z1506⟩,⟨(R Z2699 u84 84),Z7186,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3569⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4903,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R Z6256 u34 34) u98 98),(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨(R u49 Z2921 49),Z7395,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4186,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R Z5255 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2344,(R (R Z6844 u34 34) u98 98),Z2344,Z2344⟩,⟨Z3198,(R (R Z7756 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R Z375 u40 40),Z4374,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1343,(R Z5406 u86 86),Z1343,Z1343⟩,⟨(R u113 Z2535 113),Z7031,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩,⟨⟨(R u15 Z634 15),Z4708,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5772 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2761 38),Z7234,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3647⟩,⟨⟨Z910,(R (R Z5081 u86 86) u106 106),Z910,Z910⟩,⟨(R u104 Z2066 104),(R Z6528 u94 94),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2986,(R (R Z7451 u34 34) u98 98),Z2986,Z2986⟩,Z3859⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4240 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1239,(R Z5300 u84 84),Z1239,Z1239⟩,⟨Z2361,Z6901,Z2361,Z2361⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z434 65),Z4452,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1393 u95 95),(R Z5488 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2574 113),Z7065,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3464⟩,⟨⟨Z692,(R (R Z4768 u84 84) u86 86),Z692,Z692⟩,⟨Z1812,(R Z5844 u106 106),Z1812,Z1812⟩,⟨(R (R Z2805 u86 86) u102 102),Z7263,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3684⟩,⟨⟨(R Z966 u84 84),Z5153,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2099,Z6727,Z2099,Z2099⟩,⟨(R u63 Z3037 63),(R (R Z7594 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R (R Z5198 u84 84) u86 86),Z1038,Z1038⟩,⟨(R Z2212 u44 44),Z6764,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3109 108),Z7685,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4298 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1298,(R Z5335 u86 86),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6937,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u76 Z497 76),Z4568,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1470,Z5564,Z1470,Z1470⟩,⟨Z2665,(R (R Z7136 u34 34) u98 98),Z2665,Z2665⟩,Z3531⟩,⟨⟨(R u15 Z735 15),Z4822,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1918 u102 102),Z6124,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7342,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1094,(R (R Z5228 u84 84) u106 106),Z1094,Z1094⟩,⟨Z2295,(R (R Z6819 u34 34) u98 98),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7732 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4344 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1322,(R (R Z5375 u86 86) u106 106),Z1322,Z1322⟩,⟨(R u49 Z2511 49),(R Z6989 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3324⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4660 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1510,Z5614,Z1510,Z1510⟩,⟨(R u113 Z2727 113),(R (R Z7192 u34 34) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5063 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2004 104),(R Z6408 u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2946 113),Z7421,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4194 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R (R Z5270 u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2349,Z6878,Z2349,Z2349⟩,⟨Z3202,(R (R Z7764 u34 34) u98 98),Z3202,Z3202⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4404,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1364,(R Z5411 u86 86),Z1364,Z1364⟩,⟨(R u113 Z2540 113),Z7035,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3397⟩,⟨⟨(R u79 Z648 79),Z4718,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5783,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),(R (R (R Z7238 u34 34) u94 94) u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3654⟩,⟨⟨(R Z914 u84 84),(R Z5086 u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2076 104),(R (R Z6548 u34 34) u98 98),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3009,(R Z7567 u94 94),Z3009,Z3009⟩,Z3863⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4254 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1265,(R Z5305 u84 84),Z1265,Z1265⟩,⟨(R u38 Z2365 38),(R (R Z6907 u34 34) u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z446 65),Z4460,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5492 u106 106),Z1403,Z1403⟩,⟨(R u49 Z2598 49),Z7098,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3489⟩,⟨⟨Z696,(R Z4780 u84 84),Z696,Z696⟩,⟨Z1817,(R Z5851 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2815 63),Z7291,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨Z973,(R Z5173 u106 106),Z973,Z973⟩,⟨Z2108,Z6732,Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z7631,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u86 86),(R (R Z5203 u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2223 108),(R (R Z6769 u34 34) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3113 108),(R (R (R Z7689 u34 34) u94 94) u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z275,(R Z4305 u86 86),Z275,Z275⟩,⟨Z1302,(R Z5339 u86 86),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6945,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z524 15),Z4584,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1492,(R Z5570 u106 106),Z1492,Z1492⟩,⟨Z2670,Z7171,Z2670,Z2670⟩,Z3539⟩,⟨⟨(R u79 Z750 79),Z4865,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,Z6164,Z1923,Z1923⟩,⟨(R u104 Z2897 104),(R Z7352 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4144,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1100 u24 24),(R Z5233 u84 84),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2326,Z6828,Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R Z7739 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4358,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1329,(R Z5381 u86 86),Z1329,Z1329⟩,⟨(R u113 Z2527 113),(R (R Z6993 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3341⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4676,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1520,(R Z5665 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2738 113),Z7200,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3593⟩,⟨⟨Z864,(R Z5070 u84 84),Z864,Z864⟩,⟨(R u104 Z2010 104),Z6428,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2955 113),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4202 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5276 u84 84),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u38 Z2353 38),Z6882,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3215,(R (R Z7768 u34 34) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u88 Z391 88),Z4412,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,(R Z5415 u86 86),Z1370,Z1370⟩,⟨(R u49 Z2545 49),Z7041,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3417⟩,⟨⟨(R u79 Z659 79),Z4728,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1787,Z5787,Z1787,Z1787⟩,⟨Z2775,(R Z7247 u94 94),Z2775,Z2775⟩,Z3672⟩,⟨⟨Z934,Z5110,Z934,Z934⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6568 u34 34) u98 98),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z3015 u106 106),(R Z7579 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4262 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,(R Z5310 u84 84),Z1286,Z1286⟩,⟨Z2377,Z6915,Z2377,Z2377⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z452 65),Z4484,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1423 76),Z5519,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2623 113),(R (R Z7108 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3496⟩,⟨⟨Z706,(R Z4785 u86 86),Z706,Z706⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),Z5865,(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨(R u127 Z2841 127),Z7304,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3718⟩,⟨⟨Z980,Z5179,Z980,Z980⟩,⟨(R Z2133 u106 106),Z6744,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3068,(R Z7641 u94 94),Z3068,Z3068⟩,(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3994,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z992 u24 24),Z5189,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2146,Z6752,Z2146,Z2146⟩,⟨(R Z3094 u44 44),(R (R Z7648 u34 34) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4276 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1291,(R Z5323 u86 86),Z1291,Z1291⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6921 u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z483 u12 12),Z4502,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u96 Z1433 96),(R Z5544 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2635 113),(R Z7127 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3515⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4795 u86 86),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5992 u34 34) u98 98),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2855,Z7329,Z2855,Z2855⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4046,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1081,(R Z5208 u84 84),Z1081,Z1081⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6782 u94 94),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7696 u34 34) u94 94) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4316,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1307,(R Z5350 u86 86),Z1307,Z1307⟩,⟨(R Z2477 u44 44),Z6969,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4632,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5579,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2696 u84 84),(R (R Z7178 u34 34) u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3559⟩,⟨⟨(R u15 Z762 15),Z4899,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R Z6196 u34 34) u98 98),(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7360 u34 34) u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4178,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1151 u24 24),(R Z5246 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2341,(R Z6838 u94 94),Z2341,Z2341⟩,⟨Z3195,(R (R Z7746 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z349,Z4368,Z349,Z349⟩,⟨(R Z1339 u94 94),(R (R Z5401 u86 86) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z7000 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3359⟩,⟨⟨(R u15 Z620 15),Z4696,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5707,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2753,Z7226,Z2753,Z2753⟩,Z3642⟩,⟨⟨Z887,(R Z5075 u86 86),Z887,Z887⟩,⟨(R u104 Z2063 104),(R (R (R Z6496 u34 34) u94 94) u98 98),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2978,(R (R Z7444 u34 34) u98 98),Z2978,Z2978⟩,Z3848⟩⟩,⟨⟨⟨Z160,(R Z4230 u84 84),Z160,Z160⟩,⟨Z1235,(R (R Z5296 u84 84) u106 106),Z1235,Z1235⟩,⟨Z2358,Z6897,Z2358,Z2358⟩,⟨(R Z3227 u94 94),Z7850,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4444 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1388 u95 95),Z5429,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2569 113),Z7055,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3456⟩,⟨⟨Z689,(R Z4761 u106 106),Z689,Z689⟩,⟨Z1798,(R Z5839 u106 106),Z1798,Z1798⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7254 u34 34) u98 98),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3680⟩,⟨⟨Z960,Z5123,Z960,Z960⟩,⟨Z2086,Z6719,Z2086,Z2086⟩,⟨(R u63 Z3025 63),(R (R Z7589 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1026,(R (R Z5194 u84 84) u86 86),Z1026,Z1026⟩,⟨(R (R Z2162 u34 34) u44 44),Z6761,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u108 Z3100 108),Z7682,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z244,(R Z4292 u86 86),Z244,Z244⟩,⟨Z1295,(R Z5332 u86 86),Z1295,Z1295⟩,⟨(R (R Z2400 u102 102) u106 106),Z6934,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u76 Z488 76),Z4510,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1452,Z5550,Z1452,Z1452⟩,⟨Z2654,(R (R Z7133 u34 34) u98 98),Z2654,Z2654⟩,Z3524⟩,⟨⟨(R u15 Z728 15),(R Z4806 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1875 38),(R (R Z6064 u34 34) u98 98),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7333 u34 34) u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1085,(R Z5223 u84 84),Z1085,Z1085⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6808 u34 34) u98 98),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3152 127),(R Z7729 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4324,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1316,(R Z5359 u86 86),Z1316,Z1316⟩,⟨(R u108 Z2492 108),Z6980,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3319⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1507,Z5584,Z1507,Z1507⟩,⟨(R u49 Z2706 49),Z7187,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5057 u84 84) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z6308 u94 94),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z7396,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R Z5256 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2345,(R (R Z6845 u34 34) u98 98),Z2345,Z2345⟩,⟨Z3199,(R (R Z7757 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4396 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,(R Z5407 u86 86),Z1356,Z1356⟩,⟨(R u113 Z2536 113),Z7032,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393⟩,⟨⟨(R u79 Z645 79),Z4710,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5773 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2763 38),Z7235,(R u38 Z2763 38),(R u38 Z2763 38)⟩,Z3649⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5082 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u104 Z2073 104),(R Z6532 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2987,Z7459,Z2987,Z2987⟩,Z3860⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4242 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1259,(R Z5302 u84 84),Z1259,Z1259⟩,⟨(R u38 Z2362 38),Z6902,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z437 65),Z4454,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R Z5489 u106 106),Z1394,Z1394⟩,⟨(R u113 Z2576 113),Z7095,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3465⟩,⟨⟨Z693,(R Z4770 u84 84),Z693,Z693⟩,⟨Z1813,(R Z5847 u106 106),Z1813,Z1813⟩,⟨Z2806,Z7287,Z2806,Z2806⟩,Z3686⟩,⟨⟨(R Z967 u84 84),Z5154,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2102,Z6728,Z2102,Z2102⟩,⟨(R u127 Z3049 127),(R (R Z7595 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4024 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,(R (R Z5200 u84 84) u86 86),Z1046,Z1046⟩,⟨(R Z2214 u44 44),Z6766,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3110,Z7686,Z3110,Z3110⟩⟩,⟨⟨(R u38 Z263 38),(R Z4300 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1299,(R Z5336 u86 86),Z1299,Z1299⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6942,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z499 76),Z4572,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1471,(R Z5567 u106 106),Z1471,Z1471⟩,⟨Z2666,Z7167,Z2666,Z2666⟩,Z3533⟩,⟨⟨(R u15 Z741 15),Z4823,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),(R Z6128 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2889 88),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4138,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z5230 u84 84),Z1095,Z1095⟩,⟨Z2312,Z6825,Z2312,Z2312⟩,⟨(R u127 Z3163 127),(R (R Z7733 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4348,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1323,(R Z5378 u86 86),Z1323,Z1323⟩,⟨(R u49 Z2524 49),(R Z6990 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4664 u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1517,(R Z5635 u106 106),Z1517,Z1517⟩,⟨(R u113 Z2731 113),Z7193,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5066 u84 84) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R (R Z6409 u34 34) u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2947 113),(R Z7423 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4196 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1165 88),(R Z5273 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u38 Z2350 38),Z6879,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3203,(R (R Z7765 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u88 Z382 88),Z4406,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1366,(R Z5412 u86 86),Z1366,Z1366⟩,⟨Z2541,Z7036,Z2541,Z2541⟩,Z3399⟩,⟨⟨(R u79 Z656 79),Z4720,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5784,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R Z7244 u94 94),Z2768,Z2768⟩,Z3656⟩,⟨⟨(R Z915 u86 86),(R Z5087 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6556 u34 34) u98 98),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z3012 u106 106),(R (R Z7568 u34 34) u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3864⟩⟩,⟨⟨⟨Z194,(R Z4256 u86 86),Z194,Z194⟩,⟨Z1282,(R Z5307 u84 84),Z1282,Z1282⟩,⟨(R u38 Z2366 38),Z6908,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z447 65),Z4462,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R Z5493 u106 106),Z1409,Z1409⟩,⟨(R u49 Z2610 49),Z7104,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3491⟩,⟨⟨Z697,(R Z4781 u84 84),Z697,Z697⟩,⟨Z1818,Z5857,Z1818,Z1818⟩,⟨(R u63 Z2826 63),Z7292,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3708⟩,⟨⟨Z974,(R Z5174 u106 106),Z974,Z974⟩,⟨Z2128,Z6735,Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3907 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u86 86),(R (R Z5204 u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2224 108),Z6775,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3114 108),(R (R (R Z7691 u34 34) u94 94) u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z284,(R Z4306 u86 86),Z284,Z284⟩,⟨Z1303,(R Z5342 u86 86),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6960 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z529 15),Z4586,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1493,(R Z5571 u106 106),Z1493,Z1493⟩,⟨Z2671,Z7173,Z2671,Z2671⟩,Z3540⟩,⟨⟨(R u79 Z751 79),Z4866,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1932 38),Z6168,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u88 Z2898 88),(R (R Z7354 u34 34) u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4164 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u24 24),(R Z5234 u84 84),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2328,(R (R (R Z6829 u34 34) u94 94) u98 98),Z2328,Z2328⟩,⟨Z3175,(R (R Z7740 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z341 79),Z4360,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1334,(R Z5393 u86 86),Z1334,Z1334⟩,⟨(R u113 Z2528 113),(R (R Z6995 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3351⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4680,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1525,Z5669,Z1525,Z1525⟩,⟨(R u113 Z2739 113),Z7215,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3595⟩,⟨⟨Z875,(R Z5071 u84 84),Z875,Z875⟩,⟨(R u104 Z2013 104),Z6448,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2956 113),(R Z7440 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3831⟩⟩,⟨⟨⟨Z139,(R Z4206 u84 84),Z139,Z139⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5285 u84 84) u106 106),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2354,Z6884,Z2354,Z2354⟩,⟨Z3220,Z7770,Z3220,Z3220⟩⟩,⟨⟨(R u104 Z392 104),Z4418,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1371,(R Z5416 u86 86),Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R Z7042 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3418⟩,⟨⟨(R u79 Z660 79),Z4732,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,Z5788,Z1788,Z1788⟩,⟨Z2781,(R (R Z7248 u34 34) u98 98),Z2781,Z2781⟩,Z3674⟩,⟨⟨Z935,Z5111,Z935,Z935⟩,⟨(R u104 Z2081 104),Z6713,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z3016 u106 106),(R Z7585 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4264 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z5311 u84 84),Z1287,Z1287⟩,⟨Z2378,Z6916,Z2378,Z2378⟩,(R u127 Z3250 127)⟩,⟨⟨Z459,(R Z4488 u106 106),Z459,Z459⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5525 u106 106),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u113 Z2624 113),Z7117,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3498⟩,⟨⟨Z715,(R Z4786 u86 86),Z715,Z715⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5869,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u127 Z2847 127),Z7305,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3719⟩,⟨⟨Z984,Z5183,Z984,Z984⟩,⟨(R Z2134 u106 106),Z6745,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3071,(R Z7642 u94 94),Z3071,Z3071⟩,(R Z3984 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23785 ok23785)
