import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s18170 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117015864568119342) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 950352) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 62127843434573) (lf 3424599)) (node (node (lf 9597722763) (lf 1080987070233444438) (lf 9597722763) (lf 9597722763)) (lf 93696104730989123407855638) (lf 1827023) (lf 112161125400616)) (node (node (lf 14161436819) (lf 105015709433912) (lf 14161436819) (lf 14161436819)) (lf 12953493661) (lf 16040714415) (lf 837753097467265048)) (node (node (lf 12550627467) (lf 9396092940) (lf 12550627467) (lf 12550627467)) (lf 57730333745223) (lf 3326211) (lf 109955994976296))) (node (node (node (lf 4630618117) (lf 9150449851752004452406) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 882806687940509752) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16309248211) (lf 3457393)) (node (node (lf 81000834017446539126980612) (lf 860288693293219852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 31339772813353) (lf 8929278100447367282850) (lf 123157383241780)) (node (node (lf 12147957909) (lf 12818546768) (lf 12147957909) (lf 12147957909)) (lf 11806492703664705568800) (lf 1675405039932162148) (lf 6715425574329711493144)) (node (node (lf 270363) (lf 97866467393556) (lf 270363) (lf 270363)) (lf 110514207752328) (lf 3473693) (lf 1116992771199516712))) (node (node (node (lf 13355786375) (lf 9150485886046581620800) (lf 13355786375) (lf 13355786375)) (node (lf 16174817455) (lf 101162049830968) (lf 16174817455) (lf 16174817455)) (lf 103367511432038939215052822) (lf 3416479)) (node (node (lf 9731956875) (lf 12819251250) (lf 9731956875) (lf 9731956875)) (lf 66524816023593) (lf 66528037642281) (lf 123159128072270)) (node (node (lf 14429905047) (lf 93467615510536) (lf 14429905047) (lf 14429905047)) (lf 11953940559313576148996) (lf 9150697582724241866934) (lf 1008911879848329240)) (node (node (lf 1564823) (lf 101166478721066) (lf 1564823) (lf 1564823)) (lf 8634004080183119200394) (lf 3408183) (lf 123159127375912))) (node (node (node (lf 110510650499207) (lf 1117015866312949832) (lf 110510650499207) (lf 110510650499207)) (lf 8929061901273753084066) (lf 104576584825607806998102042) (lf 878307490654584856)) (node (node (lf 9731956873) (lf 1564764) (lf 9731956873) (lf 9731956873)) (lf 1116998273120764056) (lf 1974477) (lf 1008905282241593360)) (node (node (lf 6789122479188201341064) (lf 882780300735184904) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 113812943986823) (lf 1007735) (lf 927827290380107804)) (node (node (lf 12953329809) (lf 12348981304) (lf 12953329809) (lf 12953329809)) (lf 13758980237) (lf 3293509) (lf 1117002666804314156)))) (node (node (node (node (lf 1204357) (lf 7379562419573154644020) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 852060) (lf 31338833174537) (lf 31338833174537)) (lf 62127843434513) (lf 3178845)) (node (node (lf 11476787339) (lf 1117024664016584816) (lf 11476787339) (lf 11476787339)) (lf 135802102669479) (lf 942183) (lf 136352529055784)) (node (node (lf 29138736029701) (lf 122608700784708) (lf 29138736029701) (lf 29138736029701)) (lf 105565599989916) (lf 1657395039200723048) (lf 927825091356852248)) (node (node (lf 1286173) (lf 7231952416195958210572) (lf 1286173) (lf 1286173)) (lf 57729796874309) (lf 3490065) (lf 900815587817930792))) (node (node (node (lf 13221568645) (lf 9150485880549023481910) (lf 13221568645) (lf 13221568645)) (node (lf 164929764409356) (lf 891813887195267128) (lf 164929764409356) (lf 164929764409356)) (lf 133605361344659) (lf 3178869)) (node (node (lf 112709673787525) (lf 122604942688268) (lf 112709673787525) (lf 112709673787525)) (lf 35737953558553) (lf 1876165) (lf 123157517459510)) (node (node (lf 1237015) (lf 122609640308818) (lf 1237015) (lf 1237015)) (lf 12953526433) (lf 8121147479) (lf 7527082313574408159256)) (node (node (lf 188431) (lf 9932963860) (lf 188431) (lf 188431)) (lf 58829174317131) (lf 3440927) (lf 900825483422728232))) (node (node (node (lf 13355901063) (lf 1008926176184057920) (lf 13355901063) (lf 13355901063)) (node (lf 16107700398) (lf 107758045757508) (lf 16107700398) (lf 16107700398)) (lf 999917328870719638) (lf 89619861667856)) (node (node (lf 11745222795) (lf 13154902084) (lf 11745222795) (lf 11745222795)) (lf 101717107974297) (lf 108807456308923179341512744) (lf 1008889889078575120)) (node (node (lf 48929945329673) (lf 9127460872) (lf 48929945329673) (lf 48929945329673)) (lf 15369576645) (lf 66528305946681) (lf 1008916277894905880)) (node (node (lf 8191210140627507527822) (lf 11946033202) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 44535388921925) (lf 3506491) (lf 136354475212840))) (node (node (node (lf 110511187435657) (lf 9150566957436944203852) (lf 110511187435657) (lf 110511187435657)) (lf 1482805) (lf 122060489244826) (lf 1116999920173121560)) (node (node (lf 10805715081) (lf 1564788) (lf 10805715081) (lf 10805715081)) (lf 11585104751532957843482) (lf 7584211047) (lf 1008918476381323280)) (node (node (lf 828750302635278472) (lf 74772696924168) (lf 828750302635278472) (lf 828750302635278472)) (lf 7896134315035445444742) (lf 2023647) (lf 123155771654172)) (node (node (lf 319523) (lf 13154058308) (lf 319523) (lf 319523)) (lf 44535523139655) (lf 3260743) (lf 1080976068271767596)))) (node (node (node (node (lf 1335431) (lf 1008918478797242420) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 7453250308979743342630) (lf 1400875) (lf 1400875)) (lf 62127843385361) (lf 3162467)) (node (node (lf 13624500363) (lf 14966390792) (lf 13624500363) (lf 13624500363)) (lf 135801968320663) (lf 1990885) (lf 105564055535660)) (node (node (lf 10182836931263069331460) (lf 122608834773062) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 516151) (lf 1657395039200673872) (lf 810731499300421656)) (node (node (lf 10478164982626875817996) (lf 828739303424589836) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 57729259970569) (lf 3326229) (lf 864790088797028392))) (node (node (node (lf 1105927) (lf 1080987068085960758) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 909828286778523704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1720468) (lf 3252619)) (node (node (lf 918820095555379338) (lf 1004413777510744084) (lf 918820095555379338) (lf 918820095555379338)) (lf 66524279136281) (lf 6912794663) (lf 123158188548160)) (node (node (lf 10268893331) (lf 14966227032) (lf 10268893331) (lf 10268893331)) (lf 680003) (lf 16712130791) (lf 9150395792063801491480)) (node (node (lf 1319055) (lf 93469628776486) (lf 1319055) (lf 1319055)) (lf 99740291233316286277107722) (lf 3440941) (lf 918844280247222312))) (node (node (node (lf 22541666164743) (lf 1008918480139419720) (lf 22541666164743) (lf 22541666164743)) (node (lf 32439284441139) (lf 108858631192646) (lf 32439284441139) (lf 32439284441139)) (lf 66526426882121) (lf 123156242235408)) (node (node (lf 13892968591) (lf 13557555274) (lf 13892968591) (lf 13892968591)) (lf 106115288703129) (lf 1925323) (lf 9150287701274697891856)) (node (node (lf 84628054252200188107210760) (lf 6789149491433807593480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 15369543813) (lf 16712122552) (lf 1008919576429838360)) (node (node (lf 4362346521) (lf 11946328114) (lf 4362346521) (lf 4362346521)) (lf 42336231399437) (lf 3440961) (lf 864790088797028396))) (node (node (node (lf 900803497552822404) (lf 8043744299713359953998) (lf 900803497552822404) (lf 900803497552822404)) (lf 64325255864341) (lf 191321264979996) (lf 837759151358033948)) (node (node (lf 10134659219) (lf 122607492530226) (lf 10134659219) (lf 10134659219)) (lf 102816351084699) (lf 16175194347) (lf 1080987065535823888)) (node (node (lf 6107144219) (lf 91268860657676) (lf 6107144219) (lf 6107144219)) (lf 1646665) (lf 135255903944894) (lf 9150485866255372320796)) (node (node (lf 1400995) (lf 13288276038) (lf 1400995) (lf 1400995)) (lf 100949364644900102929432590) (lf 3244363) (lf 131956428636204)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080987067951743028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 828755795830571050) (lf 129205167055019) (lf 129205167055019)) (lf 12470512453668770955282) (lf 3309929)) (node (node (lf 42333143965709) (lf 122604674023432) (lf 42333143965709) (lf 42333143965709)) (lf 9076653869361651826838) (lf 1892515) (lf 136350381572140)) (node (node (lf 86321931657349) (lf 122609103208522) (lf 86321931657349) (lf 86321931657349)) (lf 1564855) (lf 7852679219) (lf 1116976278525018136)) (node (node (lf 10805813397) (lf 76971988615180) (lf 10805813397) (lf 10805813397)) (lf 57730333745161) (lf 3490073) (lf 1080962874132037672))) (node (node (node (lf 4765048839) (lf 1008926175781404730) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 101162049732664) (lf 11745419407) (lf 11745419407)) (lf 1761367) (lf 3506553)) (node (node (lf 5301739535) (lf 12819152934) (lf 5301739535) (lf 5301739535)) (lf 31339638497305) (lf 16577781927) (lf 123158993141795)) (node (node (lf 12282159251) (lf 6789032397843495747592) (lf 12282159251) (lf 12282159251)) (lf 1728707) (lf 16577880247) (lf 1008906382290108440)) (node (node (lf 1269903) (lf 11140792358) (lf 1269903) (lf 1269903)) (lf 120410282221707) (lf 3162419) (lf 1117002666804314152))) (node (node (node (lf 40134926082057) (lf 1008919579651063880) (lf 40134926082057) (lf 40134926082057)) (node (lf 133602945179827) (lf 7785480272) (lf 133602945179827) (lf 133602945179827)) (lf 1549304248486395928) (lf 107212584615960)) (node (node (lf 10035389081661512728588) (lf 14094426194) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 1116998273120780468) (lf 15772246187) (lf 1116971880478474256)) (node (node (lf 88520954912905) (lf 828737104132898824) (lf 88520954912905) (lf 88520954912905)) (lf 98531217785703672605851654) (lf 8255135803) (lf 1117015863091724312)) (node (node (lf 15100813469) (lf 12348686392) (lf 15100813469) (lf 15100813469)) (lf 51132727140365) (lf 3547567) (lf 918839882200645676))) (node (node (node (lf 2885787659) (lf 1080987069696573518) (lf 2885787659) (lf 2885787659)) (lf 12416622741) (lf 778319) (lf 100066497314856)) (node (node (lf 12013723795) (lf 105015709204536) (lf 12013723795) (lf 12013723795)) (lf 1581243) (lf 16040943823) (lf 83565836828696)) (node (node (lf 12550643867) (lf 107761535320076) (lf 12550643867) (lf 12550643867)) (lf 40136939708425) (lf 3162371) (lf 1080987066341130268)) (node (node (lf 88859811120685952352403462) (lf 13556842570) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1071978770998050958) (lf 3162451) (lf 8855337970971087274030))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084369478396991160372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 14093713490) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 44535523155985) (lf 3539287)) (node (node (lf 10403029131) (lf 1117015867252473942) (lf 10403029131) (lf 10403029131)) (lf 93696104730989123407757334) (lf 1843422) (lf 117658683621416)) (node (node (lf 1220629) (lf 122607895478328) (lf 1220629) (lf 1220629)) (lf 1581237) (lf 8855513644349823500462) (lf 864774695634141208)) (node (node (lf 14698111115) (lf 9396191244) (lf 14698111115) (lf 14698111115)) (lf 48933166964745) (lf 3326217) (lf 112155286667304))) (node (node (node (lf 4630683653) (lf 7527172402059630149686) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 882806688208945208) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 14698569875) (lf 3482023)) (node (node (lf 86321394720907) (lf 1004413776973873164) (lf 86321394720907) (lf 86321394720907)) (lf 31339772813337) (lf 7852597349) (lf 837769597188259894)) (node (node (lf 10537312389) (lf 12818645072) (lf 10537312389) (lf 10537312389)) (lf 1441222253865320480) (lf 13724918087124272316468) (lf 6862999526919656341528)) (node (node (lf 270359) (lf 101165002326036) (lf 270359) (lf 270359)) (lf 110514207752328) (lf 3490077) (lf 900822184887795752))) (node (node (node (lf 11208351879) (lf 1008918479602548800) (lf 11208351879) (lf 11208351879)) (node (lf 16174669969) (lf 101162855137336) (lf 16174669969) (lf 16174669969)) (lf 118211661586583) (lf 3359103)) (node (node (lf 9731956871) (lf 14966734898) (lf 9731956871) (lf 9731956871)) (lf 66524816023577) (lf 62129453998121) (lf 123159664943190)) (node (node (lf 7896026202252887867526) (lf 101164197019656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11953940561512599404548) (lf 2039929) (lf 8855301930079440338968)) (node (node (lf 1826967) (lf 11409227818) (lf 1826967) (lf 1826967)) (lf 8634058123378647646346) (lf 3424567) (lf 123159664312360))) (node (node (node (lf 84122371432581) (lf 1008919579919499340) (lf 84122371432581) (lf 84122371432581)) (lf 8929043885775664726162) (lf 120410684874907) (lf 900809545872900120)) (node (node (lf 88520417976457) (lf 1826908) (lf 88520417976457) (lf 88520417976457)) (lf 1531963) (lf 1876173) (lf 1008911879311458320)) (node (node (lf 720660063086346376) (lf 891787498379329544) (lf 720660063086346376) (lf 720660063086346376)) (lf 127008023060679) (lf 974959) (lf 963856087935942684)) (node (node (lf 15100813457) (lf 108864805060676) (lf 15100813457) (lf 15100813457)) (lf 13758931085) (lf 3342661) (lf 927853678659469356)))) (node (node (node (node (lf 1335429) (lf 9150449850652492824628) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 950364) (lf 57728185999399) (lf 57728185999399)) (lf 62127843418185) (lf 3195229)) (node (node (lf 13624270987) (lf 1564767) (lf 13624270987) (lf 13624270987)) (lf 135802102669463) (lf 942187) (lf 98966985670700)) (node (node (lf 10182836931263069331474) (lf 1004413780866187334) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1564735) (lf 1657386792662138960) (lf 123155503185944)) (node (node (lf 51129505521685) (lf 7453313345080875483148) (lf 51129505521685) (lf 51129505521685)) (lf 44535120437257) (lf 3178773) (lf 123156979630120))) (node (node (node (lf 10000375941) (lf 1008918478931460150) (lf 10000375941) (lf 10000375941)) (node (lf 20133027852) (lf 891813888269008952) (lf 20133027852) (lf 20133027852)) (lf 8929206034056095482002) (lf 3277173)) (node (node (lf 112710479126669) (lf 12819005460) (lf 112710479126669) (lf 112710479126669)) (lf 66524816023607) (lf 1892455) (lf 1116992774085738550)) (node (node (lf 3691192343) (lf 12818645080) (lf 3691192343) (lf 3691192343)) (lf 565315) (lf 8121147447) (lf 7600869289869380583448)) (node (node (lf 86441664369572614215221262) (lf 9933062164) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 58829979623499) (lf 3490079) (lf 123158187737128))) (node (node (node (lf 13356032135) (lf 1080987068757049408) (lf 13356032135) (lf 13356032135)) (node (lf 16107552912) (lf 107759119499332) (lf 16107552912) (lf 16107552912)) (lf 1108007568553951382) (lf 89619861700624)) (node (node (lf 13892706443) (lf 14966882372) (lf 13892706443) (lf 13892706443)) (lf 136901614297269) (lf 108807751456828358694338600) (lf 9150269686876188377104)) (node (node (lf 48932092846101) (lf 9127526408) (lf 48932092846101) (lf 48932092846101)) (lf 13490495621) (lf 66527500640313) (lf 9150485864056349065240)) (node (node (lf 2214830105) (lf 11946098738) (lf 2214830105) (lf 2214830105)) (lf 51132727140427) (lf 3350935) (lf 1117024657037197352))) (node (node (node (lf 684626317392527492) (lf 1080987069562355788) (lf 684626317392527492) (lf 684626317392527492)) (lf 31339638579221) (lf 122060489179290) (lf 89620666974236)) (node (node (lf 720655664502898824) (lf 1826932) (lf 720655664502898824) (lf 720655664502898824)) (lf 12550824107) (lf 7584211023) (lf 9150503874056812068880)) (node (node (lf 828750302635262088) (lf 74773770665992) (lf 828750302635262088) (lf 828750302635262088)) (lf 8486430125394151096454) (lf 2023615) (lf 1008905283046899740)) (node (node (lf 352291) (lf 13154091076) (lf 352291) (lf 352291)) (lf 61028331806795) (lf 3490121) (lf 1117004865827602476)))) (node (node (node (node (lf 1204363) (lf 1008919578308886580) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 6789203551122010554406) (lf 32438747504683) (lf 32438747504683)) (lf 101553901283135817486237712) (lf 3309923)) (node (node (lf 7453250302387237781643) (lf 891817738707189768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7010591510958326464662) (lf 1876131) (lf 117658683621420)) (node (node (lf 86321931657363) (lf 122608835002438) (lf 86321931657363) (lf 86321931657363)) (lf 516143) (lf 1974511) (lf 864774695634173976)) (node (node (lf 10537361557) (lf 828739304229896204) (lf 10537361557) (lf 10537361557)) (lf 57730333810761) (lf 3375385) (lf 900818886352863272))) (node (node (node (lf 2617319431) (lf 1117015865104990262) (lf 2617319431) (lf 2617319431)) (node (lf 11745452199) (lf 909828287583830072) (lf 11745452199) (lf 11745452199)) (lf 14094467220) (lf 3375481)) (node (node (lf 918820095354028164) (lf 122605479329812) (lf 918820095354028164) (lf 918820095354028164)) (lf 35737953542185) (lf 16040911047) (lf 1116999922857476160)) (node (node (lf 10268893319) (lf 12818743400) (lf 10268893319) (lf 10268893319)) (lf 1614019) (lf 16712130775) (lf 7084369463003828371480)) (node (node (lf 1564833) (lf 97867675353126) (lf 1564833) (lf 1564833)) (lf 120410416455883) (lf 3457325) (lf 927851479636181032))) (node (node (node (lf 22541666230281) (lf 8855355999663247949896) (lf 22541666230281) (lf 22541666230281)) (node (lf 92487031301390908245950482) (lf 108858631225414) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 48934106505241) (lf 89620398538776)) (node (node (lf 1187857) (lf 14966931530) (lf 1187857) (lf 1187857)) (lf 136901614280857) (lf 1925291) (lf 79167790317584)) (node (node (lf 84122774184073) (lf 765686708812726280) (lf 84122774184073) (lf 84122774184073)) (lf 8412634141899923931268) (lf 16712122552) (lf 9150512885654113337368)) (node (node (lf 4362346513) (lf 107764488110136) (lf 4362346513) (lf 4362346513)) (lf 51132458688525) (lf 3473729) (lf 864791188308672556))) (node (node (node (lf 900803498022609030) (lf 1008923978100293710) (lf 900803498022609030) (lf 900803498022609030)) (lf 1387139475112869908) (lf 1826911) (lf 123156242333724)) (node (node (lf 10403094675) (lf 122607492825138) (lf 10403094675) (lf 10403094675)) (lf 855786745484361882) (lf 16175194343) (lf 1117015862554853392)) (node (node (lf 6107389979) (lf 93467883945996) (lf 6107389979) (lf 6107389979)) (lf 44535120453701) (lf 8658034801) (lf 1008918477186629660)) (node (node (lf 1466531) (lf 13288407110) (lf 1466531) (lf 1466531)) (lf 113813078204559) (lf 3359055) (lf 136354475212844)))) (node (node (node (node (lf 872488965) (lf 1117015864970772532) (lf 872488965) (lf 872488965)) (node (lf 129205167022219) (lf 7305793459875714990136) (lf 129205167022219) (lf 129205167022219)) (lf 14698602707) (lf 3285391)) (node (node (lf 42334217707533) (lf 12818939916) (lf 42334217707533) (lf 42334217707533)) (lf 9076653868811560468630) (lf 1990891) (lf 963865988708352046)) (node (node (lf 99516339658901) (lf 122609103437898) (lf 99516339658901) (lf 99516339658901)) (lf 1564847) (lf 16577880275) (lf 6641611576436974796824)) (node (node (lf 10805813389) (lf 76972793921548) (lf 10805813389) (lf 10805813389)) (lf 99135754527527676485877768) (lf 3522841) (lf 864791188308672552))) (node (node (node (lf 9597689991) (lf 1117015865373425722) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 101162855039032) (lf 16040452263) (lf 16040452263)) (lf 48934106587207) (lf 3539321)) (node (node (lf 5301723147) (lf 14966636582) (lf 5301723147) (lf 5301723147)) (lf 66524279119913) (lf 15503777959) (lf 123158993854540)) (node (node (lf 14429642899) (lf 630578721601978376) (lf 14429642899) (lf 14429642899)) (lf 1613893) (lf 16577781975) (lf 9150404799263056248856)) (node (node (lf 1564827) (lf 11140825126) (lf 1564827) (lf 1564827)) (lf 120410416439435) (lf 3375413) (lf 123158993141800))) (node (node (node (lf 79791760605864921497911300) (lf 1008923977697640520) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 133603213615283) (lf 1794139) (lf 810737553325326360)) (node (node (lf 10035389081661512728584) (lf 14966997074) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 9150449853405433594008) (lf 1974507) (lf 123154966347792)) (node (node (lf 101715631349909) (lf 828737105206640648) (lf 101715631349909) (lf 101715631349909)) (lf 98531217821732469624815622) (lf 1056891) (lf 9150666008041444212760)) (node (node (lf 10805780625) (lf 12348751928) (lf 10805780625) (lf 10805780625)) (lf 51132458639373) (lf 3178821) (lf 1116998268757737516))) (node (node (node (lf 5033271307) (lf 1117015866715603022) (lf 5033271307) (lf 5033271307)) (lf 101167217918100) (lf 1843423) (lf 102265520603176)) (node (node (lf 14161207443) (lf 122607895248952) (lf 14161207443) (lf 14161207443)) (lf 12550840477) (lf 16040943791) (lf 783709901133512728)) (node (node (lf 14698127515) (lf 111060070252556) (lf 14698127515) (lf 14698127515)) (lf 48933703852103) (lf 3187075) (lf 1117015863360159772)) (node (node (lf 100617059360903) (lf 720976) (lf 100617059360903) (lf 100617059360903)) (lf 1071978770998018190) (lf 3227987) (lf 1008918478394589230))))) (node (node (node (node (node (lf 1106053) (lf 7379517383576880857140) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 852056) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 62127843434569) (lf 3277145)) (node (node (lf 11476770955) (lf 1080987070501879898) (lf 11476770955) (lf 11476770955)) (lf 101717107957911) (lf 15101313184) (lf 15033720872)) (node (node (lf 29138736029715) (lf 1004413780731969604) (lf 29138736029715) (lf 29138736029715)) (lf 1581213) (lf 1974385) (lf 900803493189976088)) (node (node (lf 14698373275) (lf 6789149493632830849036) (lf 14698373275) (lf 14698373275)) (lf 57729259986953) (lf 3326221) (lf 15032746024))) (node (node (node (lf 9463472261) (lf 1008916279908171830) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 882806689014251576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16309182611) (lf 3506545)) (node (node (lf 112709673787531) (lf 122604942393356) (lf 112709673787531) (lf 112709673787531)) (lf 66524279136309) (lf 7047258181) (lf 900819991971561526)) (node (node (lf 12147990677) (lf 14966227024) (lf 12147990677) (lf 12147990677)) (lf 1581241) (lf 1675403390463279156) (lf 7084360455804573614104)) (node (node (lf 270351) (lf 9932767252) (lf 270351) (lf 270351)) (lf 13490503816) (lf 3359007) (lf 123157785034792))) (node (node (node (lf 13355835527) (lf 1008919579114192960) (lf 13355835527) (lf 13355835527)) (node (lf 16174817425) (lf 891820483728162884) (lf 16174817425) (lf 16174817425)) (lf 135804116066455) (lf 3383707)) (node (node (lf 11745239183) (lf 12819300408) (lf 11745239183) (lf 11745239183)) (lf 66524279021593) (lf 66527500509225) (lf 131956429054064)) (node (node (lf 1253401) (lf 107761266884616) (lf 1253401) (lf 1253401)) (lf 13758963909) (lf 66528306077785) (lf 9150449835259330035736)) (node (node (lf 1564815) (lf 11409358890) (lf 1564815) (lf 1564815)) (lf 8634058124478159274122) (lf 3359035) (lf 123159932780584))) (node (node (node (lf 110510650499205) (lf 1008923977966075980) (lf 110510650499205) (lf 110510650499205)) (lf 8929061900174174208146) (lf 122060489244874) (lf 123156242300952)) (node (node (lf 9731940489) (lf 1564776) (lf 9731940489) (lf 9731940489)) (lf 32439015923739) (lf 131957100675276) (lf 1008916277358034960)) (node (node (lf 828750302635278484) (lf 891787498916200456) (lf 828750302635278484) (lf 828750302635278484)) (lf 127008023109831) (lf 115457138689183988937637950) (lf 123155771621404)) (node (node (lf 15101075617) (lf 111063828348996) (lf 15101075617) (lf 15101075617)) (lf 112713499443340) (lf 3162439) (lf 963882476215304236)))) (node (node (node (node (lf 1138823) (lf 1008916279773954100) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 950376) (lf 57727112241161) (lf 57727112241161)) (lf 44535388905489) (lf 3318163)) (node (node (lf 11476885643) (lf 1004384089891045384) (lf 11476885643) (lf 11476885643)) (lf 100617327796375) (lf 106994141370981130044981282) (lf 100066497314860)) (node (node (lf 10182836929063844724740) (lf 122608834707526) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 532543) (lf 1657395039200723024) (lf 1080947480969150488)) (node (node (lf 51129237020685) (lf 828739302619283468) (lf 51129237020685) (lf 51129237020685)) (lf 57730333745221) (lf 3277077) (lf 1116988373152940072))) (node (node (node (lf 13221601413) (lf 9150503894947532996662) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 909828285704781880) (lf 1433647) (lf 1433647)) (lf 14161584277) (lf 3309941)) (node (node (lf 702640716170477700) (lf 14966489108) (lf 702640716170477700) (lf 702640716170477700)) (lf 31339772715033) (lf 7047274567) (lf 123157785894970)) (node (node (lf 5838675991) (lf 14966128728) (lf 5838675991) (lf 5838675991)) (lf 581699) (lf 7986667575) (lf 1008905282778464280)) (node (node (lf 1319067) (lf 828743702276407316) (lf 1319067) (lf 1319067)) (lf 58829979639883) (lf 3162407) (lf 1080969471201902632))) (node (node (node (lf 7305658333200028598407) (lf 1117015865776078912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107700368) (lf 108857557385286) (lf 16107700368) (lf 16107700368)) (lf 1108007568553853078) (lf 819744752043212816)) (node (node (lf 11745222791) (lf 13289119814) (lf 11745222791) (lf 11745222791)) (lf 106115288719513) (lf 7181262891) (lf 702640709391581200)) (node (node (lf 48932092846089) (lf 9127559176) (lf 48932092846089) (lf 48932092846089)) (lf 15369609413) (lf 113643749955258445145505848) (lf 1008918476918194200)) (node (node (lf 2214830097) (lf 11946131506) (lf 2214830097) (lf 2214830097)) (lf 44535388921869) (lf 3375425) (lf 918829986595848236))) (node (node (node (lf 7379382255801213173892) (lf 1117015866581385292) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 64325255864371) (lf 51133398229021) (lf 89620667007004)) (node (node (lf 1204243) (lf 122606687518758) (lf 1204243) (lf 1204243)) (lf 12550824091) (lf 7584210991) (lf 1008919575892967440)) (node (node (lf 1269787) (lf 74773770731528) (lf 1269787) (lf 1269787)) (lf 8486466154191170060422) (lf 1958111) (lf 1008911880116764700)) (node (node (lf 417827) (lf 13154189380) (lf 417827) (lf 417827)) (lf 43435743043599) (lf 3162443) (lf 123159127375916)))) (node (node (node (node (lf 1335435) (lf 1008923976355463220) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 828753596807315494) (lf 58827026571307) (lf 58827026571307)) (lf 12396716465226540187664) (lf 3211625)) (node (node (lf 1155085) (lf 1004413776705437704) (lf 1155085) (lf 1155085)) (lf 9076653869361651925158) (lf 1925351) (lf 15033720876)) (node (node (lf 10268876947) (lf 122609103142986) (lf 10268876947) (lf 10268876947)) (lf 1581247) (lf 1990771) (lf 918817891967926296)) (node (node (lf 10537361549) (lf 828739305035202572) (lf 10537361549) (lf 10537361549)) (lf 48933703852041) (lf 3408153) (lf 918833285130780712))) (node (node (node (lf 4764803079) (lf 1008916280176607290) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 101160975990840) (lf 11745452175) (lf 11745452175)) (lf 14094467220) (lf 3424633)) (node (node (lf 918820095555379332) (lf 122605479362580) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737953542169) (lf 16040911015) (lf 123158725419080)) (node (node (lf 12282175639) (lf 76974940848136) (lf 12282175639) (lf 12282175639)) (lf 1630403) (lf 16712130743) (lf 7379517368183718068248)) (node (node (lf 1826977) (lf 101166210285606) (lf 1826977) (lf 1826977)) (lf 129206509478091) (lf 3359023) (lf 123158724673576))) (node (node (node (lf 40133852274697) (lf 9150503904843137646664) (lf 40133852274697) (lf 40133852274697)) (node (lf 92487031319405306755432466) (lf 6980042832) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 66526426882073) (lf 107212584583192)) (node (node (lf 44531361882121) (lf 1564752) (lf 44531361882121) (lf 44531361882121)) (lf 136902151184537) (lf 16040943819) (lf 918813493921382416)) (node (node (lf 101715094462613) (lf 7231952413996934955016) (lf 101715094462613) (lf 101715094462613)) (lf 1630279) (lf 16712122552) (lf 1008923974476415000)) (node (node (lf 10805813401) (lf 108863999754296) (lf 10805813401) (lf 10805813401)) (lf 51132727140421) (lf 3506497) (lf 918834384642424876))) (node (node (node (lf 900803498022609028) (lf 1008926177123582030) (lf 900803498022609028) (lf 900803498022609028)) (lf 12416622771) (lf 778331) (lf 10939105320)) (node (node (lf 12013707411) (lf 882810542673657912) (lf 12013707411) (lf 12013707411)) (lf 12953542837) (lf 16175194319) (lf 702645107438092312)) (node (node (lf 10537361555) (lf 97865930522636) (lf 10537361555) (lf 10537361555)) (lf 48933166964805) (lf 8658034753) (lf 1008919576698273820)) (node (node (lf 1368103) (lf 13556645962) (lf 1368103) (lf 1368103)) (lf 1071978770998051014) (lf 3490127) (lf 7527172397661583638574)))) (node (node (node (node (lf 4630585349) (lf 7379562420672666271798) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 7453367412465659838520) (lf 837765199679471754) (lf 837765199679471754)) (lf 16309215443) (lf 3375473)) (node (node (lf 42334217805837) (lf 14966423564) (lf 42334217805837) (lf 42334217805837)) (lf 1515577) (lf 1925283) (lf 123156980588590)) (node (node (lf 10537345173) (lf 122609640030288) (lf 10537345173) (lf 10537345173)) (lf 1441187619047669792) (lf 16577880243) (lf 8043564126041450856472)) (node (node (lf 10537312397) (lf 91269397528596) (lf 10537312397) (lf 10537312397)) (lf 110514274869385) (lf 3375389) (lf 900819985864507432))) (node (node (node (lf 10134560903) (lf 7527172407557188288576) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 101161244491832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 103366625961301253300994070) (lf 3187075)) (node (node (lf 5301723143) (lf 12819185706) (lf 5301723143) (lf 5301723143)) (lf 66524279119897) (lf 1108016365720617126) (lf 123158993141827)) (node (node (lf 12282159239) (lf 81372987424776) (lf 12282159239) (lf 12282159239)) (lf 11953940561512800755778) (lf 16577781943) (lf 9150422813661565763608)) (node (node (lf 1826971) (lf 11140923430) (lf 1826971) (lf 1826971)) (lf 129207314768011) (lf 3391797) (lf 1080976068271767592))) (node (node (node (lf 79791760605869319544422404) (lf 1008926176720928840) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 133603213631667) (lf 51133398278219) (lf 819744752580083736)) (node (node (lf 79724190736521) (lf 1564760) (lf 79724190736521) (lf 79724190736521)) (lf 1116994424628740248) (lf 1925325) (lf 1116971880478507024)) (node (node (lf 101715094446217) (lf 7305793433487435923464) (lf 101715094446217) (lf 101715094446217)) (lf 118211393167559) (lf 1056887) (lf 900805692213231644)) (node (node (lf 12953329817) (lf 12348784696) (lf 12953329817) (lf 12953329817)) (lf 13758980293) (lf 3195205) (lf 918844280247222316))) (node (node (node (lf 2885804043) (lf 1008926177660452950) (lf 2885804043) (lf 2885804043)) (lf 1499191) (lf 1827035) (lf 105564055535656)) (node (node (lf 12013756563) (lf 105015709237304) (lf 12013756563) (lf 12013756563)) (lf 1532085) (lf 16040911055) (lf 810731499300388888)) (node (node (lf 12550627475) (lf 9395896332) (lf 12550627475) (lf 12550627475)) (lf 57729796874311) (lf 3219847) (lf 98959536521256)) (node (node (lf 127005875364007) (lf 753744) (lf 127005875364007) (lf 127005875364007)) (lf 8781650092016033906830) (lf 3342675) (lf 8043744282121173909550))))) (node (node (node (node (node (lf 1138821) (lf 9150404814656219037748) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 950360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 44535523123217) (lf 3490139)) (node (node (lf 13624254603) (lf 1117015867520909402) (lf 13624254603) (lf 13624254603)) (lf 101717107859607) (lf 15101313184) (lf 136350381572136)) (node (node (lf 29139004497941) (lf 122608700489796) (lf 29139004497941) (lf 29139004497941)) (lf 1482909) (lf 13577380161132323209296) (lf 918817891967893528)) (node (node (lf 8043618171440365453450) (lf 747674510937079820) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 48933703852101) (lf 3457297) (lf 136347495268392))) (node (node (node (lf 10000343173) (lf 8855337975369133785142) (lf 10000343173) (lf 10000343173)) (node (lf 20133027882) (lf 891813886658396216) (lf 20133027882) (lf 20133027882)) (lf 133605361377491) (lf 3539313)) (node (node (lf 86321394720901) (lf 1004418175020449804) (lf 86321394720901) (lf 86321394720901)) (lf 35737953558569) (lf 7852564549) (lf 963870386754863158)) (node (node (lf 6641530511650192507012) (lf 122609640079442) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1581217) (lf 2023543) (lf 7379508360984463310872)) (node (node (lf 221199) (lf 9932832788) (lf 221199) (lf 221199)) (lf 13490487432) (lf 3408159) (lf 1116994970222805032))) (node (node (node (lf 11208417415) (lf 1008923977160769600) (lf 11208417415) (lf 11208417415)) (node (lf 12886327440) (lf 891820485338775620) (lf 12886327440) (lf 12886327440)) (lf 1108007568553951430) (lf 3408255)) (node (node (lf 13892722831) (lf 14966784056) (lf 13892722831) (lf 13892722831)) (lf 106115288719541) (lf 108807751488355205487820872) (lf 136354475565176)) (node (node (lf 31337759285257) (lf 108860778528776) (lf 31337759285257) (lf 31337759285257)) (lf 112713432342661) (lf 66528306077753) (lf 7527172385566955733016)) (node (node (lf 1826959) (lf 101167015591986) (lf 1826959) (lf 1826959)) (lf 1679437) (lf 3391803) (lf 131956428636200))) (node (node (node (lf 110511187370117) (lf 1008926176989364300) (lf 110511187370117) (lf 110511187370117)) (lf 8929061901273685835922) (lf 999919527894007962) (lf 1116982327987077144)) (node (node (lf 10805715085) (lf 1826920) (lf 10805715085) (lf 10805715085)) (lf 11585104751532957909018) (lf 1957999) (lf 9150485859658302554128)) (node (node (lf 828746454143238280) (lf 891787499989942280) (lf 828746454143238280) (lf 828746454143238280)) (lf 8486466157489772093634) (lf 2023663) (lf 1116978477548240924)) (node (node (lf 8265006124671490523280) (lf 13153992772) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1695823) (lf 3211591) (lf 123158993141804)))) (node (node (node (node (lf 1204359) (lf 8855337974269622157364) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 7305676356389798494246) (lf 57728185999369) (lf 57728185999369)) (lf 62127843418129) (lf 3514795)) (node (node (lf 13624369291) (lf 12818907144) (lf 13624369291) (lf 13624369291)) (lf 135801968418983) (lf 1892581) (lf 102265520603180)) (node (node (lf 10182836931262867980292) (lf 1004418178912763974) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 516155) (lf 13577380161132323209296) (lf 1116976278524985368)) (node (node (lf 10477894764999764770828) (lf 828739303156154380) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 48933166948361) (lf 3293461) (lf 819754091852234792))) (node (node (node (lf 13221666949) (lf 1008919578443104310) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 909828285973217336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1720516) (lf 3342709)) (node (node (lf 918813498284261508) (lf 1004411578487455764) (lf 918813498284261508) (lf 918813498284261508)) (lf 66524279136297) (lf 7047274535) (lf 1116994973108994106)) (node (node (lf 5838921751) (lf 12818743384) (lf 5838921751) (lf 5838921751)) (lf 614467) (lf 16712130803) (lf 8855247886883911794712)) (node (node (lf 1319063) (lf 891794097059708948) (lf 1319063) (lf 1319063)) (lf 99740291179273090748661770) (lf 3391789) (lf 1116998268757737512))) (node (node (node (lf 1122313) (lf 9150666030031676768320) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 108858631127110) (lf 1466419) (lf 1466419)) (lf 9076798001593970114710) (lf 837759150552727568)) (node (node (lf 13892706439) (lf 14966898758) (lf 13892706439) (lf 13892706439)) (lf 136902151184567) (lf 1958123) (lf 1008892088101863440)) (node (node (lf 84628054252200188107210772) (lf 9127657480) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 13758931077) (lf 2040054) (lf 9150503878454858579992)) (node (node (lf 4362346525) (lf 11946229810) (lf 4362346525) (lf 4362346525)) (lf 51132458688581) (lf 3408193) (lf 819754091852234796))) (node (node (node (lf 900799099506311300) (lf 9150666036628746534988) (lf 900799099506311300) (lf 900799099506311300)) (lf 64324987412501) (lf 191321265094684) (lf 819744752848519196)) (node (node (lf 3422724115) (lf 122606955659306) (lf 3422724115) (lf 3422724115)) (lf 12550758555) (lf 7449731119) (lf 1008923973939544080)) (node (node (lf 3959660571) (lf 74774576168968) (lf 3959660571) (lf 3959660571)) (lf 8486466157489704943750) (lf 1958079) (lf 1008916278163341340)) (node (node (lf 1368227) (lf 13288210502) (lf 1368227) (lf 1368227)) (lf 61028197556239) (lf 3195211) (lf 123159664312364)))) (node (node (node (node (lf 1335443) (lf 1008926175378751540) (lf 1335443) (lf 1335443)) (node (lf 102816082649227) (lf 828753597881057318) (lf 102816082649227) (lf 102816082649227)) (lf 1728595) (lf 3260777)) (node (node (lf 24740957921293) (lf 1004418174752014344) (lf 24740957921293) (lf 24740957921293)) (lf 9076653869361651925142) (lf 1990887) (lf 131952334995500)) (node (node (lf 10537312403) (lf 1004418179181199434) (lf 10537312403) (lf 10537312403)) (lf 1564859) (lf 7852679251) (lf 123155503218712)) (node (node (lf 88521223348365) (lf 891789699013197836) (lf 88521223348365) (lf 88521223348365)) (lf 57729796874249) (lf 3424537) (lf 123157382332456))) (node (node (node (lf 2617368583) (lf 1008918479199895610) (lf 2617368583) (lf 2617368583)) (node (lf 16040452267) (lf 101161244426296) (lf 16040452267) (lf 16040452267)) (lf 1605780) (lf 3449251)) (node (node (lf 1171471) (lf 122605479559188) (lf 1171471) (lf 1171471)) (lf 66524816023605) (lf 16577781959) (lf 1117002669690388552)) (node (node (lf 14429659287) (lf 6124949611188743929864) (lf 14429659287) (lf 14429659287)) (lf 1663171) (lf 16577880279) (lf 7527091320773662916632)) (node (node (lf 1269911) (lf 11140726822) (lf 1269911) (lf 1269911)) (lf 113813212455051) (lf 3408175) (lf 1080973869248479272))) (node (node (node (lf 40134926016521) (lf 7896134315027861192776) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617462112403) (lf 7785349200) (lf 100617462112403) (lf 100617462112403)) (lf 66526426767385) (lf 89620398571544)) (node (node (lf 10035172900632860393480) (lf 1826896) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 864792845495992472) (lf 16040943787) (lf 123154966315024)) (node (node (lf 101715094462601) (lf 828737103596027912) (lf 101715094462601) (lf 101715094462601)) (lf 47834058006599) (lf 2039992) (lf 1080987066072694808)) (node (node (lf 10805813393) (lf 111063023042616) (lf 10805813393) (lf 10805813393)) (lf 44535388872717) (lf 3522881) (lf 1116992771199516716))) (node (node (node (lf 1138699) (lf 9150566958536455831630) (lf 1138699) (lf 1138699)) (lf 12148170901) (lf 778327) (lf 98966985670696)) (node (node (lf 14161191059) (lf 105015709139000) (lf 14161191059) (lf 14161191059)) (lf 12953542813) (lf 16175194287) (lf 1008892088638734360)) (node (node (lf 10537361547) (lf 101164465455116) (lf 10537361547) (lf 10537361547)) (lf 57729259987013) (lf 8657969217) (lf 1008923974744850460)) (node (node (lf 30239724216359) (lf 13556744266) (lf 30239724216359) (lf 30239724216359)) (lf 999912930287337614) (lf 3211601) (lf 1008916279371300910)))) (node (node (node (node (lf 1409392645) (lf 1008911881861595190) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422562) (lf 882806687403638840) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14430134419) (lf 3441009)) (node (node (lf 81000833945388945089052676) (lf 1004400582834143244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 35737953558581) (lf 1990819) (lf 819754099167117364)) (node (node (lf 10268876933) (lf 14965997648) (lf 10268876933) (lf 10268876933)) (lf 1441222253865320504) (lf 16309182643) (lf 9150368770466037219352)) (node (node (lf 720662262378037388) (lf 93468420816916) (lf 720662262378037388) (lf 720662262378037388)) (lf 13490503876) (lf 3391773) (lf 123157516566568))) (node (node (node (lf 11208302727) (lf 1008916280579260480) (lf 11208302727) (lf 11208302727)) (node (lf 12953444497) (lf 101162049798200) (lf 12953444497) (lf 12953444497)) (lf 103367511432038939215151126) (lf 3219847)) (node (node (lf 5301985295) (lf 14966669354) (lf 5301985295) (lf 5301985295)) (lf 35737953443865) (lf 66528037642313) (lf 1080976071694614604)) (node (node (lf 14429642887) (lf 91268592222216) (lf 14429642887) (lf 14429642887)) (lf 97926681079912863791333380) (lf 16577650871) (lf 7379562404179991855128)) (node (node (lf 1237135) (lf 11141021734) (lf 1237135) (lf 1237135)) (lf 8634058124478226456770) (lf 3359031) (lf 1117004865827602472))) (node (node (node (lf 84122371432583) (lf 1080987069293920328) (lf 84122371432583) (lf 84122371432583)) (lf 6863008549520194945170) (lf 67626206978123) (lf 837759151089598488)) (node (node (lf 9731956877) (lf 1826904) (lf 9731956877) (lf 9731956877)) (lf 1116998273120780440) (lf 1974501) (lf 7527082309176361648144)) (node (node (lf 101715631349897) (lf 882780299124572168) (lf 101715631349897) (lf 101715631349897)) (lf 127007486189767) (lf 1056879) (lf 918820090991149084)) (node (node (lf 15100813465) (lf 12348883000) (lf 15100813465) (lf 15100813465)) (lf 112713566560397) (lf 3260741) (lf 123158724673580))) (node (node (node (lf 5033517067) (lf 9150566962934502342742) (lf 5033517067) (lf 5033517067)) (lf 31339772796967) (lf 1827031) (lf 107215269134376)) (node (node (lf 14161240211) (lf 105015709335608) (lf 14161240211) (lf 14161240211)) (lf 1532061) (lf 16040911023) (lf 819738698689347608)) (node (node (lf 14698111123) (lf 9395994636) (lf 14698111123) (lf 14698111123)) (lf 44535120453641) (lf 3285391) (lf 105557411594280)) (node (node (lf 819750800901554310) (lf 852048) (lf 819750800901554310) (lf 819750800901554310)) (lf 44535523156041) (lf 3359063) (lf 9150566940944269787182))))))
set_option maxRecDepth 524288 in
private def p18170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f6006806a8c6f075456540db8172036a315c1010a3e0992311c1ef0d1103ce01580f28bf7128c2fd462183de1aca2dcc1ef156d073619b85b880eb115403a40d7839a035a30dc47d1579185632a86688c271984410460f80462a8a196c32d0c29038e01280e28c0f008c54245d98a62153a118c31304610a0e188828283f307a40fc43af865e0eba117c313045d09560f6825486430c34190431f861a0c7a18ec30d06390cfe195833e86b30cb41ac45d78bb2175a2cdc5d90b3506ae30781aa8b47183c2d145f58c1e17d22f5c60f0c0d162630785888b97183c2f545998c1e1662001c5cb000516162e585848b07172c2c146118c4618822d9c6230b65180631b86008b8f19042e345bd8c8216f22d7c6410b5d16a632285a88af319142bc45ff8c8a17fa2f9c6450be5171632285c48b7f19142df46058c3618aa2fcc61b0c0917de31f85f6891b18f424644778c7a11da2d5c63d0bf1159632385648b53190c2b2448d8c2212322d2c613091906ae2d581aa8b0316a40d545798b4a06aa001c581000511de2bc800285cf0c3c17342e9861e0ba2230c47508c110fe23b843e887b11dc21e444188ee11021f8c47907e110662058a6087630cbc1d843318662106211ac1f104692b0623e8ac0890b11ec2424ab383de2aca553c47f154d2a7628f8a9c95270cdc5494a79865629e20ecc1d914e92a361878a8c952b0cdc54a435b865a0d6a544c333151118e61998638952311f4548423d863608f21fec48107f908760f8821c844307c4110421f83e2087a1a9c33306a5119623e8464878b0cdc1e243bf866e0efa1fbc48107ed0fd624083f487f712041fd429586320a5214cc31905310a6e18c829a85e70c5c179420583de0812100c1ef0401081e0f78206844707c4111425f83e6097a131c1f304c510ae19c842a83ff07bc0ff436d866a0db2227c47f089d113623f844c889711fc225429386320a4a14bc319052d099e0f9826684c307cc130426583e60992112c1f104490dbe19a836e86d70cd41b54367866a0d9a1b4c33506d10f0619b83c087870cdc1e1444788fe111a224c47f089111a623e846888cf11f4233446b88fa11aa531c33714c5120e23d8482819b0cd40664aab83e22aaa53bc47f14ed2a1e0f98a8694fb0c6453e4acd804e2ad409345978c6e165a565c11d02c5080e25d82028b4f169c0d54ac980a6250a359c1370d66058a2e1c6370b852b1e02181c8958b148c1a085e10c592a2e0778a8a846b08d404482209587136c26f84a09583060c2344abf807e012c1d140cd809612ec1b740c9819a032400c434186560d02557cabf155e1c14154879c955f0afc5574abf8e7e207415687a8957b060c06081c89573076c0b044f189e613c4250467f863204d414946358c6e18d2330c6610cfe1c0c15586fe8cff0b0c158879a8cc30b1415782c10e6519563308655058619fa330c2c505821982550c03f004e01aa545c32b0046043455083409043208455c46b388fe299c559853b08991a265458ab1094119a634486b3057e19a255dc7590f92014c379448583be1212410c821057e0aa43d048218f5e0ab44104ab98e761c3c1538744956f2ac45594ab5801e01aa559c03f04092ac625c84b50ae1094e0f68252955f1cd4153873e955b076c0b44aab89b202441114aa9894a132a511c4ff09f61282405c45710b5201e22a845310c11cc651187311016200c161880690170aa4158880a8e63288c398872105561c92553c137089518360d681b702c5178630685e0954b06b40db81688b1f18342c74aa386560f6c0c68a79150a2a862f185918b961642533c4bb14cd162e243858a8b7308f404580d10781121e31e85b883cb11ec0f28486953f076c0b5c0c701d5059e0b381af02d52a76080842a85030c441404a9b866a0114068836e840707bc025823b040516d632285b4838b06cc0e280ea8b3f19042cf4a9983ba02d609b8168816302c400380b4952f07bc1014a95810e0f02533c1ef14cd0fe624080d107f12a4e04383c2952310842344a8f826a07741668168951b15640b982e6951713c42b84a89805e0d4a543c51f0202098a542c26f01de043a1adc4b100720d6a541c5ff0c8a164a540c57b0bb50cf6195833c94ff009407280ae86870cac1a140e38336038c056457f8afe18ac2924a7d8a7e050414b4a7b82b2054c0e44a79894e008c1a14a778a7e0504225458d8c36163231cc02d06a501d6096852902a215342cc860f0c7101ce03a800500e529d623d848694e70cdc539415b94ea056c0934a7581e207240aa812694e7136404883c081e7049c00980f101ce02b2078c0f301e207221fcc50107f129c602480188bdb12041fc45e58c7a17b22bdc57b0bc9179e2f385ee90e304dc0e4463188ba10ec4384615895a0d622bec57d0c2917ee26584890a41179e2be85e68be317c431885fa8b5b18f42d645878c46161a537c13b027e0062536c13d02720062535c13302620062534c17b08d1299e025820486470c3419140d7812e035a532ca65056e0a7c15987a094cb299441082a10f5d299615282bb0f35288e5118a65057a0a943994a6594462084151874494470adc14f82b50e75287650e8a2307a228ba50ec3d307b62872531c17702f60f0a530c40510c5297e20683ff0dd92976205840110b1296e02180470391) (ReplayFast.packedGroup 6 0x1e61c68387124500de2eb863a800701e446088c904fe231444d8317062a000c01b8b3b115500de001807d0c5a23a428c826f006d01f62c788e9062e0c5430381890611000e13c8003115500de2538524800723a428c84a7004603bc134832b1136222c00d830b0a4a2ce4314862d0c5e22f4243858f0bc2094c12a810f021a0d0c09582e50396000c2bc859d03220f5446a400383d201f401b800284ff230400d827f11d20a740d983190ad629d446e85530a9220ca076c8d5070e237203cc8e9113601e459c88bc80f323245b0889b098e01e418b831904ce03b45a188d90a2e0ec45a188d90a2e2d8444d84c704d2232403c834111560c5c18c8267001203b400980230a4600d422d83310bfa1644264452391a2148c2ef8a7907922352291c0230b1a13260878189016501e65a188d90a2e09a4195849b00f222f429183b10a4a18a42d5833108b62a4c46884cd09910ec61e383e111c2234403f84cd08ba0cc42f883b08a472d0c46c851704d20004291857f0bbd148e24d88d90a2e09a41958343078e14943148079117a06ec26484cd11a211a45a444c9803607a424684af11c9131e5a1831706322bfc21a44ab8012004c0574261801a02ba112c009002602ca03cc31706362d6a02ec5470a4500d61f08b48806311741d8401d872e12b401a84c900b610241ac401b91722ca400e8031111e006c44d401d96ba00c4130801d07c62322018c05d04c20f1c45c8901062e0c6418d81ff04022ca4018800d092a089447288cd111e22f4464838507c6226c03c83dd11aa23441f484cd065a0ebe2f383ae80bb239418d88b9063208040ff84ab0062129413083c712022ca4449833f0bba15f418a888f00ba23144958505098e150c16c8269151524ae18d8315049101762ee857d0bc6160c18c8315041e24ac02e8aa905861e6a00ec01d111d17a62bf85e89257083c00e85e30bba160c2be805d05622aa2449c3770722224a130c92b04c22d8647284a51191098645c892b04c12d7e247849509c92d7659488b886830c5c18c80f504cd09865af8261119223941a08b5c952b134454a4b5d920223341bb8a8b96ba2d84460814502422a2a5b0c319062a2cde30982df11890d0648088cd11ca0ddc2a18b29111e2d7400e88c1068223a42ef8519166d2d7e1308b5e96632cc43c74b5f91ca23a4597881b0a8a2372545ca8b11550986134826111822d845af88c496c309b44744b5f86320c5459a4b5d862e0c6418d81ff001e099c24b820084c30c5c18c831b04c2097c24b800f040d2d6e042822496b30c5c18d8b5789b20244112492b917224ac18d8319091e08025a2cb4510c92d56002835296a713341d74b4590da11543a6492b91722d144954933894609bc4994b518c0a14825a7c4550ddd2d3618c856b062a2d2a23cc479017e06aa5a5c54f05bd2d1618c831b000a07fa499c519168924be52f885908061b92495cb4b06a5240618c831b0976012c10348ff91fe24044978547125524062a58549126523fe47c88ff0a8a24025a5c31914ce2ca41d24b4989a22a4a5a3c04106d92d162a2852296870c5c18c81018202147c1334b4180520d4a59fc3e306a52ce618b831b16712cf618b831b15b92cee0ce83089673021410e4b378c0a148a59acb2f05b12cce28c852296632cc415382ad0e492cc637e82a90f212cbe2b5854e965b0b4c595c12102c92ca618c831b164f00fc0ff480b88aa202a592c5bf0b9903660e980d89647217c42c84090dc92c8609b816294e3072407d8a709107061423441778182030c00c417582ee05d42c4c06300be006206bc0d70b120c82097c52d025e0a0a405c12d0a5210fa2b2c5c70ac9095e536801904ae0a5a403c2b1025614ac1414755900e1d643a484510ea9201e403880b11052c7e3f987df08ae1c5a227c141089d03ee07f80fb03912c7620d844696372b4c09a827702c92c66379840310f505e618b817903912ba606784f515d12bbe11084f915dd2c5e44486f3081221ea58ac50101a20fea288c0cb0a212b3e1098ace96270ba419185c70b9d2c460428b0e95e72bcc19f4b0f89a60882586c6f31112103c4364b0b822a047c00c4b098836112a583cb0702fe097a583ca8708d12c1609c8292960705d408b819e960309445464aff81ea097a57ec14108992bee09b844c95f3003c09345958b2a063a57bc17f039116062cb858095eb00ac0564af3899615f42ee4af1804e190400c4aef89b217b240dc48310352bb653383a495d710b41d34ae986c20fea573c4e101612b960ba817700310a360e4828d04792b8e29b857095c314742b844ef89de08c256fc56704792b76269821e90e311fc4384adb8232044c00c4ad984260ba2568c57715a12b5e190859902a12b56536829895a704d414b40d98646162406c4ad18d66167c2864acf82e615641744acb836206fc0b14abd826a0a6255bc03f152d2a8e0d082e8953f04b40a84a8582f611aa534c1b901d529861d9846a904301a454f455f83aa04740cf4511876e024a285c5110abe142a359c1cf0d1315dc19145898b121752334c47f083629a2330c323045616cc2e94655868a0e9a323c6110a1d189e04380b28b3f175c31345958b3e16520f1c1e314e916662cc85d487370d5c1cd46458c8201ba321c089012217b2320c03b007a072231fc4f507f5)) (q (ReplayFast.packedGroup 6 0x8821bbca5514920ddc52648e9825a23a22d3c5c70b4d258e3ef87ed07fe1f9a4b0ca39144e0ddc50f447585d6087a188c4750621257e0a0829a8acb159c2a7431186221592498c9a9126228324aeca01134a09bc4e4414f820e053a4a2c04107ed24c613789ce925b0dcc4f6492b85f20c0c132492990be115c44445cb90d227fa283ca8302a10e6e2028573097e114428385cb073521a643489e6912f04ac44b4927820e0fc22cac52908810fc60e58595029d06a60d483f09247101442245818b02053a48dc0fd0391244e0a082988b97172c31248cf919e1fca46cc0fd11b1243e175827a920723840258501111523ce2ba88e88e870b143a148ed808e0812474c1d115ad22ae4fd88ab1409201e0418806871f23a41c78395070e25121c7c9e7071e2522474c94b13f60e2c4f448e180962a5a2ebc57503a2175a2a6c1d1006f0c8401b854c91b30bb413248d1800e003403847d7807e00f414d40bd800a02f23e9c7d30fae0a7c3ed477d857a1df2467c4550fdd22e60028632900f0654056463b805622e2319c083032a02ca2ebc807164a0c820d1c6330c7616fc2eb828303460c82466c2ef04451f4e15282b70fa523061ab8440917b03c409348b9833a049c00980ac916f03ec21548b58a561532459c04106d522c6006822081af074c06b405d89460172086c451021918d61648b1a8b732ca42dc41cd86360732257c0fd0c6911e618b8570868312bc1a04313862611e231fc0c70c7d22be1be838913c522ae1c9837d13e1189e01683df0c4d226e29f8afc912f14ac1404407880e2c8a449c17b08d122360248368882306dc0d7819e880f2234203841110f1223637684050de1222e259836a90ff15bc2b3847f027e1134022c045039121f652f86e9080e218a379c6f30de2102c37446f38822103443546ef83ae030c0e4437990fa1bbc1bc83850de51bbe43e86ef12be0df44b0487d90fe0de443e86f290ff1bbc4ae487d86f20e5c52246f38de6292a1bcc38b06f121a61bb838913dd0de61c88379149d1bce1cb837f148d1bbe377896b06ee258a377c38906e6259a323cab1040a04cc5634635837a06ec2fccae104c916ae24080c7039113e627c84a08b1702e420484eb07e1160e04282228a47076c30d858908fa2bda0b5c1d7015605aa264c2ab05521d6223bc26f118511661a28070878b10043e0438188fe12041c043ad833a2bd21ccc02909110cde23f84810731027e23f84810761016e264872c806710ec43f4031895200b459f401d8062121c1ee88ad0a46235c00e847d090213441e2800d00ee001c24383dd078e239c46585ab0bc6177c2c285f900b6027c0c48487078e16ac2ef85f90712129423e848109a20f140098007112200cc19b8127118e09a413b88c311d614642a38ac480b7034c448806b00670e240a288df02ba11642a588c6803b121c1ee83c711ce00742c285e30b56232a00ec01d01aa235a00ec48708fa120426883c500ee0f741e388e708fe027c0c4858b11ae232c1c483ad066e176c2f185dd118e15ec2c1857d041e007402d88cf0066033445d433788fa121c1ee8477066e11fc0de8279064a0c242178a9d05e518be07a812686b30fa41ac45e58b3a233a2d5c4a5075916460ae806a8b17129446545238042232a265c4d304450eb619f838d0712247a1ccc4af095a0e0645d80cd119d00c601888b5116210dc1e988b711ce11ec2b488b30a9e15142d58399070222342ce88ae8063238c01885e50a460f4c21688e70ad2153c2c8842d08f6132c22e862f0b160eb2317c3990702225c2ce890e8b2311ec23e892708ba221a291c8e3006217941e9842d11ce16442a2892708ba239c23d847f08fa120443e886710ea0d1442e8357098a24442ce85228b2311ec23f847d126224a422e887d0b22219a2fec5fd0a8e151447d45fd9262152c48145e591ce246c2fe85e50a8a24622fec5690a9d1796473891908f624541ec83930b5721842c5c34510d900c601888ca899711ec23e8886875b11ec43040318ad2153c47188e711d600c42a288de80630eb40184489807e01c21d6c4a5091212bc25683ad004216ac2c543ad88fe120447680cd122500c61ed8021094a0cac04a847f08fa17f448d858b0bb61794018842f06722a7447981ed091a0eb41f28868875b11ec24083ad10f5122e23f847d099500c623f847d0916145401884cb125117f601084a50b16177c30285fd085d181e07a82648bfb129423f847d01ee10ac28a85208be3002455a45e789a20f12258c18d0eed0d6601c84b106b116ae5a885de8b3b11fc2408041073a0da22c8c34508a22172292c5190a4911de23e8481012213641e240bd801a02b205dc0bb017a11da2c6c47f08fa131a2c5c3db068513be05f84ee8aff11ec23f86ef08f611fc2408873080621922b2c5590aca2c022bcc6470ba5148e23d847f0a46150e22887c28a4724b444c8397123d132e07b842a8993115440a44c786722a72243c47d0902113e26883be876301041b4425580d20932086c529025a15d416183210ba2165c300863502a211041c2854c81df03bc28c826f021a162c12a4341871a1294198c54b0416132a185c1ad14d10b965a786f280f71514290403180f60f4c018427f8936088a129c883078907a626984e4832313441e0410f89b20f0a03ec53f089d) (ReplayFast.packedGroup 6 0x9245b184ff06ee222c30a49978a92152c52c488b899e12a4090843113d209ea30ac121086d150e2a187b486ef140427f88b31686159c44586130c2a244c27184a90eaa0ddc36187b491171064468850109fe22cc5a18567111600a44d7488b9686265c20c88d10a0213fc4598567111626be4e789da911713fc267802704f6222c56249978ace244c3aa89da923720a4153884091571304262885e9117124413d82fd12351b0e502820b137115be289839b1686078c5bc80a900c20c0c17e83070d860924280856f068a0e7c5288443085d18562b386130c2a292c14a8259144515be05483450a0201842b383e5073e15bc2258a508d870e6c18180a900d20c1c17e8b7900c2159c52484a916c609241cf850114a2244c30989df085e110c2b7888b13ba1b0c43684c110d5222e49d89d8907f124452447d7841626ea3bbc3db07aa2632361ca1d13160f2c4c640098012003c03845798d8e12c633284550d850e6e289830307351066005801100e10e6e51385670152106444587d715f605741818b71060e078c2a7804f09ce22ac41f8543086e0f8c258839b109a2d74444439b88a213141cd87770af22202258cb1b07260dec22889af132e12c452948ab8152106444588ab0ace1064181830703c6153c41fc4e7107e1ed23ebc3030fad222e020888a8faf159c20c854f05be02a413a82790fae01c4014843686ef0ffc1bb4b71949212a450f441986061062467c8cf0e2d2d2e3e487c308aa1c2a35bc35d1135106605480690ace2d2c054806916c60184267856705961adc124850114a22dc41cf43ff88320ffc435440b88161f1a1ffc41907fe21e22ccc1510b320c725b2c03f16c915be062856f0ada03a407d81c908c7023c231818696f7129c19e4b7981ca02a25bbc08707c202ca491c9230f692ae616087588153144c054494d957225325bac81f055a1d02423c84710992dce3d487b905561e725adc7a90f720b0c382459f8b3e2d8249dc7c7078b0f143dd49379276082c49b4a158242059a3bfc77f0df20b0c3c340a983c60c1c5bb83030ace2dcc2a780a909ce06bc5b18249155a2dd42808b79142a24fc4914a15942a256451f820d16b52de649f87b496ef159c2a783030152159c0d78b630492031407581db05be09d414d4b75835e092414c80c50c26076c0754b6d8b3e1a225adcb5b0f8e10143e04b5b96da1f1a086c1d10219167e2cf8b5a96e7133c1d38b7189520d142724b5380fe2d4a5b7cac103212db63b28ad10f552dae2548a4896d3260410689709573282410689ba929f29ac55c40a98a2602a249fcb67129e24fc105894296cf2d9c107820913792d9e4da820d13bd2d9625a8a96944f1404124487f896a08ec54b40a990fe02a452483e3074d287e13c843690ff12a41d380a8906720cc42845438a861f2235bc2df04ea257a331c76d12910e4650f8957072228e2054c0e70ace133c2898a75144e138c05280a907c60c0c12484ff047621fc1bc854f085e10dc4f4812104f20a543098b65139e1adc35a866296cb1ed45a7ca15147e08344ac483f907e218442f8b650edd21fe2898a270606092405284e3060e039c43f4a278ace153c28984cf09ca12a41838ac7169e14044458379047e039c53a84e7144e1ed25b2c1cf09822cfa513c83f10c2217c3b784c1144d2d3e2898b4e92471c2c22b87c890ff140427f833506ce222c4918011001e21fc511842705fa061a5b1c23b169f0c0c124486f898a130c4374a5d938a08344d8476d93fe08344db4147934e051c4ed46f78dee1db2513cb4f0af315dc2bc86b2943725841c4837d143527c600580150165248e2b384b3144e27c2419ca5d10bd1326264883305861ce2425c83f1246212a5b0c5770641211e42384550e812d76568877a96b715dc2864b5190620aa43ab4b4f88322974428422f842608ba1cdc84b107e211c1cd88449693115c41f4b438ace154a59fc5770a122ce62cf8688835f06bc0df80ea964b09dc21b4b23906e084c3fd46f783a2073c37b491b9236099a419c4c910652c6e444887b080a2182522c9a914892c060db81bf012629aa03ec62b00f9273e4e7875494af100c43c4a3b9472151451d4a35946a295c2a38a5483cf066c0f34a478ace291c27c4aff81ee10ba026c36100991d263a484050ea1246e2b7856d01f2246a35ac4570d692bf62ba832095ef22243ab845511012946259836e949b031c1fb496d8aea212a3bac4010ee900de2ba80368a9b15d42a64969883e112a4b2c96906ff0dfc1cb837d12c90dfe4b6837f14a125a64b48a4d070a295257ac89b0ea927c62598366939f27c44e7476d8e82072c3b644d5909621142008842888313541e04083810602040e441a98a520d5c0d4844089af135c1104ad7811a0722563c005001a02ca562c9e908652ad626b821e955300441b54a9d892e126c2814a83856a206a311c56f0ada159c278862303e207cc5414a8b852e0a5409e8a969507297c14d4a79883a112a534c1b708d1297e0db82f2949f00ac0934a4b83de07cc14a4a49899e1392523c35d12d513e627e84f8948b27c42504a278896111c09f836a93e30ce419a844693d307cc19c851f0941196632b86590941278e12c8296916b0aac45a49cb84de272a3f7c7f308a21fba4e7ca6f089926a620e8aa692d7107422349678112))) (q (q (ReplayFast.packedGroup 6 0x19cc5b084e7064a2d725b0c4830ca2120c173869d08121b025aec1f306062d744e4c9c9140209b44ec4b5d89061a8259fc9c913b209ac4d244e785d2093222cc4eb0b3d0ba622c8ae305ce0314174823f0152139c18482e7018a0ba42b6869d0636004424c800b0156075c0bd80eb14e201c4334836f073d139e22c82e7018a0ba40548ae3047e0f74542830888b30b9c06282e9047e139c05581d701d6005434e856d0ace0c6c008800b0bce11640db8345034e01c408e849f002e1134362c42b08611166008800b14e21162339c4830d89139e2418b570ce61b140e782e7018a0ba4273856709062cfc260854f0d8d19ce241867296af120c358493596d224d259dc493093a139234ec0d10a020ba2173c4830d390a061738280966f07cc58ec12104f52b8e0c28ae289f713ec11e41198666076c08c8adb02ee028c0754b138a9e155c29a82d6888314042204afb84660922540ca81067d2b8e0f98adf83e20bca56bc3e913f123ce0e88b608bd30b0c479432d894617a41964ac585720b1440d4ab5836e059219cc1bd0ae10a5629a829486670ce4199842e955326e41068a0494170a2410249cd9416273413689dc952b04dc2244a9389ea0fd2545c2cf0a6a0c6414b8295038604f443f857088af203422b872c94f30b3433f4a7194f6067a3cdc2b505461e6a267c4cf0ae129be15e879094c714d42a94547940a151c50342dd8a6614fc16e4a5b87ae008419f4a59833a293a1f0c3e115292116201884494a7100c3e04a2b818e03041e04a2792ee0f5c4ec4a2393be15144f0450788aa04b428383348aab14cc2aa4821818e208250ec2af1005286e09a88ec92bf14fc4af458f86ba1a9a26cc09109b20882000c58f000101f603e8a7c8b070874065858293c70c5c18a8b3a937711fc57149af95c2099a233c17f0846119a4d4c239152d2636222836e8c87009c32149898eae1d34200875092db06cc0e0816284b314e414c829b04b20b822b0c5af0b6d0b9e2b082e692c3087410f801312c122c610081ff092a22c24b5c21d01122b5a4b0c49509360994545479592c2206c162879492c30ae415e87be925f159c5b28298879328744c4898d0792262a2f3c5e707c91d0e1608742909f1d6c15f884e85d307c41744901913615bc40e48fb83a2074c364448b891610ba42bc3e906f610ec42b41df83be059247ac56f01a2149a0c1c18311e923e636b840f0f8d23d60bf8018877b106c4708b1d089214ec0db8a6f09420ef423348a189a20f0a410c4f50bd91cc6563830a8d4f031c1fd469b8a2615c22fbc27100b917be2fb85ee8d1301041ce8070822300a41ce81108c4b00ac312464381ee0062312c19d16ed182e02f8aac8bb313d43218b0e8b6310244094595925e21422c1cab516ae17b22bbc3190a6a15c2087c091021d149e02585268abb296c103452789760daa28dc53b0899143628d857089ff12a41a944b1822e048c064446f91f623e40e4445b8a6214bc25043fd89a6160a1f3c4eb081214321ddc5d90a9e14bc5614335825a11542ca42db8aba0c82141c3bb07f905ae1ae8b148237138406382db048a18fc0b5804105060cd427a85ed0902136c531845b004e0f9c038856b0632057408d855511fe15dc40d445b83ae067a1f3c02700e229ec0ba849d14c50b6e072816b8506031c27a85ed0c7e12040eb80eb02d60b6c24084f50ae200c434442db8ad612dc2688a63152607243128892850718fc1af835d15d20cd427a80c70bda12040f181d709c2136c26f824505060f9c072839d00d20b6c250846f0ae20c642a782df0c262d1447b88a107ae23d220ac319166d0b6e1f380690506138427a80c70bda136c531863f06be0d74574848103c6075c00a801707860b6c0e484b10ae10f9e27a81d7048618fc2b784e1018e17b426d8a6306be0dc424083e703c6062428280d301d6028c053803508b6224c16d84ff082a1a12141c4f503ae137c26d84e10c7e0d7c1ae8ae9066a031c2f684810506128429380eb0146029c01a80190852224a293c1d700d211bc46e857088df298c2b5851b0a720724449814300260f0a141c4f503ae090c31f856f09c2031c2f684db14c60d7c1ae8ae90902078c00a80170786224c16d81c90ae21a1414180690d86050c14589da8507090c07580950a4e04a420b893f053a0a2c14185b104561a52141c6010b8610fc353869b03ee0a0a20ac663129a11bc20a85f70c1512c60a184b10a6a1b1a16dc63f11260ce40f181c112020b6c07284210c6e2b0c5a6893f0d090b6e18c856b062a2084183854f05b61cc44624799833e1a2604a80028c4b110c024836c8c3f14cc22645f5896e15c22bbca65118906a622881a88a1f12fc3cc42e983de08f2118cadf053506a62758573097e143c30f86250c0206a20b0c13502c106a62fa81a8834f126455441a589d62db20d0c06f007601041fd4111808201ba085c2130aee13b40858231034a069c589410b8b6e16d42e385cd05d206843444001822200040854739857e0a9c39c437392c2286c51283731455246e29b8a78922715cc4b649038a72278a44bc2b1112d238629b896a911714dc4d4481d8a7e244a2b7c4bb11c113fe19a8a70851b0c6c14644b58a0213d4124439b96e6246c15782c110390dde25a89028153078c1cd856f01520c0c07080e90a26) (ReplayFast.packedGroup 6 0xccc5234323866613e2189c3330a450bd6199858882eb0ccc0ba4177866605da12bc33304ad0b9e1998ada85030ccc585427386662bc20e9c3331585061e19984f082530ccc5364127866629aa00cc3330031043619984a081df05bc12882730b7616fc2e2828080eb17042de827280b7016c40d405388fa0e0446f88d311ae236c1f48630806f11542cc4011806e0044028c49f01b500de00f81d28023007c06d822d05ea004400f868b054200dc0f981ef064a284c12882f90d1d004601b801f03e600440f7800b0d1a014434583930cb619fc14a8657057201d4093864b00d6014a028c01f03de07cc346895f0d2600dc06d822d0022002c24c80ef09ce1a64162807500a2091c325806b064a014e029895080a3007c16282fd0d1e1154294812d04d200dc06d81f303de0c8c122866d0d22072c0b7810d0aea15342f4831f00a217442ea89b3137e18041898519065a0cd203ac01f0d3200dc06d822d03de1a5c12484c1064a285a01bc07507c6061c06d81f7003e07cc0f784990ab6091434680370d22139c17382930d3204a40d7804f0bd1156e06d83e3093f08b418182468933127c249849d09321a34077865880eb0f8c06d81f7003e08b40f981ef0d1a00dc34b824912be03bc27383010d26195c34c866d03960b142b984c116ce01d2273c1f303de0b2c14a43e381b607dc00f81f3002207bc005868d12be1a4c1c9867f052a196c32b8699158a11541f1812700d62d3a093c323024d0f8e06d81f70d1a07bc0f982950d321a5c1d9c4c113bd049e00f8657158a1a6434580170016049c184866d048a041c34b84c113590e4e00f80db045a0c9417ac24703a7078c34a418781b608b400a800b030e0c94124832309c202ca0c3c0db045a0054005818704960c8c056418783de039449f4037803e07bc0f980db03ee1a344af869301de195c096822d053a0c9416582470d221a6417381d10bd214a4106803681df07cc0f782c90cfd007e06d822d030e0c941248323002a002c00f80b3072609e41f18436803f036c0c381d307260b2417a801f03ee078c354401f830e0e4c13c81d3028a036c0f981ef03e226c44d9899d12e226fc109801f01dd061e0c382f58726074c06d822d002a07c4005824705ea0c0433980ad076607dc32686a30cde084c04b897287670054005839301b608b41238301015a0bd40f781f1136225c4109864e8727074c06d822d03e6124c0f88393064a0924123832306120bcc27089f1061601a40ae8b41086d0e4e0e981ef03e619fc2ab83930d3e1aac15d8a2313b50e4e06d81ef03ee26f44da89b90a960a8440d418783a6197403480e103b6036c116849f002e124c24e84990aae0e4c12484e505f2139c352855b060a15c4281818702ca06dc09b8a610d89061e00b80150932054c53d818716120ecc5a383f689cf127c0f981ef0cfe005c00a84990ad6150409b887102ca064c0c3841b08ca0f74217439383a601a427381f303de19fc12283928cbb07bc49f42e783c60b9a32dc1f303de07c445a462395c610aa0e9c0db045a1abc10981d30c460c9412381e305fa1ab2311c1d301b61abc1098303001600440f7893f00d6078c311865f0d620a9c354462381b607bc4ed89411369074e31180db0d5e084c0e9865f0cb6197415c869e8cb70ab4150865a83a7002c00881ef127e01ac06d822d13b6239412481e50aae074c33348e581b607bc4da81f713b6005c005832303c6049c0e989a30cba1a7c083866e8d5f07c4357862311ca2702311c0db045a0c94311832304911abe00580110d5e01ac35780e914ea036c0f781f11362270c4a0c1f705ce1aa2357c1ef03e229744a046238666036c11683250492127c0f9849303de263417083090a6a188c14d81c308f116660e885988cbf07cc0f781f1052a0a4c0db82f30d5e0b1432f48e583de07c4472498d864a0b5a333c0db03de1aa40fb89b5158a0abc33348e59362082c4e248b594be0a4a457c069168121f64af82de8d4b006c472820b1189156e0f788c71176082c47343938d4a07bc43e86c306f60e1c1c98493093227cc4f688b30ab62d0243ec9df0726276a352c0db03de0e6c35281f713690ce60dd833890d306bc31b459590fa1652419c4b71319182e099860a8d8314bc2a740c9866608b406d80c887ff0ffc419454d85861532350c8af10d10136067804c8baf0aa42eb45c78aea22d22adc3dd10410c8e06d83230ab6078c2e382130d29171e2ad81e305fe1ab22adc3050cf50c8e18280db045a091c17f8307060a078c08d86a101b61ab435886c1056613bc2db85b50b8e1734191831d0ab62a8a063c0c70bd91db60f981ef025604b433c895f0d0519ee06d822d048d19460bd855e864707cc0f78323063e074414e86850ca21992339c1f303de29e2338c2130cf5193e33880970c9d1946153867f0d51161e36189da85d3194c33f867885cf07cc0f7895f03a60b24165857883a707cc0f7895f0cfe0a542bc40db81b6120c34240db89060b9c34e81f303de07c417484f7047a09040df86730ca21b0435881d301b6161c2e9831d053a0a9c14986a881b707bc3b680da96bb026c4be465185ce0ba412184830ca119ce17382e90486120c33986508d770bcc184467385ce1a7424186c108061aec27082e889cf27fc0f789d9041626da174cb3b05d2)) (q (ReplayFast.packedGroup 6 0x7444e805302e30d0446f405380a2231c2ef860511ce11fc23e848111d602e402e80ef11860f842638052821301440e340ef84da23aa05fc0bf05720acc39f40bf8e0a0ad43d4407b91562182028c07b119601440fa838100660d141ee80bf11ad01ee01983c700a207d419d81ed0702237c1ba88eb094e0cf42ef86050a2a01ec473409f923e0e5c1be809f113102fe23d848111a6237c1f4837b10b102ee27084068173145c28c80bf11b5014645d80ef11ce041405d88ad033a239c45d80ef020a02ec45688cb11d6166401983c70212057446f80b900a1042619282790056070c2b4862f05360b5a05dc8cb11d6166401983c7020610d405d858d0bbe230c24386050a4904160198345006103be4738033036a06f406c8345113a00740c68103033e03bc05c85e511ce11ec46b837d0edd03be01983450eba03bc448839711ad03be23f84810bca1d841ab876281b323ac465889d003a040c3078435017f163446140bb894a008c1a1409f813e244205cc20d112100ce01981c308f606d42b4847d01de1f9c43380b9102202ec20b858d05fa0c1c18180bf106e1dcc42180d9053a042414b886d10562cb4154874c81b3073c23d847d10ce1564187856901b221b42a8847b08fa219c240886308fe219423982d30e9a04b41308105063903660e7847b08fa219c2ac830f0902218c23f886508e614a42ba8afd0baa17342f585c50b52118456783eb07de1fec06c832e8213070c23d8569053a0aac14b882a820b17442ea86010bd606ac21e83ed08c102ee23d80330172204423e886708fe21940e18569017e0c1c1818773108610c4081812104f209dc00e874d052e04b413083f1055220aa05cc47b006611f405c874d0902113c05d8105003a11ec23e803310ce1f9c07781bd115a234c44e811f08ba02c405988db010a163412188bf05e62c8a082c47b006602ec05c874d023a22b205fc17102e61dcc17f8836817711ec019847d0902113c433847f0876234c263845d11b502e623d847d0066219c35e86b90902218c3f3847f10ca03bc239812d04c20c443b9830505fe210c41b830d03a20ad42ac8173017e1fec05c8109020a10ec1278471151a18242e480bb035502e623d847d10ce05cc0e8830d08fe2194096848110c611cc2c080b9065f090c374431188fe00cc23d8865025a11f4433810702e2007422f892684c305141df40bf861e02fc2d38ad8838f15a42a9418b81ca0094130806e8217003403740ef8066042c0e380ef020611ec2b4886b0622062c43683ab11cd0c4623d847d10ce05c443588430d66073c18840ef838e042c081803308f611f4433886b0e9a05c40e580ef10861acc188c5d50b4600740c740ef88fe00cc23d88650e9a04b40e3832f10d613ac0858103060611dc22f83110ae621b417c8837118e0b3c077882a862311ec3a6845f08fa219c23f88650ad2122c5a28553059e0be441588370a5a0c42245c47f08f62194096847d10ce05c400e83f088bf11ec15c87ba838f071c085811d11be00cc1dfc47b08fe15a42a78b44838f00cc23d877283170b542a9410b837a06d41df819f115a0cbc019856d038e11ec23f847d09021f9c433886b0ee613ac0c5818d089e0ea445188a908ba117c453858d0856227c009826f10220c0c17e8843099620dc0858b6d0ff60fa411e81f5070111de0198476877f11f4019847f077e0c1c23b8487098e10c2243c43b115911de23d8810887711dc47543bf875211fc23e82250d890eae26087ba8753126c24884e4865f00cc23d848110c507b624584368067121c21d83cb079e241c243843b07a60f2c1df856d038e070c23d847f0ad211f424084a900660e040fa88a5121a167448f81e911de08f4272854f092a126c1b7800f158e10ac17f8637123a233c22e81ed042620e20f6c47f08fa1ffc38e84550ff900ce243843b07960cbc47383370ad211f4240891f124a153c251854500662474216858d115a23c40f68519126618a424683a9075621da019c47f08fa1174019443b887624141ea8914887710ec48a803107b2228a21dc4ab093624541ec88a30afe0e7448580e5087515fe1df8895122a239c23d8481074a0d541c0820d127512ae1df84a909c90efe2bf84ab090211f41df88d28aff0f2c46b44ab892a126c24e81d2887711fc23e857f095610ac48b843b123116f600282608b33128c47542f789ba138c22d42e9848a184a067c56f113502b606580cf050101462a2838d067a177c2ee86050afa17ea005c0110016014433b400b80160a7400881f303de02b415e82a30d0e0a5433c40ad8016004414e82e9054a155c343400b8016004406d867b064a0bdc33a86710b31002e00a800b015a004406d822d0c9219d43358247012e0c944bb45bb80220ba60f981ef05d116660f889c08b131154474455b83aa157c08e8ab48a9b0044340452b802219d2291c1bb03661e6227cc12702c50116024804481b3025c06c44f183ae02ac273c499033d12ce06780188963028c053812687bf106c5348b08834715bc1fc8526810f021c01683df015e189c25484d10236139208cc5750b8e0aac29581a28227044c08c44a1896617d2199c3330c850ef619983bc83070ccc0c1449f866612c224cc33315c9116e199845a87c70ccc56a43bb86660eea1c9c333129d0cd61998b00865b) (ReplayFast.packedGroup 6 0xebc4c7436f91c20434059c53b0ab900de122804f01660dcc0f98b57003e0dbc4af86530eda1a1c01b868286df2d5c00f865305861a1a1b1c2c505821c92059c2e9048a0b7c12c806500c2038407280e90a26136c0f180b313a60d8c2c788210c7e0d7c1b783c30722104c2bc877714790e460e98019030610a4234436f802611cc0478391072e16aa1b1c2df13a60e7c1b78191089e023c009801515820d8c0a1839101720e5e47e83d511ed0d8e1b1842703a50e460a18b4508dd0dbe1e484130672024c00c8391086d0ce628981bb06720c740e9853706dd0e4646280f08167144c12185d9167a17a405980d884b30964199c4a91681096620c8259000a0ccc1b9c3190a26169a199c2e9048a0b7c468841901ca144c26d81e306e621441e48191078618fc08d85dd03760c5c234833306110dce1b988c50bb909664688419048a01c4020803d0c7e06441c884cd04b214f40e9439181ca091412182df05d20f241b987f5104621543a387b10c6220f2022ca6500890e2e1c8862f072e0e2c512463183ee175a317c9550712256a2f7c0f101f610ca2c8c49506dd0ebe1e683ae899b12242c84383873601a4309437b86f627bc4fd838312910fa650783e91421104e00f8680875f0fa420985ef16a5039e0738477000220ca1acc2c5057e210203fc4cd00fe0fa41d783588b23234409485908c5b07dc411437f855219e21bdc37f072a0dec4a3462995721d0215bc6fd0e060adc3874619940a083c4a54617840207fc2478b54808b011440d82c11439183e49f86a5020a0802304c1fb0031081e0fa801b040e22e40e445fd8e822d2442645fb8a520a5a2fcc52915a517de0df81b102c917d62708a888a47023446640558db201543dc4393883e112206ec0a3033a029c2918393024e03722f5c007061d1096212842e8bd32c3c2678b3d018202e22f2c45b0a9d177602085c98b9203622e5c6a10b9624b44f940b390660e7a041c0830165173627184dd0a5111ce00684728b930c741b6853703a5171e1db85ec8b8b0c1c57345c18612117426d852902f116fe000836c839304140e445b981ee16a627b822d01b60c6c2d3c4db09be167629480d88b3302a4184426f93c2271c13789a28aa30c6c06c853f0aa1164614c829b04ea0b82255c22d01b6065405384aa859714d416585528b1b0894527458189ee08b406d831b08f915fe08282048afb03640828529040915de14480d88ae327644ea83e913ad15b64dd853b021915a64d389cb140d15761b184bc8947207c251884c8ab313dc11680db0636137c23e455186360c7454d450d84461254286452d931e15144c9436b863a0daa22ec30908ba0bca294c53d0a720432292c22d01b60c6c10b82ef024e02e2172c2e50d91145e0c1846a8a1b126c2a044f189a60432239c01302850cce1998472899f0bbc04684ca89570c6c093838c89470ac43a044a188b61542246c08f0321122e2a0828c890f12e4505448183ea006c0b9828f051a043212bc53f0282020c12b4087810e0f82238c471134911fe0a180b888fb116c06c447b82be055c041447995020d62057c083015d081e082820688ef039c06f80b8807700ec4a242ab8fa61f3c3e882ab1035115e22b881a88eb03e40a14473820209ea238c27114011186269847487e30fc440d445f811e022c0de445d82e6098a21ec80d1026101440c443b837a10c21f8c80d08a220521dcc177003210ac05281830772024a1f7c313013d0fb608e84f087d71fbc3ef43bf830205f400c42e7811e0f0a06ec1d500be05d405c80c101ba0b9c0cf43ab863204d405c422f89da08ba1c6c1db018a02e21c0c7c70f6a101436b86a70f810df6175862a86eb04dc0b24357819208f2023c047008602e21a1c2f101710d0620087ec867b009c1874337811a02e2198c0b909320c3a197c567096e031c1b54147828e052e0a5814d0292268a0a5c943029624f20a3c14712950116532878f10360aac3c840018002011218ec00109410c46000869a861f000445e430d800229c2146c001099d09ce000896a84c300044d7424f800217e2041c001010507b6000850c839300042ae41c7800219120e1c0010aed06f60008a7a836b000432341ab80021bba0bcc00108f105ce0008ae082e300040bc40fb800203ea0adc00104e50516000828c82130004320410580022ac207bc0010b7103ce000815a81e3000407840ef800203ca06cc0010ae102e600081c8813f000428688b680bb009c2c840018002238a029cb1910d90146440840510e500ce19282de8047294c3dd401d800a2be2000c10900020514019847b08fe0074217834500a5007605c8051004603bc1348103003a00040a2858d01ee296444f405180a2231c084805111ce17f440d85990002051419b81c308f611fc04f81ed11be125c28a89030eaa0dc402e833111762afc102405d91ce166401983c70c32185c2f08605067a0174484409f821200040a288e7006611ec23f83450eaa027c43040b9804622b4000814b11bd008e02888c68003008c4738051118e232c47581050172227400e818d0bee09c4000862c80a71d5446f402380a6008c47384a500660f1c46f838d02e60cf2029c8e7094a00cc1e38343067605c402980d882e3014446388e7094a00cc1e383430bba15f40b8417380a2231c2ee857d11ce)))) (q (q (q (ReplayFast.packedGroup 6 0xf4c4bc43cf879e0f444bf43db92f627941ed89f6834b10040d243e989b615621f1c0a3095506a620281a8871b0c6c1c64049809220ca1ebc4df09b60004005810c818307d4060426384c6273a1d7c40316321d441cdc45510e50e4653e81fd13d10e2e003863c81cf039c3bf438788e22762085c00702150da615f872686930da41a443838bf607bc14943698c520afc162884c86931eac3e482c30e150c364368865108616243a642e9944e274a160c0bf0f250aae52583e284c71b1c35a8664848b132425140fd81fa02e2121c991079a28ba110c45310c9074e0f68464838b26ec0e941ad8ada03620d5c17710e105e650d81db008e0e3454b417584f60bf4133416183de14a407b4119808e2a5a082c0a3014e0062061caa9129502d62ba831e800705f417a40018002000c0f18784806f0eac46c867e800300dc00081050186138449f86a503b6000c2958243016a0e4409a8161091e125424b84f30a7a17ec0bc8606818705d4270810500d200dc07281c5000209141218003055625dc4ec80c30666274a061c3d7070e1f743e687d90fd61f541c480c2820b13840828003048a00dc000852b04860dcc49f81ff040202d4006800f092a125c0d681d70442098c35d410589c203940018245038a0004295824306e6039c082897713b20f644ee411380362314104888e806f05d401b40e781ce1f6c15f871881cf0b041628712816b24fc35281ff03920014186403789c202d40f181c50002090c00180370226185c0734113874a15bc073c93f0f0900de0f18243000603a45938029006e0d4c24780e70242059409b83eb168e276c31f86c312c628d43c340e783c6000c1748b1f13b500de1218b2703c6000c295824506e201a41ce838313b6233c01b88e10692061a01bc1e3000614ac46788e1006e074a05ac4e103c6071400080a901ce0e9c08c81db155a2a9405a81c107c2044a08cc00305d20e2c3ef40e789be136c001852b01ce0c442b681190bba044a08cc0e5009e09140018371073e01a41c18355075e0e6c5138a208227078c00185cb0fbd04163e687d90fd61f54318871481cf1a9447f8786818707dc08c40c180360412000c0030a5609141dd8001035501e606080c3050100061f482c904f202a4001852b02260eec0ed81e30486138426d84df01ce01e406c80010ada0fac3ef8965115e172a03cc96d11ba22bc1b4807911910006001852b0bba00042e440e780d203741d383a512da1834313882101cd0fa612280030a5607141b982de838b000c29583ba8227000c2958245060e044c0d5c37305b105d6001852b06e5044e1838415131a075c001852b022603940ba815d033d044e1f4819d0326044c0aa81c50355105629a854e8827065423b43e983b6058c258841087c30c742df438787ae0e1c3ee40cf819e257a1d7c00303c6233a1cdc7150fb21f943f581d10a0d0d661ac873f05821d2a1cbc1bb08d50dae0db80930251081e26f84db0941069e0c182e68237136c2f240e781ce0c42076c70b0f560aa43cf401f821211fa001c1e309be000c26d83970bc9000e2708002802b12a41d34003848a03b400f81db002a000c08d81a705b20c1c13c80a901ba00b406f8627061a11ac218896d1642027a06ec1db01b9069e55681b7038206bc18883a502ce039c31288208237000c26f801f03b600542fa803101bb06bc0b14003802a0e9c0014001800a0c34000400384860e6c588801f03b6081c04a81e3002a037416c82fd060e02a456389f10006172431f837907c2104c331882510b220d43fb81f704260fa206ec39b012a090c0f180150c1e104c06e84f502362b1c4f880030b91037600a81e30486183c00f81db075e104c1cd81a701ba2b1c46e836a88270de43da439b8486078c26d801f03b6005428981c5061603ac06c81b5018628ac23583a7065e0de41cd82d9060e1ed44a6885d0ede0fbe23688508737183c197837907360f243d843d58f8a11b43b243af816a150a1c9c3a515e9007e0f1801e87232a5c002830d008d007e1c88373003e1a141b94391848a078c00a82df0486183c34282df05d2231400a81e305be090c289860f09be136c17483110ada0ce65a589da861b18cc1854015802a03b60768372802b138400a80ed803e078c34240158486005403483330672136402f80e101ca03a4289824509be03b42e4863f0322004c047830d0c2a1702076c333119203b41b4c8c900360da400183db07ae24821b4c7b10c5a1fd219cc4df09b6005407280630486144c07480e110420e4419a805f03fe01a419c8369085e0fbc2b581bb097a024c086842500310ce619a833910e2024c2b5896900310ce626f84db0a2606ec19c89bb0a3604321c8cb3d09a6148c1b7c1bd086d0056121801503de00fc1b981fe86c72b141b182b305761d121b1c36310350056270801484b300a434440378a7612f200ac0e90a26096401b84a9073a29d431f8397002a13440c8844f06de023c548837308e6043430d856b097904ee09d8392802b091412c80e9006e12a40328a75073a0e5c03080e10a26136c00a8390872f007c342439186de00642338415013e03c4218401589b6096401b839d01d212a453a837101ca144c12282430a0a034c00a837305be0ba41b784730bd20e444ec89dd07960f644c54391968a27ec5168a291432) (ReplayFast.packedGroup 6 0x177c3028b33138d015e2ab805500ae0c0c1a4405780b6015c3ab855707661d6202bc14700aa016c2ab893f027607d409283a70eaa015c43089290ede092420d84c110ba29041f7830309ba138c2fe82470722175c412413b89520044092842d04921d5457b834509ca0ea42688303108e093437b88f308ae174c0cd86110b3e142c275847e82270404218407593a62dec4f0405b8aae1f24385805b0a92152c0a6896e80b71f1c38585570f922d2c49180550caa1eec02d830301521eac2c781d10f820f1422c405b8dae093404d83050162052a02ac55700b60eec4ed855700b6233c1dd8075000201541d3813b068a276406ac7e70db6100c3f6405b80ea155c02a805b01aa276c15b83a505ca030a06ac1130e15016e03a855701aa0adc0a4824106ba0aec250890100b50d765a58797120212f2172c2410add052e296899481ab044c03a800100aa05241d2870b127e15bc12086c90e8215d447d894313b2035433041498296044e2ab8113158a05240b5c2bd0f2d05262ab8113158a1f22089c9db00ea155c0a4811302d601d42ab805500021b5c5a583a702760d143e087bb080628ea0b5c16b022701d4000855700aa044c49f814715d609220b5c5570f91052615b8ac516961e5c25e8241120104ee000800b15d213d41ae83fb02760e84065834b0031044e5a58ac905c901d603a871700ea1fc42ab80750776276c2ab8075077601544678785127e09243f984c10292256a03ac1130e5a044c40c85570226206c03a84c1158a015451f893f12b6016c124814982922bac4d6411380ea155c089816b158a0aec3ad437d833a16320b5c9db1446044c2ab88888227155c03a811305762b143ac411380ea0ecc4ed81130297155c3ac411382260ecc03a40ef81be03ba089c14b00ea05ac182824d048e03140eb8113127e08ec0c980d90172011c148857e84e7069443d416b80ea044c2ab805502d6093412380c501de25dc3bd809d0caa21b20b5c0751286044c2ab8abb03c208fc40082f91076084c4e08273043a06fc2f540758f2e155c1be89db0aae1e5c1be85571696015403a86b71202226c1aa816b0e161f1c3d587c103a2069432a87ba82d708fc0b54251860a1d9a0b5c7c90f8e1f042b986d70b1617cc30e83e680eb01d42ab8b4b00aa1c2c3e387ab03a2091c32a87bb034a05ac3e040758aae1e5c3e4870b0f3e0c143b2810705f21e941288075112d12f625e870f054a1bfa25ec2bd09910a7e279829e857f08dc26b42b389a2115a153c2b3057e1c941538720857f0afc156880288af0c8c063444994ce23b430f444795da24fa1cac4cd0b3a0a8415c873486fb115c385437786ee2b143a582bb0e4d092653b8a67088e112425c88ec828b0c541244059920207fc2b78201027e146a02ac05513b6155c02a80591446218202cc3951285015e49480590986256a02ac557028a0154562872d06fa015a02ac797097a002c1bb81451296015438782a50dfe0dcc387870d097e281225ec377028a1e5c502800108ae1c3c25f870c88af0af43e44057958a0aec4a5874b00ae1b2a02ac2bd00a90eee25e8ac50e320aec388437d958a000415d874b0eb6130c50243778a0e1ee20a2c2b70eaa248c22b83bb158a0a8415d873b15ea29f40a08a77103a23d448d837d06ee23641938144872b0e544ec459d8e0a0a8c3ce4559818a259a266c8050e4e0ab43c9441581fa0992110c22110a10eee3aa892308ae240418dcac50576133202ec05d04930c6c123c3bb048d017620a82e105be01740398001049203a407085588adb2aac1fc4415882a15b22c4c027086d15b602e80730002092407088d105ae02a417e84cb01ee08f202ec05d0abb2c4c170447d881e295a219c8450dc50ebe1d782e480bb017423e82470a2617c41c58433005201ac064803f047a088e26982fd044511f602e824c851714cc1e8405d81d20384000805d049208b406d855d09a608dc23e828b05bd1576000824901d203842ae806101c215942b6447d873e12a423e457989520e7a2b6c23d090e153a219c05d073d0eee000824880bb017412c83bb000203840748249082a263453382790aca08f426780b90bde10cc221801e8777093402e800b077512d625a8a5080bb0174124824d01d203842aec2e105be1566054828b81b20a2c14480b9099e08f21cdc09d04510176000804100ba096421b419b87362d120cac19b032a02e21cdcaf7131210041cd887a8a7b0c6407e8b048a6f206c250881b0f1e0ac437e424f84ca2a74127452b803203f607c80fc8887110c1cf450f8f2a1c1a14fc6ff053e1c0a250c2c50941141e3c982bd0e0913ce15c879a898b206c26287930982203a262c4c50a1d10a6214886f0f7a12fc3df44cd85421cea264cac505461e82159c2b905660a8439944bd8f0e1df437c44b18e921d5a1b4cb650d4d0b0640c85b10dc102fe16080bf06d220221b1c3b1168e13f406342b786c60adc25882c3150512c653787ae8957070c16b44a3838615fa250c2af0e41119e23384d888ff130443d447186321672237c53d156d109e237870d084e1eb2237c743109d0886110874c88cf2c5453944098dd2218c204886a88cb1084232445586460fea214c7b110aa1304429442785861f2a1acc35916b5109629482aa87b717341e8c0a901b10f3e1ed83cf13d6)) (q (ReplayFast.packedGroup 6 0x76c0f9826505da06aa223c1db14ea10c40348001088e13141f88a04888f111c0348001089315a41da8930888f07cc19784c685ab02340a5401785aa005a197c1db0846186c17a4017895210c4457854f0d821374299845b0612005c31140038302000a13bcaa7152a0cbc13b43b58a86111c26083b4888f217c440845111110ed62618860865f14ec4598041076a0cba219c46d1109103e3b5846d102d1036236884910ea073e0e781a48813025c36f440387f2091a0cbc3e5075100ae058802b032d05a6360854f0a6205a2200c3a707ee057421b43f7864a01721f7c145035905360f6814c86c30014007836087cf082c4ff43e18e722dd2107c9d91292083c4ff435f86be115218cc3190b4d0f1612e8a44875f000427243a383e213c21cbc00b00021afa1c9c0010b890e4628082e706c30d841524385857e0362091c123022e0062087c4d30469034608780d086f702643c1408b84ae022c45040d1889e228428080d1001a08121bcc38706ce206a1b5c77b08da221a1b3ca35132e28ea1a1c2ad070d015602a8a2c866f290c51e854514810c6e07e825e819b2a6c066823c83a70e5c0e943018bda0fdc27e836c85471bcc15142fb815a17b20ccc319166904260cc819302110a9615283fa85cf006415285c6858f10bc2158aff086d0a8e151885f081e1b92156c2ad08110abe0db82ed05350ab623e86ed08021bc2153c8f90f7509a613480d8854b032c25942a38de62142150c3fb0196228203cc1af03b603ac03c816281871d54061429f96de113a13bc25d089509a606085028407299c101847081ff03fc231425d8ace15ac0d6425789a20b9a124cb1514ce0492121c2c9058e01720c8c191079d065e0cb80ae8467030410041fd83fa1eea10bc6e9012e1dca104c86d08a22192044c089066d081e3cf879705461c2a0cdc19b0ebe025c36a41fd881a1b5a0f3c1bf06d507060d8849f033d022e04580b8836b1e54287872905761d3a0d9c4750685061e21188928233046418d853680b301643dd417993aa27044ec89b500fe275a08cc4bd0a6d039e219884280eb0a9c14f8b3080b3294c36b405594621514519404d855e1cda022c0c10231008e2418022806b149c0f340238aae015401a807500b2059c552812100462ab40ed8135026e0114073854307c2256451f8a29070a1ed2011c055006a059c08e81210612002c011824d09b6137c0bc825d0bf1008e02a824d006a002c03a84db09be13840c3803502ce048402a8045001604741848115023e01d402c8aa5048e144c22e820d042e276c14081270dae150c026802313b1061e4458187035905e626d818708e105a61eb824c81cf000432a83a9074e12a42728495091501562ab8035151e016402a80e713b61e7c3e482a50f2d039e3cb87c901ce288a089c4b50295039e152879e80eb06cc0e0816880b707ec123405980b2051401a805b168624fc03a824d0c16128a03ac011040d016e0a28035154a077454781b5127d016602c8247127e08ec0088145006a016c09a8aad0b4e093202dc059048e24fc11d8233028a00d40b38aa5023a048408a845c80b3016c0a28035154a07745478a9902d204cc02c893f14ce072411f816702262c54090840707e2276415d82a106f620a202dc93f028a00d4552805b02f212ec1d2405b80ea091c49f823b028a016c1264075806a2a3c2234059848207fc49f4055942a00d603a81130aae016402a8035163e233c3c287f1049a19543f38247006a039c49f823b0b1e0d044ec40598aae00d43c281fd006a233c3c2893f00b208fc36d80550fe22c7c1d383450fce103c4ec4075806a1e1202ac055006a044c3c240558aae051401a8b1f0f0a015412384f700b624fa02ac035163e19543f380010db61e14467805504820c0402c80b100ea02643b441fd8fe60b1438b41e7903a0d9c44684b70531068e0f48a490479066e04e809b0d99051e181824c824b140406840358aae00d205ec0bd0e09044e30c89da80b70004005805a81a3034411e40bd8f3a0ac43dc4035806a276c1a4830300a901d603a8937041e08244c34057855a20b201ac55700ae00040058145006a2d2c3aa893f0a26016e1d285a714cd00d602b80010016015401a805b0492144c254842d04f602f448081fd090102f601a805b0492015c289842d00aa107c0a281ed02e902ce1218a3680b724fc2ab8923028a015c000800b0a2602cc0e24035806a05142ab80570002002c1d780bd0226155c02a8a6707460de402d82e510c1016e13489df13c20ba413b854500b502f602b81450002002c05e8113920213dc2d340bd80aa015c2ab83af14ce0e8c4918379017a051c0cd40bd94ce00044ec8303048e2c541f3403580ae155c01a80bd005a0514000800b00aa044c48081fb04ae09040f34113828a015c000839109720c4205ec00100aa24fc40e8923068a02c4092827b05f6044a01ac55700ae000402a83c50492144c1d3841b006a068c1fa8393017a184c4ec83e789c2165205ec0010602090405e81fe878b155c1d7c93f074e248a1d0c3af16890e4610288ed040208e40ca80bc86bb1ed438584530f850b962a4854b1419083611988b083371cd4157874a829b036418e85408297091c12680c50479052658a824a8277226c2244075932624e4106898480b7278403a89d3094e) (ReplayFast.packedGroup 6 0x12940f584ad0072296c2ed85e30bc215ec2d6858506b6028421c801f04fa07e41168215048e169428a892a810b039400b8977002e27641ec83c7147a005c4ec81f3073e12a4001806301d200042ab8a75043224ec5a5832d0b1d020e000823f049d018e031806103fe0834124800116520214102406381e2019403080e101d207bc59482470106018c148887f01b1020e032806101e2078c2ab80e910fe2ca40f7801701c2013c18380d907b614fc14880b90306095c041886d00060004489830c8107091c1fc8557002e039400080b30262073c1b3840d010503c659481ef01c2000411f8ab7091e125c1af808480c702e424c8062810b12e424a808480f314d44b082eb1515005e14e855700060394078823f053a03a4070806100ca00040b58303060a0eec08c82f904fa16ec00b86fb0e1a1bd4380821300f216dc11784ef03ea1c2429e858303ce1c1c04e897280f316bc1134017847e000c000801705761c6c397872309da15cc260821300f208bc2da815480f30a740fa881d13fe271426c858300f205043954017862a000c000875b0e3e1cf4109818903ea082c4ff89c509b2160c3a98141002e01e20c4c213036505ae078830303c60624162816a8313000c078823f062a03a4070806504a2062413482e304ce0eec40d8ac5061e041c3c6821315ba267a134c0f104ce2b1417c87a684cf0c0c07841e78b06006417383b703ce24ba128c0f104a203c41818ac48367089c2b0822e81e3000c07881e30691055630e850881e30a7400180e901c201840008269028a298c2aa80750aa602a429784a301e2052c07e81b304cd03c6001814501d203840308065000202a4145814b02aa0064078827a84d30a740f781f30022194c33e829506fd05562398088805703040aa4025837e00ac05780251595096e150844e80db01041ce806c846312a40cec3dd09c903be0ce80ef0c7501be037800300e1071e23d838a81c70094403810b01c6071a0d6c1ad022901f640e856f00f9087e17e82e0843b00040be421993ba1f5c504420185ca288a0edc0030ab9073e1b5886c82e32a1c4418b06824f05c409341bb89061da20d4c443085d0606182824681bb00044258003000212c41548b5101ba20920bec0730045022e1fa83fb037e022a0bbc6e7012e1dc20b1c36507890556144820081df000c0774153856613920a0cad713e504de26e81ac802f257c0a08017017104c62198778824f105414d411f852611bc5694115863a0db2052c0a50f7504062b6824881ff1d743d987b70f52073c3d8408d83de012c00c401b83ea006c146808581b208ec134407b847615da00bc08d05e209fc20a4003802e0394001855b024e005e001811d00f606a40b340038006039400b40838eea1de200bc017026a020c24e849303e6036c10c83828107005c0ed8083022a047c0bb83ab151e021201bc2cd0cfe2af428e8036810b047c090813500c6091a041c01703b604d40b140178006039401183250006076c08081550242278c08f808309c6137416c8247045a036c2f2400380f6000c00b80e1028a0dba03dc085004501a603d87b4800712140428131000602141858069037606e40db801703b6000407f81370626127424983ae826f06ec0db808b079e155c21487bb141221b40d582bb13bd03fe17c83e501fe10ba001c085000604c60db81db1655000e1858309048e000c11680da810b0214093c15d0203005c21b4085864a021203cc21d043e00342c8406386120bbc0be818105da1824118405f824e0a040b2401780f201a4199807900d212141a6806302a610b400b82f504ed005e031848507ba01e402f806901c20c041b18017000210b42ab8101076a27cc4ff8a0310ae27e2080c55713f62c6c067c54713b5018e242800100f201a4031805f002e076c0b28431026204dc09a80cf166e09ec080825b121e0ee2067c135150e04dc2ab82d107e2033a168c557089101e6011801780f2039403c806303b6005c08e805f00d20b445a0849309cd0b560a280b885a30fb406d8219864a08b41234079802e01e40d4c3e3032b0c9412340f3828a065203cc869002f0c9400b81a9068a04840ae8115023e05540ed8309062e03cc04180788357103c40841a9864a005c0ae8115023e048418481a901e70c5c0f982ed02ee03ca0d4c03100f301e41858ade822720c406ec405105d029620587b4810b076c016c0eb018a091a00bc0010352044c16881db002e058c04280dd005a02a410c80a50356049a10cc0010c72123c50d814a81bb005c06e408583b607c406e802d010a13e2099c4a903d1044e0d482d1002e076c0b18133159618341d58b21043200041d28a67022508661a581db159607c410c84f885931f9c1a087f08433021407541a983b6005c0b18133159618341d5896d00020c9416c83090afe091c11680db0aca153c0a5852504320d4422d41998fca1fac3ee87e903521f8a00bc01705920b4421881db0332107c310848501520b5417ac0110d090b560a2806302ee0bd40ed800105aa21c20ccc01700020b24168843102ae02a40a2819903e206ae0f7814a83330cbc031805f03b6038412380fb01720bd4215808d092e08141ab4017864a005a067c569098a281200bc0170862018c0ab82d90332111c20e841f0356033c4af838d03de0bd40c083088357))) (q (q (ReplayFast.packedGroup 6 0x6041238195064e0c0c045805f053e10b404a805906f1025610c81ad028a0f6410b80a080bf00040058ae9012a017c035408b8116113a068c4df0002002c26880d908b60fbc18c8153029a0a7c1f981bd01a20f0c12b8195000e0034011816300d506f626f80010016134406c845b07de0c640a68469053e220c0808195004601040888589030506ee0a8852f0a620f5a02bc09b0375013602b82c50099015e02b874e8367075c01641a38a1a068a0aec28502b906b60d689d8828b05144bb41ad87ce26da0a2c981041625c2059c145016506ae0a2845e8213051408440ef828a03ba012c145004906a60a281ac824f051409341a3828a0e12045c145011504560a2811480f7051403d419d828a0c6a0a6c145029902be0a280ae808b0514022419b828a128a0cbc145038906260a283d082eb05142094173828a15fa0b5c1450391058e0a2843a808f0514023415d828a11da0adc145066105560a2833c813f051404f4153828a0c720a8c145062105060a28260827f05140de4137828a05ca098c14502b503660a280d8825708ec5b24113804e122400b8aa081ff05142be40fd87fe00042ca40e3828a038a05cc029017103ee0b183008197051406540f1873a1002067c201019d03ae2528af281d3057402e40dd8ade0da2069c407068a0ab2065ca7f01ca071a063c01700d502e6020839d00dd02ce14381c881430b2400080d4806f077401b406d805201b2021c043135102560658282802b000400a409383de080a048c19b03760dec369401f8026088a00ac1e3002a024404984d30a46005c2ac8b3d000607c4468800901d20afc09b8471003d024603b8247002a134c03b8091167a000c0f882370046024c06c83db08b60b7a049c4e30029024659e800300ee024411b802305ae0b8429a80d8812301dc123408980060b5a00ac4d30a46005459e80170666000c0f880e911a200240ad8436802b008c2698235012203ac0f081d703d212a41c78015048e2bec11b80891556031c1ff866301fd024601183fd162208fc044c2fd03b501c6254808f08ad014600183f700a21554028801700e200d444d4071802e000458d8071000612c40278089047e2c9c048811305620212048c7b5058a26d44ef84c1104e07dc3fc408980022c6c00184b11096184c48981d1064217442cb80890256054449483b312450226089882480e3005c0288029000601c4028808900060964226408980a2005c00083ff069a000c20c808880e304fc038408989ba0972028c051002e022406e8001000612c442582c316360ad4165843c8113014414e80170762000400184b101a60c0c21e82b9057a0e045a18b1a80a3013c0008017000612c40288089109602440e88453153e165c2e888f3009e000400b800309620144044884b012207442298a9f0b2e17442c985ff025a21e416d88c08123000c044805d002e000c00080891096013c25881d100a2024454f85970ba223cc42f405180a2216a044c017000602244ed80918aae1d52044c23f032902164e989df07122762041c24d048e13dc11e4077864a008a032c01700c20c2c031c063002e00540018b4d0002005c32a83a909ca29240f484d1051a11ac032830304f210c403b85330a7e00ca03bc42b001e121c0a54065864a076a030c00300020184254834b068a023c5248633075211ac032837d00c6076c2188315060a036411282dd0855019600b806504f2008a032c061068a0c1c18181e300061bdc00083a90952139424e8077010a2cbc04a800111aa1354041857500c902161e88061068a0c1c112834b0c660004047846b0752000c04285330a7e00cc0ba4085868a089400083a90d89020e164866109a901fe0a281ec80ef00040a9406589aa21b4139888880c7005c0114061874e005e00b803980060fda00cc00304b22934000808e802f005c0018019007209644ea4039802e277c00b80e512ee005c07282e90072005c1b889d30042129419f89db0bbe18144e984a5138e278410085190a41006600b8063136a039400b897706aa018c00b80e501d20384030806500020dc403f8145003201dc1aa83c913b2274c01080848033134c0f8809109b22aac00c8b1501f6094a03fc355002e00041b880830112276403f89d7073e023e26882308113005c00181450072018c07280e901c201840328001078e0ba453a84a909ca29240d1849d09a2052c0c080b30a2e0c0c18783d9167e06aa041c017138100e6041803900c60184032814503e6038407480fd0032023c044846107f208dc02480d8811f000c07080e503e603a407e8019011e09640008131032e24aa047c1f3077e0bac0494083800600e412c81f300c6005c07280e901c2018403280010142231407e8019011e02e4078851101060be40a581a90969020e07e8131164a020a098c0fd0002052c25a881d0152097a078c0e901c2005c078803900ca018446281f301fa006404780b900c6000c0008b5f0752078c495855713b62d14123881d088a0f7c06840f1800600e412c801701ca0ba2050c1f316b20244295408593be27544da89d7094a11e201cc03900020e7c03bc4a9068a07a201cc063002e01840328371010a00e4254800102f213440ce403993a6000c07080e901ca276406988c501fa07cc00c897700ee0cac010817913be27044ea89b5011e) (ReplayFast.packedGroup 6 0x18e123813d03f6052c41f8126808f01840ec8796804b01840128047048e093417f8075078e07642d4810100b22762023c061060e0584012c06100c6020c0ea811d048e093427b83c7008e009404f84308107018408e84110c6e091c11680db0382093404385b90105021e267855e80c7075408e8247049a08b406d83c716420dd4065855f038216e42678082808f2a1402380870ca1011e54282ff15560c1c123866902f6076403a809903ae011c220808700c62344016404783ae05ec12380c505aa000403a81870cd207640a6814b008e050c0e183388133091c12684f7029a276c1f48b4a80c302640bc848307aa01841e3824d0d0a137c26d81a708ca11ac1238513021a06e429180c1047902660bc848307aa02dc1e380610dae0264181879701620be431580d6816f0f1c03086d701320c0c3cb80b108d205fc441830301ae24ac0aa84ae80c3000c38580b706061e143cb809d020e03b4210842308361f0c096810305f224ac3d280d7151605bc030820706ba249a081c70b08361f0c09680d502fa2d2c301859b029d03b63c2809d00061c2c0e5888308d21e940b6818f0b4216cc1cd8213047e1e2a05bc0030e16072c00087c7078e1eac3c286b3013a06942e885d50b9e1f0430085c30b4616bc1cd8211031a05b40c2818f0f4a040c08382130f2e1e2c054812503ea02dc06a817d086102de05b81c30f8603b4097879e831b00043e386b30ba21804001870b08d2105c20d87c3025a018c1ae80a5087e158c568417d882e106c40587c282f3120c3b24169804e06aa0b0c16905c105161b380d4828309e421a40b3836e02ca012c003004901e61678078804b06c4012411f826a047a071c0e501c5048634e8390822309b413889a0821f26ac4e8826b04dd03a60fe87b481af0c944bb81e11305015e02b86dd013a1b4206ac4830f91033611b80d8816f14cc1ef404d80d606ba00fc01f0801012e00f839e808b044401140338ade01ec533401f82c2011402580010952069c24180b7004602e454981c9003e014c40882bb0ae2218a00fc0450a0a0e5c28983190952011400085130a0a0e5c0198161016e008c00f8093009a04842fb83030105013625480450002144c28283970066058405b80230172007c241804b034e07240498371009a05e200fc4d307de11c417e801f0282068c58e838a816f00cc2418161008a14141cb804b012600042548151034e144c14e8325032a0fe406a805301ce0334027805d019603a40ab815f016e043c26782d4816f15d404180b70372067c0c080d70dd103360d3819507f20c941d28153019a0b6429c85290aa20e8c27d40cd8906014c19280e70aea0a7418f85cf0b5e0354066821104520c1c10b40cd84f206541928083019a2b2c0a2416183760112049c1510952136c04981608097011428283970a2612a402584db064a065418c858105b209e4183839302fa06020b0c161074905f64d2897d031a27f2099c0930222198a038c5bd0196121c331404b890601142898505072e0c643dd820f035a16e45934033806612a45448b41008a00040be403389520d4c00380450a0a0e5c289832502a200cc26984cb08e2116c17e82d8806712a41a980450a0a0e5c5a08a89000a0c94289800109b60c642f280ff00662b2c041404583da15341d48071008a12a45248133029607ac025802283d7005c199404b800612a452483f701b2121c002804b03d507b612681ed03ca1eea0f6c24d011e092c1fc801b064a079415681ac83c309b44ba41db85ee03620d5c01700160d8403581ab05f506d6353805082370004254800b0235021e0438625086d069e268801309c9066629a82aa82ab144c1d440e185462a4c2ca40d180ee0cd42f6830112360c8a063c4f5068a2ba454982a509a2096c0d3842308d102b6090811280ef02b42fb406b818e01ba022c01b00060c940f081e506060c1403b80e100a205540d683870f2d006e0f7806b047e0784182801b0466030406880450b9a2adc398406b83de092c11d8077007e01ac26e84e301fd01ae03b803f049608e411d8b5f15660c941828a6301620c0c06c8327038a0a4429f82d5091a01ac199807300de0f3c2428027085206040cc82ad068610244cd406b816200fc0f78a75055a01ac033851706ce073c40d81db146d01ae156803f00d600a41e781b513b107ae1d2835283d3248c4fd41ab83560a0202bc09900ad079e2548b410045076e14e89cc839b257413d881a8253023c5b583f481e7028c09480f28393016454982a6838f144c005802306320fa416f417d82ce05f20e0c1b9038107160b980d1051e08ec06c41bf811e0f74009417583ca034a076c3e101d901d61838175053a0c14531807482eb0c140df413982ea04e408241bf860e0ada02dc005001a016c15541bd89ee0c620a7c1cb057a053a0c0c4830ee503be05480888103009c07780e5075a201c040813e82c7000c0a6c4ab05c1051e217807f058d0516192827510f903de104885081a3030454b40bb8296017c12340958006051a045c0bb0b29017e03d82de8027144c00080d100be004c58a83fb032a05f40df81b1001602b40b2401381a2119c000800b09a20c641e08007001a004c0b98357032a017c037802280bf034423384df0002002c26880d908b60c64241839f074a00a404380f7039a)) (q (ReplayFast.packedGroup 6 0x1a44ef40118006004404240038022005c00180130b960d2411f830305f2011c03e80588027000c019830306ed00460f180130676005c0018019007e0044013892314a9004e01080290676005c0278003003a00cc0038399017201ac01e81e500a206d42b3801304c6161c05e40218676013c0f18019007e28e4013801d802200744a48017007200a40018007073227640108199028900760328005003a00ac01089568057005c01c89d90043000c1ca8303155d007600e803b0086090c18183c7007e005c3d480030e0a07444f380e512fa00845b6802b09d203ac16189d88087005c072897d0f021ec404e83070eb900ee00e800500ca255c18181890a6a00ca00ec01d000600ec03280bf000a255a01dc065064a255c11f80030f021e241bb807912a6084c17c87a2803b000c00b8043047e007401d87928087005c01c8003017e276201fc0050aae000401f805b047e0654000820f035a037400d403f8002000c213800513b1007e007801e807706541c3403386b2000c019824c80271404497400f8066138400780130002001401d8485073e155c01f80488077120c0dd804b0086011401d85130066138400780130002002c002804d005200fc4ed805307420ef412d805507960cda026c03300260e7a025c03309c2004c0254043808a144c01984e1001e004c000800b000a06ec02181e5073e17c401482a50093033c02940458066004c1d24043890600040dd82450a26002c18c403b8066004c2bc403389c2003c01980fd0026144c1fd80010016001403b8005043900ce00284850439003e002855706ce004c007803b073d003e007803309c2062a019c0050aae0d9c0198013000200941cf87e10dce13845ae885480770cec00880d48067004c2e58371006500c6067881a802700140a983d70002138402280130016144c0cb81d3028d007e241804301160524241804305460d3c04583dd07f200c400584a9000a003c036803b003d010e2418005068a034c0228128807f019400583a50052031a019c00509c2079a017c065000a155c1d38483162e04ac0b4402586760092015cb390a15009e25f84c301a9006600c8050804b004400285570289004601389e7000a083c01781ad007e01bc089811d02b200440dc8043047205ac24b84b9004a18d4303842d0aae0d144418367090a00ca008c20f005e06b401f806f022604740018011027e060c01580610aae0d141b38033839e27f2015c20f015a06b2013c00f000a06b401f855706ce07140e64025835a009c01f806a803f034403b8aef0b06086c07d400d8aae0d9c4e4881a800f0034003806a802b2d0c0ed400f80460016241807509c2007c0078049004a198c019805d13f60014123802b065202cc2268062800b003c00f802513f6017433180330a26012400a8241162a0364060805f00f605cc038813b000a003411084ff0099018e0dd875480bb003c012801f0cc60054005837314cd00ce01983a4804b01241fb401f8376003c02481e908020d1400f802513f90126024805d0caa0124007805d080212a4031801509b6021c09983a480c710042548325048e005400584db060e020a02ec049001e023420081bf002a057c0338157015e007c4fe897d07a627d2024c4e100c60054007800b03160ccc02482d302a2136c26f825d00b2172c4fd83eb01ee2d74372405980820452024c325048e005400584db09be020a007c19501220174044807f001e0e9402c84f7080212a400a81a707f203640248637038d016600780150122007c044805d080212a405881a701260fe40508059126a027404d86ce8123003c046c34508010226007840109520d140d3801500fe003c078840100ba0d1458a80a101ce046c029801f053a02d42e785af04560f341ec89f680bb017403fc015001e1004120808f07f205d2007c07509c2003a03ac01500fd017600a824c801f005415180fd09ea137c26d8075001617941f7805d000a003400781a1054a018c04680c280bb005415184df09b603f427a800b0352069c070401580ba01941928003002a000404484a901322d540484089864a017450f816280bb0c94001805d0b32159410f405d864a0224001805d036502260008325013e02ac0538b3b01be03cc1838088813f159c1928599013e091c11d82af01dd027e1928599002a000c17980a902ba0b5a04cc247045a036c0ed80ba8123052c0cd80ba80ff0c94126407581d20004052406380ea0c94001800b09c2137c26d806300261214201808b0a26021c33180c101fe0f5c002807f06a60502043c0b101221eec0128998810706f42c082d880eb0c1c031c513064a136c26f800300160c640a8845b05b101862428acc80b71f1c0f2824d03c61f1a026c3c70321009e08f8b26803b009c03581090039011e0018303023100b61378111021d0096030830500c2091c11680db004a000c03a81d7018a0bfc183804700c601340ce802d04de045c0c98131004500b60eb8003000e0034051806b00590136001807503b2013429a853f067101361838247018a075c001822d01b6016c09c8083000e139c026815a810704e409184110532071414b4063860e091c06281d70006000411680db078e26341708535019a020c03181391605020e00182e10a6a017412380c503ae000411680db078e033403181050059) (q (ReplayFast.packedGroup 4 0x33c00e4007800e0fe40048aaa800f120c003800f011e0004002800d0aae004401680cf003a00bc0924011800a155c01840078906004c0028001001e00341fc8003007200b404083e48003001c000825f0013003c17c8010800303d407c8005000200540198022800303d407c80050046001400081df00110056007800502ca059c0ee8254800f002c00f80150906004c0028023000e006c00b849b0922147c0158347085d005e00a8005004600cc00b401b802a00140118033025604dc00bc2f904c900562418013001e0014547813503ba059403380f5002e0484064801b006d002e2418005004600060078001012a003c0108027004a003c00980050042009c00683670002002c01480e30ab625f42f3801502e200d42e540218032004c26e84e3162a1404020803c8033003c00b40138032003c0028557002625f4067802080270014007855700220c14067803f03021fac04b801280330064182801f801e004200ac03b0fc1000e001801e8017002c00a403f8006015a01ec00b035100ee00181768073000c1604033800617c2015c00b084900a6001810a804f000c203402180062c3200ec003162d006600180b0802f000c125401380061baa005c00300150006000807280230934001c0050046000601c855703c6005c00880030002) (ReplayFast.packedGroup 1 0x4181801e800300640058007000200141d380030019001e24180050aae0004007800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18170 : (runProg 6 (evenMask 217) (s18170,get4 s18170 0) p18170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h48 h82 h84 h86 h88 h94 h104 h106 h108 h116 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u125 := (R u126 (R u118 (R u94 Z3212 94) 118) 126)
  have u128 := (R u126 (R u118 (R u94 Z3218 94) 118) 126)
  have u122 := (R u126 (R u118 (R u94 Z3221 94) 118) 126)
  have u110 := (R u126 (R u118 (R u94 Z3223 94) 118) 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18170 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5504 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R (R (R (R Z7277 u18 18) u82 82) u104 104) u122 122),(R Z965 u84 84),(R Z965 u84 84)⟩,Z2033,Z3719⟩,⟨⟨(R u65 Z221 65),(R Z5857 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1364,(R u127 (R u79 Z2447 79) 127),(R Z4218 u84 84)⟩,⟨⟨(R u65 Z452 65),(R Z6490 u122 122),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 Z1538 94),(R u127 Z2852 127),(R Z4925 u84 84)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z6914 u18 18) u82 82) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1826,Z3327,(R (R Z5198 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5606,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R Z7647 u108 108),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u106 Z2115 106),Z3829⟩,⟨⟨Z270,Z6054,Z270,Z270⟩,Z1396,(R u113 Z2540 113),(R Z4406 u48 48)⟩,⟨⟨(R u106 Z501 106),(R (R Z6638 u104 104) u110 110),(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1629 u30 30),(R (R Z2986 u42 42) u62 62),Z4966⟩,⟨⟨(R u15 Z726 15),(R (R Z7040 u18 18) u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R Z1866 u104 104) u108 108),Z3455,(R Z5245 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5715,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1217 88),(R (R Z7682 u110 110) u116 116),(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2214,Z3875⟩,⟨⟨(R u79 Z328 79),(R (R Z6182 u18 18) u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1412,Z2665,(R Z4634 u48 48)⟩,⟨⟨(R u79 Z557 79),(R (R Z6749 u18 18) u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1736 u42 42),Z3068,(R Z5008 u48 48)⟩,⟨⟨(R u79 Z752 79),(R (R Z7190 u18 18) u82 82),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1920,Z3574,(R (R Z5288 u48 48) u84 84)⟩⟩,⟨⟨⟨Z174,(R Z5784 u48 48),Z174,Z174⟩,Z1283,Z2321,Z4080⟩,⟨⟨(R u88 Z385 88),(R (R (R Z6218 u18 18) u82 82) u110 110),(R u88 Z385 88),(R u88 Z385 88)⟩,(R Z1446 u84 84),(R u126 (R u118 Z2793 118) 126),(R Z4822 u48 48)⟩,⟨⟨Z612,(R Z6845 u116 116),Z612,Z612⟩,Z1798,(R u63 Z3237 63),(R Z5065 u84 84)⟩,⟨⟨(R u79 Z792 79),(R (R (R Z7237 u18 18) u82 82) u122 122),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u118 Z1960 118),Z3639,(R Z5380 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5532,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R (R (R (R Z7287 u18 18) u82 82) u110 110) u116 116),Z978,Z978⟩,Z2040,Z3742⟩,⟨⟨(R u65 Z232 65),(R Z5869 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1376,(R u49 Z2515 49),(R Z4248 u84 84)⟩,⟨⟨Z473,(R Z6568 u122 122),Z473,Z473⟩,(R u94 (R Z1547 u86 86) 94),(R (R Z2881 u24 24) u54 54),(R Z4929 u84 84)⟩,⟨⟨Z671,Z6972,Z671,Z671⟩,Z1830,Z3397,(R Z5212 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z7655 u108 108),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,Z2128,Z3842⟩,⟨⟨Z286,(R Z6100 u122 122),Z286,Z286⟩,Z1400,(R u118 (R u113 Z2573 113) 118),(R Z4454 u48 48)⟩,⟨⟨Z512,(R Z6672 u122 122),Z512,Z512⟩,(R u88 Z1649 88),(R u63 Z3024 63),Z4970⟩,⟨⟨(R u15 Z735 15),(R (R (R Z7050 u18 18) u82 82) u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,Z1874,Z3463,(R Z5258 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5743 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z7749 u104 104) u108 108),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R Z2237 u108 108),(R Z3982 u84 84)⟩,⟨⟨(R u79 Z340 79),(R (R Z6194 u18 18) u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1423,Z2670,(R Z4747 u48 48)⟩,⟨⟨Z580,(R (R (R Z6757 u18 18) u82 82) u104 104),Z580,Z580⟩,(R u106 Z1752 106),Z3087,(R Z5017 u48 48)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,Z1925,Z3595,(R (R Z5308 u48 48) u84 84)⟩⟩,⟨⟨⟨Z185,Z5809,Z185,Z185⟩,Z1288,(R (R Z2344 u110 110) u125 125),Z4116⟩,⟨⟨(R u88 Z396 88),(R (R (R Z6230 u18 18) u82 82) u122 122),(R u88 Z396 88),(R u88 Z396 88)⟩,(R Z1471 u30 30),(R u63 Z2811 63),(R Z4872 u48 48)⟩,⟨⟨(R Z616 u108 108),(R (R Z6864 u104 104) u108 108),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1813,(R u127 Z3258 127),(R (R Z5084 u48 48) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z1978,Z3647,(R Z5387 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5555 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z7299,Z1023,Z1023⟩,Z2049,Z3765⟩,⟨⟨(R u65 Z239 65),(R (R Z5964 u18 18) u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1387,(R u113 Z2527 113),(R Z4270 u86 86)⟩,⟨⟨(R Z485 u42 42),(R Z6584 u108 108),(R Z485 u42 42),(R Z485 u42 42)⟩,(R u63 (R u15 Z1572 15) 63),(R (R Z2885 u24 24) u54 54),(R Z4938 u86 86)⟩,⟨⟨(R Z695 u30 30),(R Z6978 u110 110),(R Z695 u30 30),(R Z695 u30 30)⟩,Z1834,Z3420,(R Z5224 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5647 u48 48),Z88,Z88⟩,⟨(R Z1153 u24 24),(R Z7664 u116 116),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z3854⟩,⟨⟨(R Z297 u86 86),Z6140,(R Z297 u86 86),(R Z297 u86 86)⟩,Z1404,(R u49 Z2610 49),(R Z4538 u48 48)⟩,⟨⟨(R u79 Z539 79),(R (R Z6688 u108 108) u122 122),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3049 127),Z4977⟩,⟨⟨(R u79 Z744 79),(R (R Z7173 u18 18) u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,Z1896,Z3530,(R Z5268 u84 84)⟩⟩,⟨⟨⟨Z149,(R Z5757 u48 48),Z149,Z149⟩,⟨Z1236,(R (R Z7788 u108 108) u116 116),Z1236,Z1236⟩,Z2250,(R Z4034 u48 48)⟩,⟨⟨(R u79 Z346 79),(R (R Z6202 u18 18) u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1432,(R u118 (R u113 Z2732 113) 118),Z4766⟩,⟨⟨Z590,Z6767,Z590,Z590⟩,(R u106 Z1758 106),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5032 u48 48)⟩,⟨⟨(R u15 Z764 15),(R (R (R Z7226 u18 18) u82 82) u122 122),(R u15 Z764 15),(R u15 Z764 15)⟩,Z1931,Z3616,(R Z5329 u86 86)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5823,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1304,(R (R (R Z2374 u42 42) u48 48) u62 62),Z4142⟩,⟨⟨(R u65 Z434 65),(R Z6424 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1490,(R u127 Z2834 127),(R Z4898 u48 48)⟩,⟨⟨(R u15 Z622 15),(R (R Z6901 u18 18) u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1818,(R (R u127 (R Z3263 u125 125) 127) u128 128),Z5155⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2002,Z3665,(R (R Z5412 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5581 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,(R Z7429 u108 108),Z1064,Z1064⟩,(R Z2108 u42 42),Z3799⟩,⟨⟨Z262,(R Z6012 u108 108),Z262,Z262⟩,Z1392,(R u113 Z2533 113),(R Z4306 u86 86)⟩,⟨⟨Z496,(R Z6612 u108 108),Z496,Z496⟩,(R u127 (R u79 Z1598 79) 127),(R u49 Z2921 49),(R Z4950 u86 86)⟩,⟨⟨(R u94 Z709 94),(R (R Z7018 u104 104) u110 110),(R u94 Z709 94),(R u94 Z709 94)⟩,Z1838,Z3437,(R Z5232 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5698 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1161 88),(R (R Z7670 u104 104) u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2189,Z3863⟩,⟨⟨(R u15 Z309 15),(R (R Z6170 u18 18) u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1408,(R u113 Z2635 113),(R Z4605 u48 48)⟩,⟨⟨(R u79 Z550 79),Z6719,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3057 127),(R Z4987 u48 48)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z1906,Z3553,(R Z5275 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z5764 u48 48),Z161,Z161⟩,⟨Z1265,(R (R (R Z7831 u104 104) u116 116) u122 122),Z1265,Z1265⟩,(R (R Z2268 u42 42) u48 48),(R Z4060 u86 86)⟩,⟨⟨(R Z377 u24 24),(R (R Z6210 u18 18) u82 82),(R Z377 u24 24),(R Z377 u24 24)⟩,(R Z1442 u84 84),(R u113 Z2745 113),(R Z4782 u84 84)⟩,⟨⟨Z602,(R Z6824 u108 108),Z602,Z602⟩,Z1788,(R u63 Z3140 63),(R Z5052 u48 48)⟩,⟨⟨(R u79 Z788 79),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,Z1939,Z3620,(R Z5364 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5832 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u94 Z1326 94),(R u63 (R u15 Z2421 15) 63),(R Z4202 u84 84)⟩,⟨⟨(R u65 Z446 65),(R Z6474 u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u126 (R u94 Z1530 94) 126),(R u127 Z2846 127),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R u79 Z647 79),(R (R Z6907 u18 18) u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1822,Z3317,(R Z5187 u48 48)⟩,⟨⟨Z943,(R (R (R Z7269 u18 18) u82 82) u116 116),Z943,Z943⟩,(R Z2027 u104 104),Z3697,Z5470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5510,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R (R Z7280 u18 18) u82 82) u116 116),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2034,Z3724⟩,⟨⟨(R u65 Z225 65),(R Z5858 u48 48),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1366,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R Z4230 u84 84)⟩,⟨⟨Z459,(R Z6492 u122 122),Z459,Z459⟩,(R u126 (R u94 Z1539 94) 126),Z2855,(R Z4926 u84 84)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z6916 u18 18) u82 82) u122 122),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1827,Z3359,(R (R Z5199 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5608,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R Z7648 u110 110),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u106 Z2116 106),Z3830⟩,⟨⟨Z275,Z6072,Z275,Z275⟩,Z1397,(R u49 Z2543 49),Z4422⟩,⟨⟨(R u106 Z503 106),(R (R Z6642 u104 104) u116 116),(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1630 u24 24) u30 30),(R Z2989 u42 42),Z4967⟩,⟨⟨(R u15 Z727 15),(R (R Z7041 u18 18) u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,(R (R Z1868 u108 108) u116 116),Z3456,(R Z5248 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5721 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1218 88),(R (R Z7684 u110 110) u122 122),(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2230,Z3880⟩,⟨⟨(R u79 Z331 79),(R (R Z6184 u18 18) u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1413,Z2666,(R Z4678 u48 48)⟩,⟨⟨Z562,(R (R Z6752 u18 18) u82 82),Z562,Z562⟩,(R Z1737 u42 42),Z3071,Z5009⟩,⟨⟨(R u79 Z753 79),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1922,Z3575,(R (R Z5299 u48 48) u84 84)⟩⟩,⟨⟨⟨Z178,(R Z5792 u48 48),Z178,Z178⟩,Z1285,Z2339,Z4082⟩,⟨⟨Z390,(R (R (R Z6220 u18 18) u82 82) u110 110),Z390,Z390⟩,Z1447,(R u126 (R u118 Z2796 118) 126),(R Z4855 u48 48)⟩,⟨⟨(R Z613 u108 108),(R Z6849 u104 104),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1799,(R u63 Z3241 63),(R Z5067 u84 84)⟩,⟨⟨(R u79 Z793 79),(R (R Z7248 u18 18) u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u118 Z1969 118),Z3641,(R Z5382 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R (R (R (R Z7289 u18 18) u82 82) u110 110) u122 122),Z979,Z979⟩,Z2042,Z3743⟩,⟨⟨(R u65 Z233 65),(R (R Z5887 u18 18) u82 82),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1377,(R u49 Z2518 49),(R Z4258 u86 86)⟩,⟨⟨(R Z482 u42 42),Z6572,(R Z482 u42 42),(R Z482 u42 42)⟩,Z1553,(R (R Z2882 u24 24) u54 54),(R (R Z4933 u48 48) u84 84)⟩,⟨⟨Z684,Z6974,Z684,Z684⟩,Z1831,Z3412,(R (R Z5218 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5621 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1102 u18 18) u24 24) u30 30) u54 54),(R Z7657 u116 116),(R (R (R (R Z1102 u18 18) u24 24) u30 30) u54 54),(R (R (R (R Z1102 u18 18) u24 24) u30 30) u54 54)⟩,Z2135,Z3847⟩,⟨⟨Z288,(R (R Z6102 u18 18) u82 82),Z288,Z288⟩,Z1401,Z2594,Z4462⟩,⟨⟨(R u15 Z518 15),(R (R Z6678 u108 108) u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u49 (R u1 Z1669 1) 49),(R u63 Z3025 63),Z4971⟩,⟨⟨(R u15 Z741 15),(R (R (R Z7052 u18 18) u82 82) u122 122),(R u15 Z741 15),(R u15 Z741 15)⟩,Z1879,Z3465,(R (R Z5264 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5747 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z7751 u104 104) u116 116),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R Z2238 u108 108),(R Z3986 u86 86)⟩,⟨⟨(R u79 Z341 79),(R (R Z6196 u18 18) u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1424,Z2671,Z4749⟩,⟨⟨Z581,(R (R (R Z6759 u18 18) u82 82) u108 108),Z581,Z581⟩,(R u106 Z1753 106),Z3091,Z5019⟩,⟨⟨(R u15 Z759 15),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u15 Z759 15),(R u15 Z759 15)⟩,Z1926,Z3613,(R Z5310 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5811 u48 48),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1291,(R (R Z2345 u110 110) u125 125),(R Z4122 u84 84)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z6232 u18 18) u82 82) u122 122),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u94 Z1478 94),(R u63 Z2814 63),Z4874⟩,⟨⟨(R Z617 u108 108),(R (R Z6866 u104 104) u116 116),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1814,(R u127 Z3259 127),(R Z5111 u48 48)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z7253 u18 18) u82 82) u110 110),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z1980,Z3658,(R Z5388 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5562 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z7320,Z1025,Z1025⟩,Z2053,Z3773⟩,⟨⟨Z244,Z5994,Z244,Z244⟩,Z1388,(R u113 Z2529 113),(R Z4290 u86 86)⟩,⟨⟨Z486,(R Z6600 u122 122),Z486,Z486⟩,(R u63 (R u15 Z1573 15) 63),(R u118 (R u88 Z2889 88) 118),(R Z4941 u86 86)⟩,⟨⟨(R u94 Z703 94),(R Z6979 u116 116),(R u94 Z703 94),(R u94 Z703 94)⟩,Z1835,Z3432,(R Z5225 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5648 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1156 88),(R Z7666 u122 122),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R (R u106 Z2186 106) u108 108) u122 122),Z3858⟩,⟨⟨(R Z298 u86 86),(R Z6152 u108 108),(R Z298 u86 86),(R Z298 u86 86)⟩,Z1405,(R u113 Z2632 113),Z4548⟩,⟨⟨(R u79 Z543 79),(R (R Z6706 u116 116) u122 122),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3050 127),Z4980⟩,⟨⟨(R u79 Z745 79),(R (R Z7175 u18 18) u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,Z1899,Z3531,(R Z5269 u84 84)⟩⟩,⟨⟨⟨Z158,Z5758,Z158,Z158⟩,⟨Z1259,(R (R Z7791 u110 110) u116 116),Z1259,Z1259⟩,Z2251,(R Z4054 u84 84)⟩,⟨⟨Z353,(R (R Z6204 u18 18) u82 82),Z353,Z353⟩,Z1436,(R u118 (R u113 Z2733 113) 118),(R (R Z4768 u84 84) u86 86)⟩,⟨⟨Z593,(R Z6786 u104 104),Z593,Z593⟩,Z1761,(R (R (R Z3120 u108 108) u122 122) u128 128),Z5034⟩,⟨⟨(R u15 Z766 15),(R (R Z7228 u18 18) u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,Z1933,Z3617,(R Z5341 u86 86)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5824 u48 48),(R Z192 u84 84),(R Z192 u84 84)⟩,(R (R Z1309 u18 18) u30 30),Z2401,(R Z4174 u48 48)⟩,⟨⟨(R u65 Z437 65),(R Z6448 u122 122),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1499 u125 125),(R u127 Z2837 127),(R Z4899 u48 48)⟩,⟨⟨(R u15 Z634 15),(R (R Z6902 u18 18) u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1819,(R u63 Z3269 63),(R Z5161 u48 48)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2016,Z3680,(R (R Z5413 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5582 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1069,Z7643,Z1069,Z1069⟩,(R u106 Z2110 106),Z3823⟩,⟨⟨Z263,(R (R Z6034 u18 18) u82 82),Z263,Z263⟩,Z1393,(R u113 Z2534 113),Z4346⟩,⟨⟨Z497,(R Z6628 u122 122),Z497,Z497⟩,(R u127 (R u79 Z1599 79) 127),(R u113 Z2952 113),Z4952⟩,⟨⟨(R u94 Z711 94),(R (R Z7019 u104 104) u116 116),(R u94 Z711 94),(R u94 Z711 94)⟩,Z1843,Z3439,(R Z5236 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5703 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1162 88),(R (R Z7672 u104 104) u122 122),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2191,Z3864⟩,⟨⟨(R u15 Z315 15),(R (R Z6172 u18 18) u82 82),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1409,(R u113 Z2636 113),(R Z4606 u48 48)⟩,⟨⟨(R u79 Z551 79),(R Z6728 u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1712,(R u127 Z3061 127),Z4989⟩,⟨⟨(R u79 Z749 79),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u79 Z749 79),(R u79 Z749 79)⟩,Z1912,Z3563,(R (R Z5281 u48 48) u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5775 u48 48),Z164,Z164⟩,Z1268,Z2295,Z4066⟩,⟨⟨(R Z378 u24 24),(R (R Z6212 u18 18) u82 82),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1443,(R u126 (R u118 Z2781 118) 126),(R (R Z4795 u48 48) u86 86)⟩,⟨⟨Z603,(R Z6826 u116 116),Z603,Z603⟩,Z1789,(R u63 Z3232 63),Z5054⟩,⟨⟨(R u79 Z789 79),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u79 Z789 79),(R u79 Z789 79)⟩,Z1942,Z3632,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5833 u48 48),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1338 u82 82) u122 122),(R u127 (R u79 Z2437 79) 127),(R Z4206 u84 84)⟩,⟨⟨(R u65 Z447 65),(R Z6476 u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 Z1532 94),(R u127 Z2847 127),(R Z4922 u84 84)⟩,⟨⟨(R u79 Z648 79),(R (R Z6909 u18 18) u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1823,Z3318,(R Z5188 u48 48)⟩,⟨⟨Z960,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z960,Z960⟩,(R Z2028 u104 104),Z3701,(R Z5477 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5511,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R (R (R Z7284 u18 18) u82 82) u108 108) u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2036,Z3729⟩,⟨⟨(R u65 Z226 65),(R Z5863 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1370,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z4238 u48 48) u84 84)⟩,⟨⟨Z462,Z6540,Z462,Z462⟩,(R u126 (R u94 Z1542 94) 126),Z2859,(R Z4927 u84 84)⟩,⟨⟨(R u79 Z660 79),Z6920,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1828,Z3380,(R (R (R Z5204 u48 48) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5613 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z7649 u116 116),Z1075,Z1075⟩,(R u106 Z2119 106),Z3831⟩,⟨⟨Z277,(R Z6076 u104 104),Z277,Z277⟩,Z1398,(R u49 Z2544 49),Z4430⟩,⟨⟨(R u106 Z504 106),(R (R Z6652 u104 104) u122 122),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u94 (R u88 Z1643 88) 94),(R (R Z2990 u42 42) u62 62),Z4968⟩,⟨⟨(R u15 Z728 15),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u15 Z728 15),(R u15 Z728 15)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3460,(R (R Z5254 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5728 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1228 88),(R Z7734 u104 104),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2235,Z3881⟩,⟨⟨(R u79 Z334 79),(R (R Z6186 u18 18) u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1414,Z2667,(R Z4710 u48 48)⟩,⟨⟨Z565,(R (R Z6754 u18 18) u82 82),Z565,Z565⟩,(R u106 Z1749 106),Z3085,Z5010⟩,⟨⟨(R u79 Z754 79),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,Z1923,Z3589,(R (R Z5303 u48 48) u84 84)⟩⟩,⟨⟨⟨Z180,(R Z5803 u48 48),Z180,Z180⟩,Z1286,(R (R Z2342 u110 110) u125 125),(R Z4106 u48 48)⟩,⟨⟨(R u88 Z391 88),(R (R (R Z6222 u18 18) u82 82) u116 116),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1464,(R u118 (R Z2802 u86 86) 118),(R Z4864 u48 48)⟩,⟨⟨(R Z614 u108 108),(R Z6851 u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1808,(R u63 Z3247 63),(R (R Z5069 u48 48) u84 84)⟩,⟨⟨(R u79 Z794 79),(R (R Z7249 u18 18) u82 82),(R u79 Z794 79),(R u79 Z794 79)⟩,(R (R Z1972 u104 104) u110 110),Z3642,(R Z5384 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5547 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R (R (R (R Z7291 u18 18) u82 82) u116 116) u122 122),Z980,Z980⟩,Z2043,Z3756⟩,⟨⟨(R u65 Z237 65),Z5960,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1381,(R u49 Z2524 49),(R Z4262 u86 86)⟩,⟨⟨(R Z483 u42 42),(R Z6576 u104 104),(R Z483 u42 42),(R Z483 u42 42)⟩,(R u63 (R u15 Z1563 15) 63),(R (R Z2883 u24 24) u54 54),(R Z4934 u84 84)⟩,⟨⟨Z689,(R Z6975 u104 104),Z689,Z689⟩,Z1832,Z3417,(R Z5220 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5623,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z7662 u108 108),Z1129,Z1129⟩,(R u106 Z2171 106),Z3848⟩,⟨⟨(R Z294 u86 86),(R (R Z6104 u18 18) u82 82),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1402,(R u49 Z2597 49),(R Z4498 u48 48)⟩,⟨⟨(R u15 Z519 15),(R (R Z6680 u108 108) u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u49 (R u1 Z1675 1) 49),(R u63 Z3037 63),(R Z4975 u48 48)⟩,⟨⟨(R u79 Z742 79),(R Z7115 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,Z1885,Z3498,(R Z5265 u84 84)⟩⟩,⟨⟨⟨Z139,(R Z5748 u48 48),Z139,Z139⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z7777 u104 104) u108 108),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R Z2240 u108 108),Z3998⟩,⟨⟨(R u79 Z343 79),(R (R Z6198 u18 18) u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1426,(R u49 Z2719 49),(R Z4751 u84 84)⟩,⟨⟨Z585,(R (R (R Z6760 u18 18) u82 82) u110 110),Z585,Z585⟩,(R u106 Z1755 106),Z3096,(R Z5025 u48 48)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u15 Z760 15),(R u15 Z760 15)⟩,Z1928,Z3614,(R Z5318 u86 86)⟩⟩,⟨⟨⟨Z189,(R Z5812 u48 48),Z189,Z189⟩,Z1292,Z2357,(R Z4126 u86 86)⟩,⟨⟨Z406,(R Z6292 u122 122),Z406,Z406⟩,(R u94 Z1479 94),(R u63 Z2815 63),(R Z4879 u48 48)⟩,⟨⟨Z618,(R (R Z6875 u108 108) u116 116),Z618,Z618⟩,Z1815,(R u127 Z3260 127),(R Z5144 u48 48)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z1990,Z3661,(R (R Z5393 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5573 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z7338 u108 108),Z1027,Z1027⟩,(R Z2055 u48 48),Z3794⟩,⟨⟨Z247,Z6000,Z247,Z247⟩,Z1389,(R u113 Z2530 113),(R (R Z4298 u48 48) u86 86)⟩,⟨⟨(R u106 Z489 106),(R Z6604 u104 104),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u127 (R u79 Z1589 79) 127),Z2912,(R Z4943 u86 86)⟩,⟨⟨(R u94 Z705 94),(R Z6981 u122 122),(R u94 Z705 94),(R u94 Z705 94)⟩,Z1836,Z3433,(R Z5226 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5668 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1158 88),(R (R Z7668 u104 104) u108 108),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3860⟩,⟨⟨(R Z299 u86 86),(R Z6156 u110 110),(R Z299 u86 86),(R Z299 u86 86)⟩,Z1406,(R u113 Z2633 113),(R Z4574 u48 48)⟩,⟨⟨(R u79 Z544 79),(R (R Z6714 u18 18) u82 82),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z3051 127),Z4981⟩,⟨⟨(R u79 Z746 79),(R (R Z7176 u18 18) u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,Z1900,Z3536,(R (R Z5273 u48 48) u84 84)⟩⟩,⟨⟨⟨Z159,Z5759,Z159,Z159⟩,⟨Z1260,(R (R (R Z7824 u104 104) u108 108) u116 116),Z1260,Z1260⟩,Z2252,(R Z4056 u84 84)⟩,⟨⟨Z366,(R (R (R Z6206 u18 18) u82 82) u104 104),Z366,Z366⟩,Z1439,(R u113 Z2738 113),(R Z4775 u84 84)⟩,⟨⟨Z594,Z6819,Z594,Z594⟩,Z1765,(R (R (R Z3122 u108 108) u116 116) u128 128),(R Z5043 u48 48)⟩,⟨⟨(R u79 Z785 79),(R (R Z7229 u18 18) u82 82),(R u79 Z785 79),(R u79 Z785 79)⟩,Z1935,Z3618,(R Z5343 u86 86)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z5828 u48 48),(R Z193 u84 84),(R Z193 u84 84)⟩,(R u94 Z1315 94),(R u63 (R u15 Z2417 15) 63),(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u65 Z440 65),Z6454,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 Z1527 94),(R u127 Z2840 127),(R Z4904 u84 84)⟩,⟨⟨(R u79 Z645 79),(R (R Z6904 u18 18) u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1820,(R u63 Z3271 63),(R Z5168 u48 48)⟩,⟨⟨Z917,(R (R (R Z7265 u18 18) u82 82) u104 104),Z917,Z917⟩,(R Z2024 u104 104),Z3686,Z5464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5598,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),Z7644,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u106 Z2112 106),Z3826⟩,⟨⟨Z267,(R (R Z6036 u18 18) u82 82),Z267,Z267⟩,Z1394,(R u113 Z2536 113),(R Z4354 u48 48)⟩,⟨⟨(R u106 Z498 106),(R Z6632 u104 104),(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1627 u24 24) u30 30),(R u113 Z2953 113),Z4961⟩,⟨⟨(R u94 Z714 94),(R (R Z7037 u18 18) u82 82),(R u94 Z714 94),(R u94 Z714 94)⟩,Z1848,Z3451,(R Z5237 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,(R (R Z7678 u108 108) u110 110),Z1181,Z1181⟩,Z2211,Z3866⟩,⟨⟨(R u15 Z318 15),(R (R Z6174 u18 18) u82 82),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1410,(R Z2645 u116 116),(R Z4607 u48 48)⟩,⟨⟨(R u79 Z555 79),(R (R Z6731 u18 18) u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1733 u42 42),(R u127 Z3062 127),Z5000⟩,⟨⟨(R u79 Z750 79),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,Z1917,Z3564,(R Z5282 u84 84)⟩⟩,⟨⟨⟨Z165,(R Z5779 u48 48),Z165,Z165⟩,Z1274,Z2300,Z4070⟩,⟨⟨Z380,(R (R (R Z6214 u18 18) u82 82) u108 108),Z380,Z380⟩,(R Z1444 u84 84),(R u126 (R u118 Z2787 118) 126),(R Z4797 u86 86)⟩,⟨⟨Z605,Z6839,Z605,Z605⟩,Z1796,(R u63 Z3233 63),(R Z5063 u84 84)⟩,⟨⟨(R u79 Z790 79),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u118 Z1956 118),Z3633,(R Z5373 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5853 u48 48),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1341,(R u127 (R u79 Z2443 79) 127),(R Z4210 u84 84)⟩,⟨⟨(R u65 Z449 65),(R Z6478 u110 110),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u126 (R u94 Z1533 94) 126),(R u127 Z2849 127),(R Z4923 u84 84)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1824,Z3320,(R (R Z5194 u84 84) u86 86)⟩,⟨⟨Z961,(R (R (R (R Z7274 u18 18) u82 82) u104 104) u110 110),Z961,Z961⟩,Z2029,Z3706,Z5494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5519,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R (R (R Z7286 u18 18) u82 82) u108 108) u122 122),Z969,Z969⟩,Z2037,Z3739⟩,⟨⟨(R u65 Z227 65),(R Z5864 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1375,(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z4246 u84 84)⟩,⟨⟨Z471,(R Z6544 u104 104),Z471,Z471⟩,(R u126 (R u94 Z1545 94) 126),(R Z2880 u54 54),(R Z4928 u84 84)⟩,⟨⟨Z669,(R Z6929 u116 116),Z669,Z669⟩,Z1829,Z3395,(R (R Z5206 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1098 u18 18) u24 24) u30 30) u54 54),(R Z7653 u104 104),(R (R (R (R Z1098 u18 18) u24 24) u30 30) u54 54),(R (R (R (R Z1098 u18 18) u24 24) u30 30) u54 54)⟩,Z2121,Z3832⟩,⟨⟨Z284,Z6080,Z284,Z284⟩,Z1399,(R u49 Z2549 49),Z4446⟩,⟨⟨Z506,(R Z6656 u108 108),Z506,Z506⟩,(R u94 (R u88 Z1646 88) 94),Z3018,Z4969⟩,⟨⟨(R u15 Z732 15),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),Z3462,(R Z5256 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5739 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z7738 u116 116),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R Z2236 u108 108),Z3882⟩,⟨⟨(R u79 Z335 79),(R (R Z6188 u18 18) u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1421,Z2668,(R Z4714 u48 48)⟩,⟨⟨Z579,(R (R Z6755 u18 18) u82 82),Z579,Z579⟩,Z1751,Z3086,Z5012⟩,⟨⟨(R u79 Z755 79),(R (R Z7215 u18 18) u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,Z1924,Z3591,(R (R Z5307 u48 48) u84 84)⟩⟩,⟨⟨⟨Z182,(R Z5807 u48 48),Z182,Z182⟩,Z1287,(R Z2343 u110 110),Z4114⟩,⟨⟨(R u88 Z393 88),(R (R (R Z6224 u18 18) u82 82) u116 116),(R u88 Z393 88),(R u88 Z393 88)⟩,(R Z1470 u30 30),Z2806,Z4866⟩,⟨⟨(R Z615 u108 108),(R Z6853 u116 116),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1812,(R u127 Z3257 127),(R Z5071 u84 84)⟩,⟨⟨Z810,(R (R (R Z7250 u18 18) u82 82) u104 104),Z810,Z810⟩,Z1977,Z3644,(R (R Z5386 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z7298,Z990,Z990⟩,Z2046,Z3763⟩,⟨⟨(R u65 Z238 65),(R (R Z5962 u18 18) u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1382,(R u113 Z2525 113),(R Z4266 u86 86)⟩,⟨⟨(R Z484 u42 42),Z6580,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u63 (R u15 Z1569 15) 63),(R Z2884 u24 24),(R Z4935 u84 84)⟩,⟨⟨(R Z692 u30 30),(R Z6977 u108 108),(R Z692 u30 30),(R Z692 u30 30)⟩,Z1833,Z3418,(R Z5222 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5628 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1151 u24 24),(R Z7663 u110 110),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z3849⟩,⟨⟨(R Z296 u86 86),Z6136,(R Z296 u86 86),(R Z296 u86 86)⟩,Z1403,(R u49 Z2598 49),Z4506⟩,⟨⟨(R u15 Z531 15),(R (R Z6686 u108 108) u122 122),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3045 127),Z4976⟩,⟨⟨(R u79 Z743 79),(R Z7142 u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,Z1894,Z3528,(R Z5266 u84 84)⟩⟩,⟨⟨⟨Z141,Z5750,Z141,Z141⟩,⟨Z1235,(R (R Z7779 u104 104) u116 116),Z1235,Z1235⟩,Z2241,Z4002⟩,⟨⟨(R u79 Z344 79),(R (R Z6200 u18 18) u82 82),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1427,(R u118 (R u113 Z2727 113) 118),(R Z4764 u48 48)⟩,⟨⟨Z588,(R (R (R Z6761 u18 18) u82 82) u116 116),Z588,Z588⟩,(R u106 Z1756 106),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z5027⟩,⟨⟨(R u15 Z761 15),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,Z1929,Z3615,(R Z5327 u86 86)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5814,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1298,(R (R (R Z2371 u42 42) u48 48) u62 62),Z4138⟩,⟨⟨(R u1 Z414 1),(R Z6324 u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u94 Z1481 94),(R u63 Z2826 63),(R Z4890 u48 48)⟩,⟨⟨(R u15 Z621 15),(R (R Z6882 u116 116) u122 122),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1817,(R u127 Z3261 127),(R Z5153 u48 48)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1993,Z3663,(R (R Z5404 u48 48) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5577 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R Z7340 u116 116),Z1063,Z1063⟩,Z2083,Z3797⟩,⟨⟨Z261,Z6008,Z261,Z261⟩,Z1390,(R u113 Z2531 113),(R Z4302 u86 86)⟩,⟨⟨(R u106 Z492 106),Z6608,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u127 (R u79 Z1595 79) 127),(R u49 Z2920 49),(R (R Z4948 u48 48) u86 86)⟩,⟨⟨Z708,(R Z7006 u116 116),Z708,Z708⟩,Z1837,Z3434,(R (R Z5231 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5676 u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1159 88),(R (R Z7669 u104 104) u110 110),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z3861⟩,⟨⟨Z300,(R Z6168 u122 122),Z300,Z300⟩,Z1407,(R u113 Z2634 113),Z4582⟩,⟨⟨(R u79 Z545 79),Z6715,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z3056 127),Z4982⟩,⟨⟨(R u79 Z747 79),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,Z1901,Z3538,(R Z5274 u84 84)⟩⟩,⟨⟨⟨Z160,Z5762,Z160,Z160⟩,⟨Z1264,(R (R (R Z7826 u104 104) u108 108) u122 122),Z1264,Z1264⟩,Z2262,(R Z4058 u86 86)⟩,⟨⟨(R Z374 u24 24),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z374 u24 24),(R Z374 u24 24)⟩,(R Z1441 u84 84),(R u113 Z2739 113),(R (R Z4780 u48 48) u84 84)⟩,⟨⟨Z599,(R Z6822 u104 104),Z599,Z599⟩,Z1770,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z5051 u48 48)⟩,⟨⟨(R u79 Z786 79),(R (R Z7230 u18 18) u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,Z1937,Z3619,(R Z5350 u86 86)⟩⟩,⟨⟨⟨Z194,Z5830,Z194,Z194⟩,(R u94 Z1320 94),(R u63 (R u15 Z2420 15) 63),(R Z4198 u84 84)⟩,⟨⟨(R u65 Z441 65),(R Z6466 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u94 Z1529 94),(R u127 Z2841 127),(R Z4917 u48 48)⟩,⟨⟨(R u79 Z646 79),(R (R Z6905 u18 18) u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1821,(R u63 Z3273 63),(R Z5179 u48 48)⟩,⟨⟨Z922,(R (R (R Z7268 u18 18) u82 82) u110 110),Z922,Z922⟩,(R Z2025 u104 104),Z3690,(R Z5469 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5604 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),(R Z7645 u104 104),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u106 Z2113 106),Z3828⟩,⟨⟨Z269,Z6052,Z269,Z269⟩,Z1395,(R u113 Z2538 113),Z4370⟩,⟨⟨(R u106 Z500 106),(R (R Z6636 u104 104) u108 108),(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1628 u24 24) u30 30),(R u113 Z2958 113),Z4964⟩,⟨⟨(R Z719 u110 110),(R (R Z7038 u18 18) u82 82),(R Z719 u110 110),(R Z719 u110 110)⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3452,(R (R Z5243 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5713 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1216 88),(R (R Z7679 u108 108) u116 116),(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2212,Z3868⟩,⟨⟨(R u15 Z320 15),(R (R Z6176 u18 18) u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1411,Z2664,Z4610⟩,⟨⟨(R u79 Z556 79),(R (R Z6748 u18 18) u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1735,(R u127 Z3063 127),Z5002⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7187 u18 18) u82 82) u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1918,Z3572,(R Z5283 u84 84)⟩⟩,⟨⟨⟨Z172,(R Z5783 u48 48),Z172,Z172⟩,Z1282,Z2303,Z4074⟩,⟨⟨(R u88 Z382 88),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u88 Z382 88),(R u88 Z382 88)⟩,(R Z1445 u84 84),(R u126 (R u118 Z2790 118) 126),Z4817⟩,⟨⟨Z608,(R Z6841 u104 104),Z608,Z608⟩,Z1797,(R u63 Z3234 63),(R Z5064 u84 84)⟩,⟨⟨(R u79 Z791 79),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u79 Z791 79),(R u79 Z791 79)⟩,Z1957,Z3637,(R (R Z5378 u48 48) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5855,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1343,(R u127 (R u79 Z2446 79) 127),(R Z4212 u84 84)⟩,⟨⟨(R u65 Z450 65),(R Z6482 u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u126 (R u94 Z1536 94) 126),(R u127 Z2850 127),(R Z4924 u84 84)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1825,Z3324,(R (R Z5197 u84 84) u86 86)⟩,⟨⟨(R Z964 u84 84),(R (R (R (R Z7275 u18 18) u82 82) u104 104) u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2031,Z3716,Z5501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18170 ok18170)
