import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s35755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 828755793683021866) (lf 57349)) (node (lf 778255) (lf 702640714760290320) (lf 778255) (lf 778255)) (node (lf 565315) (lf 1008906379606097974) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 945863686705791044) (lf 7315742795) (lf 7315742795))) (node (node (lf 1188963496839159814) (lf 3539313) (lf 7674692309255023198258) (lf 1188963496839159814)) (node (lf 1400875) (lf 10469212184) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 14227996756) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676557187077582389332) (lf 990866690986606600) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429036952849072136) (lf 13087146008) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089973376620322978) (lf 138546787516440) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112149942421) (lf 860288693024784392) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345000124) (lf 7231862348601457147924) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825410069) (lf 14362632278) (lf 3825410069) (lf 3825410069)) (node (lf 67623924949035) (lf 819750797746552878) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861204) (lf 1062954526426628132) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3440913) (lf 6567806592340562624548) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3342667) (lf 891810587452260400) (lf 1204363)) (node (lf 2214830097) (lf 8264961079325340647440) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 12483166266) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 1062960569982378058) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11476770955) (lf 3359103) (lf 7453331383668640809016) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 95665028186136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573265) (lf 16912449648) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147509) (lf 9002947931467330224136) (lf 8121147509) (lf 8121147509))) (node (node (lf 5570207763) (lf 107212853674012) (lf 5570207763) (lf 5570207763)) (node (lf 7852236857) (lf 819740902141902876) (lf 7852236857) (lf 7852236857)) (node (lf 5839052823) (lf 105012756086796) (lf 5839052823) (lf 5839052823)) (node (lf 2105583) (lf 801722100888240148) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 1008919579315667022) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 864786793483468846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 1098983323848310826) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490079) (lf 6789203550022498926628) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 891816085010481200) (lf 4630814725)) (node (lf 1335331) (lf 864770300809052176) (lf 1335331) (lf 1335331)) (node (lf 1712325) (lf 117660629778496) (lf 1712325) (lf 1712325)) (node (lf 62129722499121) (lf 6936606350433440595976) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731940491) (lf 864780748316999696) (lf 8117504242315940200504) (lf 9731940491)) (node (lf 129754989887628) (lf 981890277923356696) (lf 129754989887628) (lf 129754989887628)) (node (lf 120410953375891) (lf 1135020364117442638) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846119099) (lf 9002749775282748817420) (lf 16846119099) (lf 16846119099))) (node (node (lf 46731190542357) (lf 1008906383028650038) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 117658213859356) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120868889) (lf 81370236190740) (lf 8120868889) (lf 8120868889)) (node (lf 8658034801) (lf 6936804515414115024916) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 123156241973344) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 8265105211006091182126) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095471648) (lf 828760194346844210) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326251) (lf 8117414159328276348964) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 1098989367538040880) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 954842293893496848) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053955576127045770) (lf 1008911877164236864) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 6567779555349635563528) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 107214061027352) (lf 9002956971651933814852) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 1135020364117164056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1135024762164019286) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067245805) (lf 7231952416195958210572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691192343) (lf 1135014320964337722) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 1098983322371915796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730837) (lf 954842291477086224) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564855) (lf 105565330604086) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 1062950674377728056) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 828753594659766310) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 1062942977795948586) (lf 155655)) (node (lf 1319055) (lf 95667175669776) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 1135007169977974838) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1062957271447494724) (lf 16846266603) (lf 16846266603))) (node (node (lf 1122439) (lf 3424633) (lf 7674728338052042227762) (lf 1122439)) (node (lf 10994736874783047434250) (lf 981870486713761816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297806) (lf 123159664394326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443654356) (lf 7231925392399170682888) (lf 16443654356) (lf 16443654356))) (node (node (lf 114908697043081) (lf 138551552344088) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094107699) (lf 7084333436405832597532) (lf 4094107699) (lf 4094107699)) (node (lf 134705007206549) (lf 891787499385962504) (lf 134705007206549) (lf 134705007206549)) (node (lf 1056891) (lf 8117306064141126238228) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 7822257252446690033710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 860288695038050342) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3293461) (lf 9002776810074652622884) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3490127) (lf 1062947375842476080) (lf 1597587)) (node (lf 4362346521) (lf 7084387473004291375120) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 8265096210403906191418) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 990907379560972370) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476885643) (lf 3473791) (lf 8707709980683172020280) (lf 11476885643)) (node (lf 12684976269) (lf 12214255640) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222141603906) (lf 954876378217087054) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615731) (lf 6789068428839538032652) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 4093943829) (lf 837755300114546716) (lf 4093943829) (lf 4093943829)) (node (lf 999917328870719638) (lf 846753702135431180) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056431) (lf 891794094777827348) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 1135020368882270286) (lf 14698111115) (lf 14698111115)) (node (lf 4362575931) (lf 116559910174766) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 105015977410608) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7674647265562168016932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3178845) (lf 990895278289027120) (lf 10000375941)) (node (lf 417827) (lf 116557896908816) (lf 417827) (lf 417827)) (node (lf 114362498449544) (lf 12885884992) (lf 114362498449544) (lf 114362498449544)) (node (lf 111225898279995991998988336) (lf 7748263089678137262088) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10537279629) (lf 927831143100301328) (lf 9002956965054864048184) (lf 10537279629)) (node (lf 25841409253391) (lf 1135012667535654936) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929188018558074372242) (lf 9298122900026426048596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727731888189) (lf 846753699786522636) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 83418980732527781374738436) (lf 107214598504502) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 10469965852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 860290892853379092) (lf 1794139) (lf 1794139)) (node (lf 8657969217) (lf 7748461254658811691028) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736230924) (lf 1135030264486920288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12953559197) (lf 8265123225404600696878) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 891810589130145842) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506479) (lf 7748515306650433257508) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 1098992666072973360) (lf 11208302727)) (node (lf 819750800901554310) (lf 963849493148254224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535523139655) (lf 1135012667536048192) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 7674584199774221926408) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 107214866432024) (lf 9003074071839315427408) (lf 7600842263877932630150)) (node (lf 62126769446929) (lf 116556286296088) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820693) (lf 1135030259722158176) (lf 6241820693) (lf 6241820693)) (node (lf 139105067180221) (lf 7674728317161321299980) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838921751) (lf 13087801408) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 9298167905236374257692) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 860285396368900132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 8117504222524730900500) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 79172890460176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96716463925156082222497824) (lf 864791192066850870) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990819) (lf 891816086688284732) (lf 1990819) (lf 1990819)) (node (lf 3440955) (lf 936839987327270950) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 9002812842170206535722) (lf 1138821)) (node (lf 1564827) (lf 8264925050528321617936) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 936857580520210502) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3539321) (lf 9002902918560800620594) (lf 1138699)) (node (lf 15772016811) (lf 1134992876326060056) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192783) (lf 123159932829786) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 7231952413996934955016) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674566190327676371080) (lf 864780749122306076) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094058533) (lf 8043564128240474112028) (lf 4094058533) (lf 4094058533)) (node (lf 1098999269653364884) (lf 990866691188293640) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007735) (lf 6936723450620822208532) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 983075) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393267) (lf 837765196256067630) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766869) (lf 860288695306485802) (lf 139103053766869) (lf 139103053766869)) (node (lf 3391773) (lf 882795691481890852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 891813885987192880) (lf 1409359877)) (node (lf 6510092321) (lf 8264979093723850162192) (lf 6510092321) (lf 6510092321)) (node (lf 14430036103) (lf 981886981401952314) (lf 14430036103) (lf 14430036103)) (node (lf 7584211023) (lf 1062970465587028060) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 123156241842243) (lf 7748515317645549535288) (lf 1155085)) (node (lf 15906349221) (lf 12482723864) (lf 15906349221) (lf 15906349221)) (node (lf 102158438020456222074355730) (lf 8265105228598277226574) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 738667307924226060) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 107214061568046) (lf 12013756563) (lf 12013756563)) (node (lf 11363464596172407341076) (lf 7822284264148849655836) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 6510272597) (lf 936825694683004940) (lf 6510272597) (lf 6510272597)) (node (lf 1958111) (lf 1062930883168043028) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 116561319755860) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 11677859886) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 111063492804656) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 7231952429390097743908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 945863679390810160) (lf 13221666949)) (node (lf 1466531) (lf 9664593936) (lf 1466531) (lf 1466531)) (node (lf 12175328513094792527882) (lf 8265096213702441074752) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 6051198663690790535176) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 1008895936393117712) (lf 9002893916859104002108) (lf 3154255887)) (node (lf 96218744414351) (lf 14630469656) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820755) (lf 9298167936022699835476) (lf 6241820755) (lf 6241820755)) (node (lf 68727329366077) (lf 990868890009862156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 954848892909928580) (lf 13087752250) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669463) (lf 8265069172313467502620) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 909808494965243924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 7231970434992514236436) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230797) (lf 138551552344184) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 9298167915131978907694) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564843680) (lf 846777891391242296) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326257) (lf 9002902910864219226148) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 1062970465587003440) (lf 13355901063)) (node (lf 12416508041) (lf 1008885488885170192) (lf 12416508041) (lf 12416508041)) (node (lf 114912858300615) (lf 119860592590926) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867123) (lf 801715503818473480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26939175854089) (lf 113262784528408) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 117655797940248) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 630578720997998600) (lf 64327672045637) (lf 64327672045637)) (node (lf 141304224653533) (lf 9002947933666353479692) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642887) (lf 107215269527616) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 6863008546213539004462) (lf 8120705081) (lf 8120705081)) (node (lf 53332555816989) (lf 860290893927120932) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326217) (lf 9003001981259928535060) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 6862891436130552741904) (lf 270363) (lf 270363)) (node (lf 96718788228421268019740704) (lf 119858981978166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315693605) (lf 1062954528037240892) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 9002812839971183280166) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 9002839863767970807850) (lf 1138823)) (node (lf 1564815) (lf 7084369458605781860368) (lf 1564815) (lf 1564815)) (node (lf 11953940565910645915652) (lf 116560715481146) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 1098987168514957382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885902347) (lf 3391869) (lf 9003001997752602951730) (lf 2885902347)) (node (lf 102816082649227) (lf 11677319192) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271053890756686) (lf 15033303136) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880279) (lf 7674692286165279014920) (lf 16577880279) (lf 16577880279))) (node (node (lf 936836693155217544) (lf 954870333855924252) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852154917) (lf 9297942725255005323292) (lf 7852154917) (lf 7852154917)) (node (lf 1761367) (lf 860268902083624972) (lf 1761367) (lf 1761367)) (node (lf 909407) (lf 6567806583544469602324) (lf 909407) (lf 909407))) (node (node (lf 6107389979) (lf 16912769148) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 7822284274044454305838) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890928797) (lf 891806191083634730) (lf 123709890928797) (lf 123709890928797)) (node (lf 3359007) (lf 945846087204601892) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 990893079265738800) (lf 2483134469)) (node (lf 12953329809) (lf 105562780467216) (lf 12953329809) (lf 12953329809)) (node (lf 13356277897) (lf 1135009369001164858) (lf 13356277897) (lf 13356277897)) (node (lf 16040943791) (lf 6051162634893771505672) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206980094371930122) (lf 783715955024183312) (lf 9002902921859335503928) (lf 1206980094371930122)) (node (lf 129754989936804) (lf 12885426200) (lf 129754989936804) (lf 129754989936804)) (node (lf 133605361361107) (lf 8265123242996786741326) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315739) (lf 7453223273088327909388) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 864776898415689756) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 1098983321835044876) (lf 6510272537) (lf 6510272537)) (node (lf 8658067577) (lf 7231925398996240449556) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 117658683899990) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 9298086850338686091310) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 129755190755376) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 8707691955289546227748) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 936857579513495600) (lf 1006706695)) (node (lf 1368103) (lf 9298086833846011674640) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 8265105220901695832128) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 6936642379230459625480) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 89619862323216) (lf 9002902928456405270596) (lf 9731956871)) (node (lf 855780147877691534) (lf 16912449560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995625029) (lf 1008923971792142422) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658419772) (lf 7231925394598193938444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 116558702747780) (lf 1008913531397734458) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651925158) (lf 954848890426392604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 990896931314827284) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 8117414150532183326740) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638221) (lf 837748699420622864) (lf 103914654638221) (lf 103914654638221)) (node (lf 516151) (lf 7084387493895012302902) (lf 516151) (lf 516151)) (node (lf 876647) (lf 936853738202202168) (lf 876647) (lf 876647)) (node (lf 3506485) (lf 8707854084876131860516) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 7231952437086679138354) (lf 13745036271623)) (node (lf 1515685) (lf 1134986279256981520) (lf 1515685) (lf 1515685)) (node (lf 114912858267791) (lf 138552290541646) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131109) (lf 891787497708060680) (lf 8121131109) (lf 8121131109))) (node (node (lf 44533509398541) (lf 119859854393368) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213631667) (lf 123152819290136) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785989) (lf 747672311309844488) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664395965) (lf 738671705970737172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1677910037) (lf 14227767331) (lf 1677910037) (lf 1677910037)) (node (lf 12886417590) (lf 7896026214343152943150) (lf 12886417590) (lf 12886417590)) (node (lf 68725987057749) (lf 891802892548751396) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293453) (lf 7305658340891777351716) (lf 3293453) (lf 3293453))) (node (node (lf 221199) (lf 7822122127965194256400) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 138550679928886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 891820484734795844) (lf 7986798663) (lf 7986798663)) (node (lf 3506497) (lf 7231970444888118886438) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 846770192460939306) (lf 90117)) (node (lf 86441664369572614215221262) (lf 9297861653864642740240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 1008906380142968886) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 945863680263340100) (lf 7315742763) (lf 7315742763))) (node (node (lf 1188963496839159812) (lf 3178869) (lf 8117414167024857743410) (lf 1188963496839159812)) (node (lf 32438747488267) (lf 927827290380009496) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532684431) (lf 14228062292) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664576213) (lf 1062924286098276360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 10939727896) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 138546787581976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319253) (lf 828737104602660872) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445872513899808129212) (lf 7305649324896429572116) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2214797321) (lf 14362894422) (lf 2214797321) (lf 2214797321)) (node (lf 67623924883483) (lf 9297978763947629002798) (lf 67623924883483) (lf 67623924883483)) (node (lf 12839366271999406669852) (lf 1062939679261450276) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3457297) (lf 6789167521225479897124) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3359055) (lf 909824986230177840) (lf 1335435)) (node (lf 4362346525) (lf 819734304535265296) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 12483231802) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868458) (lf 945870277333106768) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13624254603) (lf 3383707) (lf 7674692312553558081592) (lf 13624254603)) (node (lf 12684976293) (lf 95665565057048) (lf 12684976293) (lf 12684976293)) (node (lf 15101206673) (lf 16912449656) (lf 15101206673) (lf 15101206673)) (node (lf 8121131065) (lf 8707854069482969071624) (lf 8121131065) (lf 8121131065))) (node (node (lf 5570453523) (lf 1135014318951071772) (lf 5570453523) (lf 5570453523)) (node (lf 3825508373) (lf 7084387479601361141788) (lf 3825508373) (lf 3825508373)) (node (lf 135804116164807) (lf 76972189679628) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105567) (lf 828743699055116308) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 113260637323342) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 864786794020339758) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520860) (lf 1098971775352168490) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522847) (lf 6936777502612443775012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 909830483788398640) (lf 9463472261)) (node (lf 303139) (lf 864770301345923088) (lf 303139) (lf 303139)) (node (lf 14027366537) (lf 119859653066816) (lf 14027366537) (lf 14027366537)) (node (lf 13577380161132323242064) (lf 7231754255613330292744) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10537246859) (lf 878307490117713936) (lf 8707800052675719594040) (lf 10537246859)) (node (lf 1433647) (lf 1008911876090232856) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 8265105231896812109908) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298289549712696230074) (lf 747674507178983436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5704458261) (lf 1008913531129298998) (lf 5704458261) (lf 5704458261)) (node (lf 93694038668630720082395158) (lf 119857237147676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120967193) (lf 860285395295158292) (lf 8120967193) (lf 8120967193)) (node (lf 8658034785) (lf 7231952420594004721684) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280084) (lf 123158389456992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 963865985285799982) (lf 12685107357) (lf 12685107357)) (node (lf 141302345474257) (lf 860290894866645042) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 9002857874867945439268) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 945870276460675120) (lf 4765048839)) (node (lf 12282355879) (lf 9298113855443775946768) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173196812426) (lf 1008911877701107776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 6789140484234552836104) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 100066497314840) (lf 8707854102468317904964) (lf 11745222791)) (node (lf 35737416622097) (lf 963886874261880856) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135158293) (lf 1008926170815397978) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245789) (lf 7674674273965792755724) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838675991) (lf 12885426211) (lf 5838675991) (lf 5838675991)) (node (lf 4362543159) (lf 8265123215508996046876) (lf 4362543159) (lf 4362543159)) (node (lf 8191345281055680184474) (lf 860280998322323492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 9002893894868871446548) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730829) (lf 963849490866044944) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564847) (lf 7822284278442500816950) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1098983324787834936) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 846767993437683750) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 1098971775351783466) (lf 155659)) (node (lf 1564833) (lf 7822203192758487072784) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 105565599039546) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 1098986074036666436) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731907717) (lf 3449251) (lf 8117450195821876772914) (lf 9731907717)) (node (lf 10994736881380117200906) (lf 1008892084880637976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 14362214486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554908754132) (lf 7674647250169005228040) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 114909770817677) (lf 878301993364799516) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825623077) (lf 95667980976156) (lf 3825623077) (lf 3825623077)) (node (lf 134704470204565) (lf 909801897895477256) (lf 134704470204565) (lf 134704470204565)) (node (lf 1056887) (lf 9002749779680795328532) (lf 1056887) (lf 1056887))) (node (node (lf 1946378259) (lf 15033983072) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 8043618181331607306286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890978005) (lf 882796792805621798) (lf 123709890978005) (lf 123709890978005)) (node (lf 3375385) (lf 801730896981262372) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 1098976173398310960) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 102264245534736) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 954865383100809274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16913375466) (lf 990907373118521426) (lf 16913375466) (lf 16913375466))) (node (node (lf 13624369291) (lf 3506559) (lf 9002857885863061717048) (lf 13624369291)) (node (lf 15906349227) (lf 1008906378532012056) (lf 15906349227) (lf 15906349227)) (node (lf 102157552558725185994768402) (lf 954876378753957966) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615707) (lf 7674512144379207122956) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (node (lf 7852236837) (lf 837755300651417628) (lf 7852236837) (lf 7852236837)) (node (lf 1108007568553951382) (lf 882810539720867852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056383) (lf 909808493555744788) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 963886881576763476) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 117659421818926) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 103360468844592) (lf 794719) (lf 794719)) (node (lf 3309861) (lf 8117369123332002562084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3244381) (lf 1062952873400696880) (lf 11074117765)) (node (lf 1351843) (lf 117657408552976) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 138551351017536) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323012656) (lf 8117197971152999383048) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10537246853) (lf 954852740864573456) (lf 9003002001051137835064) (lf 10537246853)) (node (lf 61026049810471) (lf 13825064984) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206032956583854226) (lf 8265123246295321624660) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 70926889558125) (lf 882782497342357516) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 117108525670547) (lf 1135014320695902262) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 138548935098396) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 882810540257738772) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657838145) (lf 8117396136133673811988) (lf 8657838145) (lf 8657838145))) (node (node (lf 86322065875085) (lf 10939727984) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123837) (lf 981880383795314734) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714698912) (lf 936846585403932722) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178801) (lf 8117450188125295378468) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 990907372917112880) (lf 11208351879)) (node (lf 12416508069) (lf 8265123208911926280208) (lf 12416508069) (lf 12416508069)) (node (lf 61028197556239) (lf 1135012667536113728) (lf 61028197556239) (lf 61028197556239)) (node (lf 16309182643) (lf 9002749773083725561864) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 105564055535640) (lf 9003002015344788996178) (lf 1187857)) (node (lf 1369129474381430800) (lf 1135023662652096536) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7852433477) (lf 138546787582064) (lf 7852433477) (lf 7852433477)) (node (lf 141304224719085) (lf 9002893890470824935436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 927847087293972544) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 85769960947740) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 828752495617966116) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 9002947938064399990804) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 1134986279256260624) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241712) (lf 9298023804341949300790) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 133056612024482) (lf 936852082962071612) (lf 133056612024482) (lf 133056612024482)) (node (lf 3506491) (lf 1062940778772693030) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 6936804527508742930474) (lf 1204357)) (node (lf 1826971) (lf 783705507516235792) (lf 1826971) (lf 1826971)) (node (lf 1459221260487139394) (lf 864793390553235514) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846250187) (lf 945864779774967878) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812045835) (lf 3187075) (lf 9002920932959310135346) (lf 1812045835)) (node (lf 12550758539) (lf 819750793317302296) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412305) (lf 14630649946) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 7674674271766769500168) (lf 8121147447) (lf 8121147447))) (node (node (lf 936828446616682632) (lf 10940022812) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094058517) (lf 8264925057125391384604) (lf 4094058517) (lf 4094058517)) (node (lf 1098995421161226388) (lf 1062924286098661384) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007727) (lf 7231871355800711905300) (lf 1007727) (lf 1007727))) (node (node (lf 6107127827) (lf 1335416) (lf 6107127827) (lf 6107127827)) (node (lf 103916399583387) (lf 9297996778346138517550) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 860290894329774122) (lf 121510733455517) (lf 121510733455517)) (node (lf 3440925) (lf 891802890870849572) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 909828284765110320) (lf 2483101701)) (node (lf 10805813393) (lf 837748703044780048) (lf 10805813393) (lf 10805813393)) (node (lf 963883583311200390) (lf 1008908578629353530) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 1099008064269221996) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 89619861536784) (lf 8117450199120411656248) (lf 15944059559947)) (node (lf 15906152589) (lf 963872580610506776) (lf 15906152589) (lf 15906152589)) (node (lf 120410953392339) (lf 963883577471844430) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599019) (lf 6567779557548658819084) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 107214061633582) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966112292) (lf 7896071240443822080028) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8120885333) (lf 945832893937762316) (lf 8120885333) (lf 8120885333)) (node (lf 1958079) (lf 1098959680723877908) (lf 1958079) (lf 1958079))) (node (node (lf 51129237069837) (lf 1135023667417153620) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860061) (lf 11677925422) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 114355585286192) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 7305739405685070168100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 990899676335603760) (lf 13221798021)) (node (lf 1351717) (lf 9664659472) (lf 1351717) (lf 1351717)) (node (lf 12175328519691862294538) (lf 954868681635692608) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 666607514862911496) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 1008913528579162128) (lf 7674755365147364638780) (lf 5301739535)) (node (lf 131403384971431) (lf 15033171992) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 116556286525524) (lf 5704933445) (lf 5704933445)) (node (lf 68727329235005) (lf 1062926485121531916) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 116558702747794) (lf 927843788759089210) (lf 116558702747794) (lf 116558702747794)) (node (lf 100617327796375) (lf 927827292662120476) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 936830092729516052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304157438144) (lf 7305757411287486660628) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 121508719730843) (lf 702640708586242064) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564735) (lf 95665565597742) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 882810542673657912) (lf 843877) (lf 843877)) (node (lf 3375413) (lf 8117504231320823922724) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1098999263142838320) (lf 13356032135)) (node (lf 1515687) (lf 1008885489422041104) (lf 1515687) (lf 1515687)) (node (lf 131405666967755) (lf 123159127523406) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389566579) (lf 828737101985349640) (lf 8389566579) (lf 8389566579))) (node (node (lf 18143082815497) (lf 116561319460888) (lf 18143082815497) (lf 18143082815497)) (node (lf 3959873587) (lf 1135024762163740696) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 860268901815189512) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224653501) (lf 9003001976861882023948) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429905047) (lf 105564055994432) (lf 14429905047) (lf 14429905047)) (node (lf 8120639513) (lf 7084369475098456277038) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 882810541331480612) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178765) (lf 9003074038853966594068) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 7084252365015470014480) (lf 270351) (lf 270351)) (node (lf 106115557171361) (lf 123157516910646) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564549) (lf 1062952873400983612) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 6936804525309719674918) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 828760191729549360) (lf 1204359)) (node (lf 8191210140627507527822) (lf 100065222246416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 117660227125306) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 936859779543466058) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3416479) (lf 9003074055346641010738) (lf 5033517067)) (node (lf 129205167055019) (lf 954858784151683096) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513262256791076880) (lf 15033368672) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880247) (lf 9002893888271801679880) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 7852154901) (lf 100066027552796) (lf 7852154901) (lf 7852154901)) (node (lf 5839151175) (lf 666609717040283660) (lf 5839151175) (lf 5839151175)) (node (lf 115457138689183988937637950) (lf 6789167512429386874900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 16913031292) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 7896071250339426730030) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 936842187357421610) (lf 139103322218653) (lf 139103322218653)) (node (lf 3408159) (lf 990882084149395492) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 1062950674377408560) (lf 4630618117)) (node (lf 15100813457) (lf 7822284257551779889168) (lf 15100813457) (lf 15100813457)) (node (lf 1712327) (lf 1135009369001230394) (lf 1712327) (lf 1712327)) (node (lf 16040714415) (lf 630578717843881992) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206980094170578948) (lf 878297594512916496) (lf 7674755362948341383224) (lf 1206980094170578948)) (node (lf 129753781928076) (lf 927847081589604376) (lf 129753781928076) (lf 129753781928076)) (node (lf 120410819158163) (lf 1008919574282502222) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315707) (lf 7674584201973245181964) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496403) (lf 927841589735833654) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796967) (lf 9298023790048298139676) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885273) (lf 1098955282677751820) (lf 8120885273) (lf 8120885273)) (node (lf 8658067569) (lf 7305712375291212873748) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 117660831383638) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 8265096203806836424750) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 134153237332016) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 9002839860469435924516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1062958370958917680) (lf 1543577607)) (node (lf 30239724199943) (lf 7896161305839299887120) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314768011) (lf 963875880890449984) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 107212048367632) (lf 8707800059272789360708) (lf 11745239183)) (node (lf 1071961176664260774) (lf 963883575726948376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 1008923972329013334) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658288700) (lf 8117369110137863028748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 102265521045562) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 954848890963263516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 990873288258060308) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 8707709960891962720276) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 864770297587499024) (lf 121506840682637) (lf 121506840682637)) (node (lf 516143) (lf 102266795671606) (lf 516143) (lf 516143)) (node (lf 942183) (lf 936849883938816056) (lf 942183) (lf 942183)) (node (lf 3359031) (lf 9003001990056021557284) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 7674674294856513683506) (lf 9739988966106397196292)) (node (lf 1351817) (lf 1134986279257047056) (lf 1351817) (lf 1351817)) (node (lf 131405666967695) (lf 117661971955796) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131093) (lf 909801896485978120) (lf 8121131093) (lf 8121131093))) (node (node (lf 26940249612297) (lf 123156241842200) (lf 26940249612297) (lf 26940249612297)) (node (lf 133602945163411) (lf 123153356161048) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206611) (lf 105012487651336) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104127525053) (lf 6567779561946705330196) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1677910025) (lf 14228414548) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 8043600166933097791534) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 936838888822538276) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326221) (lf 7674593222366639472676) (lf 3326221) (lf 3326221))) (node (node (lf 778267) (lf 8043483056850111528976) (lf 778267) (lf 778267)) (node (lf 9445602264933595545760) (lf 8265096208204882935862) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798631) (lf 909834889686761540) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 7674737338654227218470) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 882798990016774186) (lf 155653)) (node (lf 1319067) (lf 6715398548333900709904) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 9298167919530025418806) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 990899676537126980) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731907719) (lf 3252619) (lf 9002857882564526833714) (lf 9731907719)) (node (lf 58827831894059) (lf 954848888546885656) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297862) (lf 138552693194836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138554908754132) (lf 1098953083654111240) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 114908697059469) (lf 13087211544) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376418857106) (lf 6715398554930970476572) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206597) (lf 882810539452432392) (lf 134705007206597) (lf 134705007206597)) (node (lf 9335178535360133824700) (lf 7674584206371291693076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825410057) (lf 14631067738) (lf 3825410057) (lf 3825410057)) (node (lf 94902964506261946789871642) (lf 7084387489496965791790) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 105181121531399715726983196) (lf 1098983323445657636) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3490065) (lf 7453250307880231714852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3408207) (lf 936846584397054000) (lf 1597579)) (node (lf 6509830173) (lf 819734305072136208) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 138550948364346) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 990906273606893648) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11476787339) (lf 3408255) (lf 7748479288848530505784) (lf 11476787339)) (node (lf 11476967565) (lf 1135002771930857496) (lf 11476967565) (lf 11476967565)) (node (lf 123159329751184) (lf 8043735292514105196622) (lf 123159329751184) (lf 123159329751184)) (node (lf 13872528070710259515448) (lf 6051198665889813790732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 10134659219) (lf 10134659219)) (node (lf 7852204069) (lf 102265050841116) (lf 7852204069) (lf 7852204069)) (node (lf 118211661586583) (lf 860285394758287372) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105535) (lf 846758097833033748) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 113262784872526) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 9298023799943902789678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 105015306240048) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178789) (lf 7231925407792333471780) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 936852081955274800) (lf 10000343173)) (node (lf 319523) (lf 9298023783451228373008) (lf 319523) (lf 319523)) (node (lf 1613961) (lf 123158187999296) (lf 1613961) (lf 1613961)) (node (lf 13577380161132323242032) (lf 7305541231908302716936) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 86321394720901) (lf 10939924496) (lf 9002947957855609290808) (lf 86321394720901)) (node (lf 26941189349415) (lf 105560632983576) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056162730178) (lf 963886876006727764) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2072701) (lf 801717702841729036) (lf 2072701) (lf 2072701))) (node (node (lf 1946329093) (lf 100066497790006) (lf 1946329093) (lf 1946329093)) (node (lf 93696104730989123407855654) (lf 123155772080156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248956272724) (lf 860288693830090772) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8658034753) (lf 7453313349478921994260) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 123156242038880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 963865985822670894) (lf 16980091067) (lf 16980091067)) (node (lf 123709890896033) (lf 882810542271004722) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408175) (lf 7305793448880598712356) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 990906273405468720) (lf 9597689991)) (node (lf 11745419399) (lf 8265105194513416765456) (lf 11745419399) (lf 11745419399)) (node (lf 8634058124478159274122) (lf 9298167925027583557696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 7231862342004387381256) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 107214597963800) (lf 9003002007648207601732) (lf 13892706439)) (node (lf 62126769446959) (lf 1008922871206674456) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820741) (lf 123153356292192) (lf 6241820741) (lf 6241820741)) (node (lf 139105067245757) (lf 9002839847275296391180) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691175955) (lf 12886237248) (lf 3691175955) (lf 3691175955)) (node (lf 3825655833) (lf 1008892085954936860) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675162) (lf 90164181729316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 9002902902068126203924) (lf 3318163) (lf 3318163))) (node (node (lf 6936696433977169445004) (lf 1008885487810838544) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 882810542942093372) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 882796790993518630) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 6936777505910978658346) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 7895990169053459496976) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 7600923351756606799930) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1098986069003329604) (lf 15906726059) (lf 15906726059))) (node (node (lf 1122437) (lf 3473785) (lf 8707746006181656166450) (lf 1122437)) (node (lf 12550791339) (lf 85769423388696) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 14362280022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16913440980) (lf 9002812823478508863496) (lf 16913440980) (lf 16913440980))) (node (node (lf 114909770817673) (lf 837759151358033948) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825623061) (lf 7600842270470639566876) (lf 3825623061) (lf 3825623061)) (node (lf 1098999269653364932) (lf 936823495659749384) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056879) (lf 747678905225494548) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 1335408) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 8264979110216524578862) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 105014769352746) (lf 139103322218715) (lf 139103322218715)) (node (lf 3424537) (lf 828752495148138532) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3211601) (lf 846777889042399280) (lf 1089541)) (node (lf 4362346513) (lf 7822257235954015617040) (lf 4362346513) (lf 4362346513)) (node (lf 14430101703) (lf 9298113878533520130106) (lf 14430101703) (lf 14430101703)) (node (lf 1957999) (lf 1062964968028889170) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3539327) (lf 7305793459875714990136) (lf 13624500363)) (node (lf 15906201741) (lf 100063074762776) (lf 15906201741) (lf 15906201741)) (node (lf 102158438002440724053245970) (lf 9298113889528636407886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 9002677717688710758412) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 12013723795) (lf 12013723795)) (node (lf 7852236821) (lf 9297996768450533867548) (lf 7852236821) (lf 7852236821)) (node (lf 1108007568553853078) (lf 882782499154460684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023663) (lf 936830091722620948) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 1008922875703066708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 119858445107246) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 107764957872176) (lf 778331) (lf 778331)) (node (lf 3326245) (lf 9002812838871671652388) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 1098981670956531760) (lf 13221601413)) (node (lf 1368227) (lf 119856431841296) (lf 1368227) (lf 1368227)) (node (lf 12175328519692063694914) (lf 7896134310629814681664) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132188794928) (lf 8707493781512778776584) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 702640716170477700) (lf 963859940119330832) (lf 9003074058645175894072) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 14227767320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 1008922872280514644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889492573) (lf 891789696731316236) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 117108525670533) (lf 864793393975787578) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 7822347314543632957468) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978123) (lf 882786897200971796) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050849) (lf 8707691946493453205524) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386186389) (lf 13087211632) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 1008901981559586862) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564941984) (lf 990896933328093234) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211569) (lf 8707745998485074772004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 1062964968028782640) (lf 13355835527)) (node (lf 11208532105) (lf 981863891120898064) (lf 11208532105) (lf 11208532105)) (node (lf 100949364644900102929465358) (lf 116562057658446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 747672308155727880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 1335320) (lf 9003074078436385194076) (lf 9346855575561)) (node (lf 1369155862660497424) (lf 1008923970718318616) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5704818709) (lf 12818571312) (lf 5704818709) (lf 5704818709)) (node (lf 141304224719069) (lf 8117504218126684389388) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 1008911880586788928) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136281) (lf 1134992876326748188) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817045) (lf 860288694903832612) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227913) (lf 8117513229723985657876) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 6420169578360718196752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 116560447045686) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 990896933999181884) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 1098969576328527910) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7231952432688632627242) (lf 1335429)) (node (lf 1237135) (lf 783705508053106704) (lf 1237135) (lf 1237135)) (node (lf 1459212463387459588) (lf 864793391090106426) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846250155) (lf 990900776048754758) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3219847) (lf 9002947954557074407474) (lf 2885787659)) (node (lf 15772115115) (lf 837765192095219736) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434513) (lf 14630715482) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 9002839845076273135624) (lf 7986798647) (lf 7986798647))) (node (node (lf 936836693155233932) (lf 13087506460) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7852236851) (lf 783712104586002460) (lf 7852236851) (lf 7852236851)) (node (lf 9003002017000365523092) (lf 1098983321566609416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007711) (lf 9002758786880050085908) (lf 1007711) (lf 1007711))) (node (node (lf 3959644171) (lf 983107) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393259) (lf 105564793733166) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 882810541734133802) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490077) (lf 909817289648767012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 936849882931986480) (lf 4630585349)) (node (lf 12953329821) (lf 837748703581650960) (lf 12953329821) (lf 12953329821)) (node (lf 14027382981) (lf 9298167921729048674362) (lf 14027382981) (lf 14027382981)) (node (lf 7449731119) (lf 1099008059235991647) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 107212047581200) (lf 8707746009480191049784) (lf 15944059559941)) (node (lf 15906349197) (lf 1008908577555300376) (lf 15906349197) (lf 15906349197)) (node (lf 133605092925651) (lf 963883578008715342) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599003) (lf 6789140486433576091660) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 878304194132918326) (lf 14161436819) (lf 14161436819)) (node (lf 11363716799950966112276) (lf 8265006121918684200988) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5839167513) (lf 990868890211549196) (lf 5839167513) (lf 5839167513)) (node (lf 9445859000902036996286) (lf 6789203541226405904404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143888187405) (lf 1008923975214694486) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575901) (lf 138550143057966) (lf 4362575901) (lf 4362575901)) (node (lf 1827035) (lf 120959097602096) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 7674674287159932289060) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 1062957271447273520) (lf 7231862348606289805445)) (node (lf 1315106069256880132) (lf 138548129792016) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 954868682172563520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896979) (lf 6567707497755597504520) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301985295) (lf 89619862257680) (lf 9002947960054632546364) (lf 5301985295)) (node (lf 131403384971407) (lf 917528) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852433491) (lf 1135023662652325972) (lf 7852433491) (lf 7852433491)) (node (lf 68726792364093) (lf 1098955282677366796) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 116558232961156) (lf 954870335869190202) (lf 116558232961156) (lf 116558232961156)) (node (lf 135801968418983) (lf 927827293198991388) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 945860935041040404) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 7674692292762348781588) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 783705503086870544) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 1135002771931398190) (lf 532543) (lf 532543)) (node (lf 876645) (lf 882806688410271800) (lf 876645) (lf 876645)) (node (lf 3391797) (lf 9002947946860493013028) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 1099008059235991600) (lf 7305658333200028598407)) (node (lf 1368201) (lf 9298167898639304491024) (lf 1368201) (lf 1368201)) (node (lf 114912858300559) (lf 13825343566) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 846751500763267080) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 117658683621400) (lf 26939175837705) (lf 26939175837705)) (node (lf 3959840787) (lf 1008926169741606936) (lf 3959840787) (lf 3959840787)) (node (lf 64327672045589) (lf 666607518017028104) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664527069) (lf 6125057704176870785044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 963870385950048390) (lf 13825761358) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023577) (lf 100067235512366) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 882795693293994020) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195149) (lf 747687701318516772) (lf 3195149) (lf 3195149))) (node (node (lf 778273) (lf 85771570872336) (lf 778273) (lf 778273)) (node (lf 141300197728441) (lf 12214730806) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 1098983325056270396) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 7674674288259443916838) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 846774590507466800) (lf 1335431)) (node (lf 1318945) (lf 7822239221555506102288) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 119859250413626) (lf 14295801989) (lf 14295801989)) (node (lf 68727060930667) (lf 945866978798223434) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 3506557) (lf 7231970454783723536440) (lf 9597722763)) (node (lf 129204361715851) (lf 963865983540641816) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101206735) (lf 138553498501216) (lf 15101206735) (lf 15101206735)) (node (lf 16577650871) (lf 8117504215927661133832) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 1008895937198424092) (lf 1543675923) (lf 1543675923)) (node (lf 4094107685) (lf 8264961085922410414108) (lf 4094107685) (lf 4094107685)) (node (lf 7986667603) (lf 860277698176778252) (lf 7986667603) (lf 7986667603)) (node (lf 2105595) (lf 6936741465019331723284) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 981897979403911246) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 8043645202929371578414) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053717661) (lf 945849386612178986) (lf 139103053717661) (lf 139103053717661)) (node (lf 3440927) (lf 1062939679261065252) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 1098979471933243440) (lf 2483200005)) (node (lf 15101075617) (lf 7896071233846752313360) (lf 15101075617) (lf 15101075617)) (node (lf 14027382921) (lf 113262583201856) (lf 14027382921) (lf 14027382921)) (node (lf 131407344681134) (lf 6567671468958578475016) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1206980094371930116) (lf 819744752043212816) (lf 9002920936257845018680) (lf 1206980094371930116)) (node (lf 129754989936780) (lf 954868679756480536) (lf 129754989936780) (lf 129754989936780)) (node (lf 133604958691475) (lf 9298167932724164952142) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846250203) (lf 7748371178268217606156) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946329107) (lf 954870335600754742) (lf 1946329107) (lf 1946329107)) (node (lf 30239992635415) (lf 113260167282716) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967253) (lf 860277698713649172) (lf 8120967253) (lf 8120967253)) (node (lf 8658067553) (lf 7674647256766074994708) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 119859854639194) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559227) (lf 954858786031042606) (lf 12953559227) (lf 12953559227)) (node (lf 6510321745) (lf 134148203995184) (lf 6510321745) (lf 6510321745)) (node (lf 3244331) (lf 7231970443788607258660) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1098987168514752560) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 8265096187314162008080) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173398212802) (lf 963875881427320896) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 9002677715489687502856) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 1134996725959720976) (lf 9002947964452679057476) (lf 13892722831)) (node (lf 1071961176664260750) (lf 1008919572671741976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 9298167937122211463254) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672121417788) (lf 9002812825677532119052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910035) (lf 102265521111098) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 9298113862040845713436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 1062954525352886292) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227907) (lf 9002857866071852417044) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 9663873040) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 837769594302578742) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 990896933730746424) (lf 942187) (lf 942187)) (node (lf 3408183) (lf 9003074047650059616292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188959098322862084) (lf 3482023) (lf 9002839868166017318962) (lf 1188959098322862084)) (node (lf 1515657) (lf 783712100156669976) (lf 1515657) (lf 1515657)) (node (lf 131405532717255) (lf 119860995244116) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329300565) (lf 936823494652854280) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 44533509398537) (lf 123158389325848) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213598867) (lf 1135030259721961496) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330785941) (lf 74773166424072) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445872513900345131228) (lf 6789140490831622602772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759285257) (lf 14227767363) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 8264961095818015064110) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 990896932388569124) (lf 68725987057693) (lf 68725987057693)) (node (lf 3375377) (lf 8117315080136474017828) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 8264843985735028801552) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 954863184614424630) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 909834883244310596) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 8117504232420335550502) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 936842186350526506) (lf 90119)) (node (lf 1319063) (lf 6862972500923845558288) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 100063612108854) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 1062957277017636932) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907719) (lf 3375481) (lf 7305793456577180106802) (lf 9731907719)) (node (lf 10994736881380318601250) (lf 963856087935844376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8191291231262545068174) (lf 119861129461846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16913441010) (lf 6789203534629336137736) (lf 16913441010) (lf 16913441010))) (node (node (lf 114908697059465) (lf 138549404860440) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 6862972507520915324956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 882780300131205128) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445872510601273245884) (lf 7748371182666264117268) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 84626873552489231146975240) (lf 14631329882) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665770) (lf 102266258800686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492372788973043740) (lf 1098968476817285156) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3522833) (lf 8117333094534983532580) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3457359) (lf 990889780730806320) (lf 1335443)) (node (lf 2214797329) (lf 9297978747454954586128) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 8265069188806141919290) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441600868452) (lf 1062963868517261392) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624270987) (lf 3441023) (lf 8117414170323392626744) (lf 13624270987)) (node (lf 15906201765) (lf 864791188308672536) (lf 15906201765) (lf 15906201765)) (node (lf 1728595) (lf 8265096221399022469198) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 666609713886167052) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 878307492130979886) (lf 10403094675) (lf 10403094675)) (node (lf 7852204053) (lf 8264979100320919928860) (lf 7852204053) (lf 7852204053)) (node (lf 1108007568553951430) (lf 860288693293219852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 882786895388868628) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 1135020366734786638) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 113261375242286) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471708) (lf 105015708942384) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195173) (lf 7305712384087305895972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 945859281344233520) (lf 13221568645)) (node (lf 352291) (lf 113259361976336) (lf 352291) (lf 352291)) (node (lf 1712265) (lf 12885819456) (lf 1712265) (lf 1712265)) (node (lf 13577312605488510795824) (lf 7674476113383164837896) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731940485) (lf 13087408144) (lf 8117513249515194957880) (lf 9731940485)) (node (lf 26941189316623) (lf 105561169854488) (lf 26941189316623) (lf 26941189316623)) (node (lf 8043744303020015894674) (lf 963886876543598676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727732019293) (lf 828739301008605196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5704491029) (lf 107214598438966) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 10469900316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054145634328) (lf 828743701672427540) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8657969249) (lf 7674674278363839266836) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663780156267462668) (lf 123158389522528) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021021) (lf 9298122879135705120814) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345375905) (lf 882803389875388466) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440943) (lf 7674728330355460833316) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 1062963868517138480) (lf 10134560903)) (node (lf 12282290311) (lf 963849492611383312) (lf 12282290311) (lf 12282290311)) (node (lf 1695823) (lf 105561170247744) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 7453223270889304653832) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 102265520603160) (lf 9003074065242245660740) (lf 13892968591)) (node (lf 62125695688721) (lf 116555749425176) (lf 62125695688721) (lf 62125695688721)) (node (lf 7852499029) (lf 1135030259722092640) (lf 7852499029) (lf 7852499029)) (node (lf 139105067180253) (lf 7674692288364302270476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691175943) (lf 12885450816) (lf 3691175943) (lf 3691175943)) (node (lf 8120639543) (lf 1008892086491807772) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 105014366699556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 9002920916466635718676) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 79172353589264) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222010417) (lf 864791191529979958) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990851) (lf 882808887433527356) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 891803990382477350) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 7674647268860702900266) (lf 1106053)) (node (lf 1269903) (lf 8043564121643404345360) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 7822284280641524072506) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 909835982755938374) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187977) (lf 3506553) (lf 9002893911361545863218) (lf 1187977)) (node (lf 11745452171) (lf 85769960259608) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 138552827412566) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 6936804508817045258248) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 878304192388087836) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204083) (lf 7822203199355556839452) (lf 7852204083) (lf 7852204083)) (node (lf 990909030104334484) (lf 945830694914506760) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1056863) (lf 6789149498030877360148) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 1597552) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 837765195719196718) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977949) (lf 860285396771553322) (lf 123709890977949) (lf 123709890977949)) (node (lf 3375389) (lf 846766893926055972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3244369) (lf 882806686598234160) (lf 872488965)) (node (lf 6509830161) (lf 8043618164838932889616) (lf 6509830161) (lf 6509830161)) (node (lf 13893165191) (lf 981886980865081402) (lf 13893165191) (lf 13893165191)) (node (lf 7584211047) (lf 1098993770618060882) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 113260637044803) (lf 7674728341350577111096) (lf 7453250302387237781643)) (node (lf 12684927117) (lf 100063611633688) (lf 12684927117) (lf 12684927117)) (node (lf 102158438020455122562727954) (lf 8043744299713359953998) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 6125057699778824273932) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 95668451278894) (lf 14161207443) (lf 14161207443)) (node (lf 7852040213) (lf 105563585773596) (lf 7852040213) (lf 7852040213)) (node (lf 9076798001593970114710) (lf 891789698409218060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023615) (lf 990873288056373268) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 1008922877850550356) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 123156980039726) (lf 4094124061) (lf 4094124061)) (node (lf 778327) (lf 107758515421232) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 6936804524210208047140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3342685) (lf 936856480001851440) (lf 11074183301)) (node (lf 1400995) (lf 123154966773776) (lf 1400995) (lf 1400995)) (node (lf 12175256455500754599946) (lf 7896161332227578953792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 9002641686692668473352) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 981874338628845584) (lf 7674728343549600366652) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 14362001432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 1008922872817385556) (lf 1744981) (lf 1744981)) (node (lf 68727329366109) (lf 936825693676109836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85771907383428) (lf 12483584058) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669491) (lf 8043708243428550230044) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 891794096455729172) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050817) (lf 9002839851673342902292) (lf 17249050817) (lf 17249050817))) (node (node (lf 103914386186381) (lf 138551552344176) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 1008901982096457774) (lf 16980091037) (lf 16980091037)) (node (lf 9445746397716005126304) (lf 860290895269298232) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244337) (lf 9002893903664964468772) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 1098993765584617520) (lf 11208417415)) (node (lf 1368229) (lf 9298140877041540218896) (lf 1368229) (lf 1368229)) (node (lf 100949364644900102929432590) (lf 117661569302606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 765686706665242632) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 1597464) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369155863667154960) (lf 117655261069336) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 7852433429) (lf 860264503768612872) (lf 7852433429) (lf 7852433429)) (node (lf 141304224719037) (lf 8707800028486463782924) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159239) (lf 105564055928896) (lf 12282159239) (lf 12282159239)) (node (lf 4362543129) (lf 1134992876326813724) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057755) (lf 828752497765449764) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293449) (lf 9002956945263654748180) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 6715317483540607893520) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288176160) (lf 117659958689846) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693637) (lf 990895278490615868) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 6936777503711955402790) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 7674674290458467172394) (lf 1597573)) (node (lf 1564823) (lf 9297942718657935556624) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 9298023806540972556346) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 1062958370959122502) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3375485) (lf 9002956961756329164850) (lf 5033271307)) (node (lf 15771984011) (lf 864786790262095896) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192721) (lf 138553095848026) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 7231970428395444469768) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155233928) (lf 927831143905607708) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3422855189) (lf 783712105122873372) (lf 3422855189) (lf 3422855189)) (node (lf 1098999269653250196) (lf 1098953083654496264) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 974943) (lf 765693303735009300) (lf 974943) (lf 974943))) (node (node (lf 6107127819) (lf 1597560) (lf 6107127819) (lf 6107127819)) (node (lf 138001394393243) (lf 7600923345159537033262) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 882798991828877354) (lf 139103322218709) (lf 139103322218709)) (node (lf 3522845) (lf 936838887815643172) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 945857082320945200) (lf 1409392645)) (node (lf 15100813469) (lf 9297996761853464100880) (lf 15100813469) (lf 15100813469)) (node (lf 1630405) (lf 102262635364410) (lf 1630405) (lf 1630405)) (node (lf 16040943823) (lf 5460866824533992112136) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206973497100812292) (lf 734172510832263184) (lf 9002893914660080746552) (lf 1206973497100812292)) (node (lf 103365502861452) (lf 102262098051096) (lf 103365502861452) (lf 103365502861452)) (node (lf 118211795902611) (lf 9298122896727891165262) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980598971) (lf 7305649320498383061004) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950965997588) (lf 864776897878818844) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 8120967255) (lf 1062926485121916940) (lf 8120967255) (lf 8120967255)) (node (lf 2105473) (lf 6936777493816350752788) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 1008923977362178134) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389140541) (lf 927837188803641390) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 120952655151152) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 8117396144929766834212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1098986069003108400) (lf 1105927)) (node (lf 1351813) (lf 927820696129224720) (lf 1351813) (lf 1351813)) (node (lf 129207314800843) (lf 9298113881832055013440) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 6789068426640514777096) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956875) (lf 107212048302096) (lf 9003002003250161090620) (lf 9731956875)) (node (lf 131403384938639) (lf 983064) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933397) (lf 8265123247394833252438) (lf 5704933397) (lf 5704933397)) (node (lf 114852675792889672658419804) (lf 6789203536828359393292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 954848892909928580) (lf 1008908582051905594) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 7896161312436369653788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 945837291984273428) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 7748479269057321205780) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638229) (lf 819734300642705424) (lf 103914654638229) (lf 103914654638229)) (node (lf 516155) (lf 1135002771931463726) (lf 516155) (lf 516155)) (node (lf 942181) (lf 891817741928415288) (lf 942181) (lf 942181)) (node (lf 3424565) (lf 8117513238520078680100) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3408241) (lf 6936804531906789441586) (lf 1122313)) (node (lf 12416491657) (lf 79172891181072) (lf 12416491657) (lf 12416491657)) (node (lf 131405666967751) (lf 13825409102) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389599349) (lf 882780298319101960) (lf 8389599349) (lf 8389599349))) (node (node (lf 44531361882121) (lf 117660831105048) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 1135026961187029016) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 860277697908342792) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664527037) (lf 6272631656766815633428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13745439023113) (lf 13826023502) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 7822239238048180518958) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 891817740586237988) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 7231871364596804927524) (lf 3244301) (lf 3244301))) (node (node (lf 221207) (lf 7600761199080276983824) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 12214796342) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6778560549) (lf 891820491177246788) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 9002839861568947552294) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 882803388063301680) (lf 1597575)) (node (lf 2214830105) (lf 8043600150440423374864) (lf 2214830105) (lf 2214830105)) (node (lf 116561454579844) (lf 123157785346106) (lf 116561454579844) (lf 116561454579844)) (node (lf 68727060930661) (lf 990902975072010314) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3539325) (lf 7305757431078695960632) (lf 10403029131)) (node (lf 129205167022219) (lf 1008901980485435416) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027448465) (lf 983152) (lf 14027448465) (lf 14027448465)) (node (lf 135805928128694) (lf 8707800026287440527368) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 3422724115) (lf 1008913529384468508) (lf 3422724115) (lf 3422724115)) (node (lf 4094107669) (lf 819740901605031964) (lf 4094107669) (lf 4094107669)) (node (lf 7986667591) (lf 738667311078342668) (lf 7986667591) (lf 7986667591)) (node (lf 2105591) (lf 9002776801278559600660) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 1008919577168183374) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 8265006131814288850990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520916) (lf 1062942977796333610) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3473695) (lf 1098968476816900132) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 882808885621522480) (lf 4630683653)) (node (lf 1008911880453062800) (lf 8265006115321614434320) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630345) (lf 116561118134336) (lf 1630345) (lf 1630345)) (node (lf 62129856946225) (lf 6789032397843495747592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86321394720907) (lf 837759150552727568) (lf 7748569360841078079544) (lf 86321394720907)) (node (lf 1062952877562298508) (lf 963875879145439256) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 133605361377491) (lf 113257751642190) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250171) (lf 8117306059743079727116) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946361877) (lf 963870386754863158) (lf 1946361877) (lf 1946361877)) (node (lf 65424633258023) (lf 116558702215196) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510256153) (lf 105013292957716) (lf 6510256153) (lf 6510256153)) (node (lf 8658067521) (lf 9002812830075578630164) (lf 8658067521) (lf 8658067521))) (node (node (lf 85835946946058649289785356) (lf 1135026965952036954) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 954858786567913518) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510223393) (lf 860288695843356722) (lf 6510223393) (lf 6510223393)) (node (lf 3309867) (lf 7674692301558441803812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 936859778536783920) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 954842293356625936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 981890279399964736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 738665108900970504) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 107212852920344) (lf 8117513256112264724548) (lf 11745222795)) (node (lf 1071961176664227982) (lf 113257214492696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 117655798153302) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792886373586534460) (lf 6936804511016068513804) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1677910023) (lf 107214866939962) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 8043744272225569259548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1062930883168428052) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 7748515297854340235284) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 927820693310210064) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564859) (lf 9297996782744185028662) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 1062954527768805432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 801731996492890150) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188963496369373188) (lf 3506545) (lf 7231970451485188653106) (lf 1188963496369373188)) (node (lf 101166211170440) (lf 864776894657298456) (lf 101166211170440) (lf 101166211170440)) (node (lf 113813078204559) (lf 123159530176596) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566549) (lf 945830694041813000) (lf 8389566549) (lf 8389566549))) (node (node (lf 82209907429036952849072140) (lf 10939662360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 837769598262853778) (lf 8053981208) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470319301) (lf 860285394489851912) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445872513900345131196) (lf 6936714443421567451156) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1677893641) (lf 14228676692) (lf 1677893641) (lf 1677893641)) (node (lf 32439015923739) (lf 819750797209681966) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718556701) (lf 990882084351082532) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408145) (lf 765702099828031524) (lf 3408145) (lf 3408145))) (node (node (lf 778263) (lf 702640714223419408) (lf 778263) (lf 778263)) (node (lf 1153027620231119008) (lf 8265123229802647207990) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 936856481008582724) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 8707854085975643488294) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p35755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac0ab479b8f36080a3efc88b0fbd485e0cf81e4a42b08d41fe521383520562908c0730865038e07180df005510662008418a41f165c2e6520d9e5e41240db8ed092e3069c4b8520b89aa13bc2758f5e8993103c264520984460eac903c18d0385481627190dea407089442f81c30f2f1ff43cb52018d6e0e7a783cf071f923c0426e8fca95db150429e853315d947fe42b8889911622228fec0c903d947ee7b184d721c147e67b890e509c243aa8fbc71f0e4e1bf2264c66b099147d620784090a2547ce0ce80c303c947c682b8f3309c241ba264c13509910e861ef83a08f831fbc3e051ef80a6107a8f6c12b099547ae39086070e0547a6146839ea3cf0b9c5d14fd7881e04ac2644f098d6e0e82783cfd71e0e13647844fd789e613847eb51e598922d241d58c2287f71d3c1fd512b881e13223b7c8510edd1f0e82e906108d241a23b3d12b0f85195e06882ce8bf717ec32b833f0bbe09843b3886487470f7c1d151e387be1adc1d151e18e7219dc36d51df8466032408a42df87c60b7a8eec3dd046a0fda8ead1d523ad476e16d91d98c7217aa20ac4010829475e123809505150ffe3a883fea3ab44a43b951d3a3a639cc07b8ec6a3a703e407e8e3ea3a33c8c0bf8e72a39f013c0a751cd8e761b6a893c4050c0a449c8e351cb8076106a8e4c3df0cba19841cf51c7848e026c145441b8bde106a3dcc5ef0c061004123809500760a2c3dc841a900f2144403478990a21e228e2c1470385470e1ee8751047a0fea8e0c74f0e0546fe24b87470c6646f642c91bb90fa21ec32551b98ea246de11e83fca36b18cc1ed82e701a20b3243bc899113621da8d9c3cd23631d3c1fe51af8e7e0fb28d6c5ab0e8e125c2e051ab84720ff2383c0c901861c1c035802aa35310042f78416a2a302548a851a78bda1b4431251a5a2521e928d1c23b230d17463a885d0a1d306140bf8f428233026c14441138232082408950e782fe3c9a2e8c5b3047a17427e6cfcd0bea17c48734fcd9f9a17b47e750dba346436c2f990e8a34717b42f790dca34304d4266434787b20d1a8cfc76b10013ba601a802f1dd145b61ea916ca33b00d420b519b881601b40738432a33300ac88a82fb06b5465e051845ea32b16dc88b802b0336086a8c9c4970922291a8c8c8a30f85463e42a918d91361e428c5c64b2256208a358c6b30d6217aa8c4c239230f036c08b51858c1e18f28c1c0a308c146061ee83fea2ff102c11c811700da0374219517d847204628bdc18f0aa545e60518462a2ef1ae425c8564a2eb16ac118916d0b8245ce3fc885b90ba216a8b8c239022d45be1e586fea2db08c41f8516b8d5e06641c451698b6616642e651678cd604d4181516581b6458e11c810e83df196c34441ed83da08140f751618bfa018c214515f848601f43d3876b912a1daa8aec049029d456e0949156a2b308ec3a884a32271455e02481dd029d455643587a8a2a71b3c3125151805e03dc05b514f8eae1ffa8a6c4170c4a4526401886b910a21aa3dcd1490f71452e34e817306b5205e40b914991261ffa8a3c5f3007e13dc20d51458cd21b0418251438d3a05cc29551418202226444d877ea27f02ec89ec81711261dca89dc209040e0b7c396835c82b31ad42b2415382b2004c0a951398b661742899c0a30c1611842dc848b0e421ca4380862a8c4f103489946238c4e17543115137a212053a89ac6010c4944ce30b80ad08c144c635f839ea25f17ac31e865d0e694426093812504350b761f182dca20316e431d848c8e0f072c0ea80c30436049488047058e0a1c743835101849a033401581cb03aa44023dbc251221112262dc84888ecf1d9c3db481390a2204a891d1230f7144b638d864b114244ae45188749017224c40b47578eae202a40fc409103d44a644987b890731d6c40c480d8c0644a23b0c76110711d6e3ad880ca253219c312512788a244963b287bea247224c4335121886e416288fc6250c42447639d864a8f6322543d8481f8a16107a16cc3e305b11d963b2881ea2371ec444a87ba8f5f224c3d747bd910a1ef288cc8590f0721f43c1511782da05c4015511582de05ac01551138b6a037406c802b097615942b1861308c10ff61ee83fca2231ad40d08564a21f03441718100a21b1f94451889687df0f541f74be982520c0a042c085011600aa557caaf154f2fa41b98367154d2fa65578be906ca2b1a557c37106c60dbc5574af18a7e14f42988af0a217134427290b0a21304a43308302a20f081c10681eaa20b2b5c64d8539191924c6498910520f60c54862510586420c2484a4931a102428c18790d484ab082410781ea8487090c12a48c3926244144618fc3061642124b8c7250e3a0a4c1d14931a2120c84184831d1f59249e8838321063a3e7a46bc7250e3a067c1d048c3861e0c947d148bb917625c446182e7124d22ee45d893105c6235a882d1052213442418a832b1f4144267dd831120f9281e17282e9140d441e7c6832b207944167d79077063242aa45dc2e505d222ea391c7250e46440e035910180de086a50ac2e505d2285287fc26b058143f6391871d0356159287dc04d083d43e60248156a1ef134c2728f6ca1eb10042768414a1e743cc87a802f00663a9287ad0f31ca200e471b50f3806200dc01e8e38a1e317a42f38089011a00aa877c23107d9) (ReplayFast.packedGroup 6 0x4ac635f83a2a55f1ad42c68702a55b03443198786a5570a34936820f23c54aa61dc873f07dd4a9e06882e301fd4a962be873d0b814a8e146871d0e420e8c107926ca37f0b9c8df52a1851a4a7e936872907454a76356838aa537459c1d0529987de4a5e36e929590e61fca326c0cf03f21932907c747241e46b2949c35d155d4a463d68808a51f16342e6528d8e9a48c2945c08b018e044a944d11506b94a1e06a846ea50b123c2e452838d8215a20c5c18b03854a0615a8112a4ff031c060802aa4fb15a42b384b30b4d49ee157827722f949e624b82e9246d48d63189234a4ef0b8c0689240a4eb0124066524187de490407f52718d7649c2939c0d9022d49c60d182fd074949ae31982e524d549be06d926d851a0b72935d24524d322043245267a31a1e6a44fc6dd0f2f1e5c44f5265811e044a931c0dd022d49860cc86af0715497e15082baa3bf036c8ef525da41e170292dc2370b36173a92cc2372271495e0d08566a4ab18c42364553831e15dc3558552a4a71bdc28b5251a2aa189291cc2252471493e43f864aa49b06ac3608566a49710b424352498282070a923c42d09161c36396852c8c9b0e2c14082dc8c8f19343868646a48b088c921c74907dd49063c287f8a47f036c16e523d8b3648b291dc74b07dd48e68d6918f038948de3a583ef22e745cc2e0523581a611b2440c7fb110148ce11d85cca463128c917c23b227148b611b85cca45718c432552298b82216c43f52278c760b72912c635059d47c690591f0a4471d8440252218d561542907c6dd23f721cc42a51e987ba0ffa8edc56b0b991e863e087a080cf40ec800902f0f723b1a032c06500ce086a8d7c20310c91e1e07f86490f0e22028cec4370a594666216852ca2f7034c08051759f2217cc7cf515381be0b628a6c7ed10bd44ee09a866b0609449e74185ef1ced444e007801b02ad1b7e43986dea21f1b6c2f686dc8e0f012438350f581ae444a877c3e1233122b6200914c8bf709142fd48ab87c6476a454c03322bd229e90591fa914717b48a9489b87aa45d244cc5b3241d225604d91268caf0f6c32b489387c647a2445c24d0d6122161ea91ae8837100420d487d8802467208cc605023121762d6917a90a3082c89d43f187aa0fc2166c3db05990a1e12382868517091c1454289848e0a2222ac40508a9211e116910e8b8316ac2e044238806108a214c40308510d261ec834884c30914130425f848a097a12ec24504b90b3e1ed82ce88a31014228434587b20d121a1c3d906850e1e1eb83868ffb0f5487743ed87aa0fb21f5c3d507d50fa61ea83e8882f100420b44ad807e43d2209c4010825101e20384ac884b100c21244278806109a215c403085512a620384a88963101c25844ab880e12aa2a9c5ad0aa511b62d8846c8f3b1ff43ce47fb8ffa1fea3f6c7fd0fd91f8e3fe87e28f0f1ff43c3420390ba080a3cac85d0f2920a642e88288fdf2174423478590ba1e123e8c7ef0fa11eb63f787ac8ef71fbc3bd47718fde1dc2006c85100191de642887789077214441d487b90fa21ea413c87d104d1f5e44587d690e7226c44c48439136210a3f3c89b0fcd1f5644d87d490c3228c430476391461d8a411c8a310451f9645187e48fb7228c3ed484d90e62132420c8731081212e442884a905f2214417481b910a206a3e7c8850f9d1dde4428776907f225441f482d912a20b23e6c8950f991e8e44987a28eab224c3aa4833912620ca38dc8a90e352296456871a9143229438d486591561c6a431c8a70e352186450871a8bbf218c2ef47a390c2177a3d0c8650bbd080e3d082028f3f1e7c101479d8f46080a3ccc79d04051d8e3cc8202801b1d8c006475f8ebe00323aec75d00191d663ac800c8eab1d540064791844a16ac2e0885511361e440c681c311321ab436d885311461f9418d8388a43f0144283841e870b0f5c1c2438987ae0e221c5c3d7071515462d6855088df16c4237444f880a113a229c40508a51136202844c895f101c25750f789da43da909c5b5242548061ef920082b316d40ac43fb87ba0fea1ffc23d07fd47ae39491eaa1f7102487d51ef881247ba784c3df1e1147b620791eca35b08bc8d6516d8e9645b28e3c605238d465e2069196a34319ac8d05179881a45e28a3c401228d45a611b9168a28b09448a2516b87ae45aa8c1c40d230545862019160a2ef16d48bb513187be44c2888c59522210b6e1f182da85c30f8c170448d8b72123290ec40d21f515862da8560883f102420f4465881a119222fc40d08bd1176206845c97d309445f444878b72121a242c5b90909122e2dc848a86b30f841ac435d87c20d721afc3e106bd131620784c4874b0f7c1d2439f87be0e7a1cec3df073909a6126826885ff094417f430384a20c0a266c40f0999131e20784c68a5f16dc297452d8b6e14b2295c5b70a550d5e1f0835686b70f841ad430784a20c1a180c25106010c1612883048543093c1504433881610ca230c40d08c1118e20684628997103c26545278b6e149a294c5b70a510fe61ee83f887ef0f741fb45cd8b6617322b4c5b50ad115962da85648ac716d42b145678b6a159a2e5c5b30b9517262d985c88b9f16cc2e75211881648428d9c2352365450e2db9142a2cf09448b3514b87c2452a40fc051103d486e77c817f1cbd1e36445878ca433)) (q (ReplayFast.packedGroup 6 0x14ec56953e79b124f3c10b83e10e5e0f8c1ee852d18822fbc134800f159e107c1148369191a0f843978d89279e085c2968bef07ba3104392820b0e8a4d7c2a187db19121fc444c916907da323c1dc8b40a7cb0f7c1f093b28bb710a42ed8406a7c7101c9f0c76110214f7e29d854314c94f7653489e90a7229ca8afc0f522bd4f6e2d880d504054f664eb836b13b54f5e03f93d58ed61e9c12153d382fe01fa9e8c83b0f554f3e1f083e300e701cc13453cd8c1645e29e5c01901994f2697181c2a78f061403f53c5812e1eac3bc80baa78715548bc53c18136181422953bf812e02ea9dec65f0d094eee28290faa7730f7c1f081350cd60c1a9dbc60b0c554ed63d480b6a767198418053b1812a02ea9d7c50903be054a9d6c02102a94eae1be93a98c06475a3d4c7770f5136266c493a787c20f741bc53a58cbe1a229d1c1df21f14e8602f8428a73f196409184069b1336249cec3e107ba2aba9cdc503273304ac0aa5397835e0f429cac65f23d94ce63199338a7270edc442539187ae1ab4430538f8fb61fc2920c749045a0ba4920538d8082104c948d29104854e2e127824d05b54e26261852ea57719a495d53878d260bcc1b38344a70b3d1c862832f1f691ef601580e30f794e0e34191d8a7030b7414885eaa6ff1c7c29652bf81aa4afa8fdc56f0d561cf411292a5077647ea9bec05d006a01fc8cf8414a6f706ac3608564a6f3035c06c802aa6ef06349bac6ad07114dce1e291e2a6e31cf42b785c0a6df0f241fe52e1845e124c970536d8d2e05a41a4536b8afa07129b4c7df0fd14d9e3f388a0a6cb17dc20c489f8766227a670c5430a7233829b1d1170a594d86349836d0d494d7e1b681610d260d229aec53b0a82330a9adc3d70d5a18c4430535982e614ba548c56f15214976355925ca6af150c882412f826604bc10d53558966149a9a9cad90afa2a029a8c16102c62fba8e6c6ad0d5630ba2b9c6ab0ae647329a6c22926994d3e11b85990b954d361db873f06de0fb29a5c19f074532fe2488c7694af295c6728a77092632fa52bca57092e125465d4a5794e6124452b53498c76039c245534783ae44229a2d31f11854d0e1c5933f07dd4d061c5933f8fce1fca964c3c7259148ee118923aa6274c4c529532b833e3c22989cc9b092e327a96fc6610d114b4611691b50e9246443f883f0a597063c2ba91c4a41f218496551dba23203fa8d2c19f25a143f63a3822f25bd265638e90fc8f3f1e7c07f462f896614aa077c18d07ae088431781bf01de03d44c8c7990f1a061a317c7930f1e1e343b180f1030d0ffe31781a505fd06561ff8c9f032a312242cc63b26251e8e8d282428ce70b64326c21506bd18be8b3932b060106560ca83bf2372326c8ed856b0ade15e464a862f190518fe3a885cc832b4cf461181950ad6326c2b78579192a320c1e4862f83420ff438e8565096644120cac195267a326a0cac6ad132a26440d7822f092e46b4907885310aa216430f861d07921f94439887b07fa0fdc3398721032a18bc3d180d10c9a2eca0cad1ad10aa21cc33988530fca1ab4907861d0c3e16ac1eb899513221cec173863f10c20ddc0ca8bf6a67b0f248dc43ff98920ffc5295337827e087c0e143ff993e0ffc9969336a6771aac36e533985ce192299bd33123b54cbe1738b16a3b7326c8d6911f237e2eca1ffcc9f265e1d441ff91db1692088456b8bf7184604fc17986ad031a0e2499ad30303850ffe1ff8c9ea6670c6474243ff87ba4cbc1bb83fea663326c2be8b48a65f326c24b8c230e761e445a4532d877a46e2995c6690ac94ca60b58356a64f209c42c53258336052c0f3532385e6406a990c2f322d54c7e09482fea63b05cc29651fba3f61b6a98dc7e31149497639e925ca633038c16f5317881e10342b153158c5a1932989c0e705bd4c460cf81e8a61f006c0a7530d8cfe051c7b8530b8e3a1c842b3820f09114c2635686ab18614c1e1bb9181260b1c7c39092a2a6071e543f553018c66096432b489f831a1ab444f81c4a5ff1e5c36d47918afa1e423dec28f05b91a5612c828105b5177e1078566832b0bcc34a83870bbe1ef40ca8388a537098c16d82d90e5a4a6a31fc7130c7e483a951c26305be4a6e10a835ca1fb06ac94d90fca44f12cc8a14195832a0a2288fc3bd25451e8e42c878310a61f9408080ff005e02ec0ca8095071518be3b987790f4621bc317911e8d53039c91346738ce61aa48e652fd816e4bee3bd8808831700343df413d827a062a97cc72b0e054bde35f829507454af61ef92bca5eb0114032802aa5e7083c08b52f1a31a071291bc231246d4bbe0948154a5db023c8d152eb84761d3489c52e98bc21a2296bc29325ad07060a081c0a5cf0fbc972c1c525c71e543fc52e181a603fa96fc63101a61e1a96ec27b0581496e3a6925aa5b7082489c52a3a5460a341fe820504124a7a96cc72924d94b5e17b802aa5ab0b6413682b6a47b1d3491e52d38336067404252d1851a478a94ec18d25394b3e0cd819d00554b36319864aa53b0ecc94e51b1847246c23cfc7830f3d20964218824a59721d432452c9833e478a963c19b029607a2962c71f0e4e1c0a961c74d0d6e1c0a960c6990e694afe31a846ca57b1aec1d092bb8cca1cd295cc63505994ade43d8646a56b1c8416f52a1833e4a82959c6150541) (q (ReplayFast.packedGroup 6 0xcd43eb87e8a8d704a40a7546988d2516a97dd2fb01751d7e202946502461d7aa33c051083d51962a58d70a8c71984a30c1290609517e9d892fb083551764448862a6bb150c9ae545b80c617f4213475f8ec21d7aa2cc81b08a144fe89f8452a8af1b143434465815a185c23254558cc20c12a29c49115a9512e174944a95ef4a5436c4af586be0de2544ca8928a62bd42be8af6a8a715c42bb8afca85f04a4a1752b981aa4ae2a28c547289f20fc400544d8eee1db2a25c7490c6208b424a9449a3760fc28dec747092e46f48d654478eee1d729b3c6af26ce4c82a22c74907d546ee8dd87f6a8874a5436d53d5a7aa020aa20c2c504bd50fe09491cea343103c8d0543d8c161172a1dc6c103560e8a94cc5d308312a4639f86ab253105262f7814895132a245488a8aa7bf4f7c9ee543980c6097aa1bc7e7071150d6a1a831906363942a1ace55065e3982a18c38d06960bfaa17c3c3060950ae35a8560a853152c63e541d8c161182a00cacd0a8631fa9dcc61708c54e3604b80b6a6b306842b44451812e18042284e438d3a4d626bec0390066390a6acc293034e0e72176c25f05da1f3c3d94d3da4461062692c04126c9346668e8d190122371418b8d4a9a3334f468e8d591a32024418b8d249ac34aa43b187f09ab336142728d8509da35646be84eb1ac14b9e11192e69ae3048c6b84e338bee01041214d858bee4e326c0c7ad048535f61ef83dd03c61be41e84d718cb212ba69ecd1d012234f46e183171a9135b69ed88649a7b34740488d3c9ac702446aac3111b8934f619483111a8522469d38da68ff71fec4484d398e8a0fc268ed39d274e35b2437c4710146155422f47898bc21a12048c0910f1234e468e8d7307be0f841f183dd05fe4c7c18080211a7a178433082a11b0a358c6aa8d7107a2078c15a886f1afa1b3c6c04d719b0a35cc69e86c510df0ad46c086031ae221bc3124d71900e451a6aacd851a7a0cb46b84d39a84a4f946aa8d611a720abc6fa831f04f2378a6aad4251aaa0c9c68c82af064235226aad4251aaa09e46a24d559c660abc6aa4e3384f2349a6aac32d04f2373a679c7af04bd1e2604887890be617b46b98d2b0566381a3c4c09107be0f84a1485ef2766361469c82b31c65024617880910bee17d4a004091a84a50ac6798091285e50aca128cf301220cbc68c40919aaa4ee404884e109ee4f94717409181220cbc3c44d1580260084066478987be0f841919430829310648a4862081230cbca0e93e5008233dc13e8d1500ba05fc121840119ee09141ef83e10f4a1eac3aa8789012205240d782ff00260332a19d223080d35569dc8d5527ca358426f938c99e74e74679541d82365072679d42b284a33caa17d3e51a7133ce6799433065e4f9407593b919ee38bc68a84e1285d50ce67983df07c209f41979431a766378a679cd45286209f46795431a77235549f28d6109be03ac67b942f80ba507aa16c02105fd50aea1282f11a960cbca00542985e25002a12c3df07c24c7aa11c2c507ce0baaa02c5e106014f9e30188a2a79f45543104cef99de00d40178d2a99df341401d8ceea2bf1dcc40584509b1320e42284d7785ce0ba454b4d698cbe44aa67fc50b02a933de6c493e704de09d46808d77279e508c67f8041006a33da67fc3e107c609a400d800f04ea09bc1ee8cff1ace36148af8d7107ce50146b48b9505ce311a6b4c3e107c609bc13a8269001e006c8af8d710f6e35a467b805707be0f7403e87711012302c43e837d0bde358c1568d80a80b359c1f38cf70432082c1ee810f284a28e28afc3e10f6e35a467b83df0432082c0a781dd021e509451582f3143533fe1f083e304d2006c02b800f04ea17dc18e830b280a370c67f8da5029e07748af8d24a8474f3c6bb8d0107c209bc6b98e0b0f6e0c2c6e253cfa79e3402a0ec12128394f3e9e783232845509e0c2940ca8470c2ca028d42a83b0f7c1f093b9060e198471753cf84de34f418694051ad135de680827504de4f3ca0e94230be60c946bb8cf71a7a00d40be84f7281a467c20c541d9a0209bca0e9423864a35caa10c18500f54fe604a80971b2a4fe46fd541d87c20f8c134801b0032015c007827304ea09bca0e85f32842507c0759423064a50966b380f51a39508e33783df07c203340ee9344a8430c9467b541f806a10648cf807ca83b133c0aa4dd785820adc30682a09a030f841f182690032015c007827304ea09bc9e78d6d1ba634042fb804104861eac3b7807d1bae03ac066827304ea34041378d6d00824f3c2fb82430f561dbc40384191bae50740ef84e51bb95076139826f1ada351418b94051b7d1e8630287a1238d506e3b8807ea83344a41454dd79bae369c693805f28151e663ef8798a82f07840a854158bc218aa99cc3df07c204a4183476785ce4ce43b38656a8270ba41738b98a823182c8c1540f8dea1a12a06c05f00fd502e07a807ca81317843435407801e006c0aa540587be0f841f182ff2807006c134540187be0f8470593b31b894ffe05082a0a7fb078c15c53fb812a02da948d291082d4fe61ef83e327ef185c05682a0a7eb44e4882d10519124d5c56753f3a20a2b3c2a18c88a7d7181422853e7a7d64f9a9f8c2e927df0b9c5ca53ed86ca2fda9f5c4410e4a082c89c9104a7d328e450482e514a1441628c91050a6e) (ReplayFast.packedGroup 6 0x56ee2d8816101dd56e6103852aab6f06349ed55b58b2245daad9c215022d569e394872d05f2569c1af55b1875e03baad7c4b50a5556b610283fcaaeb15fcaba55ab84d209faad4c5e30c79569e10683a4ab4b09341288358ab470d7cad0d13b22854cd69bb83b3031a4cd2acfc37729d956762169584ab3719ec7a7559782e6565c7215599897252a2976c4a325d9565e335835eab2b563c7215593881e102c293559182e60d7c8a1958f84a2103c33585eaab1b081c386530786ee4c1c1318850ab13110422395890a25562e127824d29b556268b39434ab0f1be43465585896a149aac1c5eb2b0312d48a1557f801e09a2abec0e90435225e44b91e0aa9f14b4aa78526aaf719ec65155798ad2083429755778d56063cabac6db2ae71e5c0e155718d5a0e1aab7c7df068d1b7e39c934d076e19dc36f556d8a8228eaab5c141038d55a62ca9256a88f511c05d5567949e150c4ee55658d26558e2d69366aac32df41798b8ca31f04fc8c7555d8fb65572aafc021003603a2aaec7e506860b141c3555b82e60d7a8c7c3bb231d556609f814316b1555e0b180eea6cf0f649b35203a4061702a85cb670a7e2d6a86cd0d91faa3c1418d8fa8a86b50d4a855555944628cc0b094fca6371ed4a1c469787b21a5c98d936caaa708142b25551846616e2aa7c16d099545ce106835e8ed70584a5b47598ed61d623fec74b22e61ff279dc4910f213c0e79d8f02aa9b16342b3554b8fbe0d229eac03327a95526216863caa8f04c410d46df8dbe1fcaaa2c26306f110ae2fe842aaa870ce41bc55418356068c265553f82e60d72679ccf30f494a460209290a87317f4a1c553d840e44e2a9dc1312a11221611183b91109210e42187f2aa7300e43d493fa817300e405c87a98f52090aa9bc13f030d50d612994351cba0c5c74641c7838e07c40e455358cee1cec3c98795111222748f087110d4954ce01e8242aa6315ac31f51ff8cee4a948ff86a4aa5f0bc419a518f8afa4a948c781c8aa5b19dc09f8f5caa571cf43c85211a422466c16c55298002105aa93cce515fe337e29c8cdeaa4b068c04255238146121aa90d52106e60d9c4eb5521944a0d944f4551d86e65472a8fc6772a3b04fc7a74fd19fa20dcc1b38aac9fa3301c1b28afe9f4f0c6c77b4f039fa23c0c18d8fa6aa37162c31f5519832a29daa8bcae719a554565738aff19a614fc6725513958e318c29f8c54aa2306ac1d2550f80ba537aa86c7d50fb953c606f94f0aa1750d4735538f8e8a08a49c74ae7aa162be429e8ae6aa17150c2a08ccca8f319dca3c4195832a33aaa84c38f0609541e5b28ccd261a339aa82c54313cd540e4f5854114c554062a18b9ea9ff290c4ed8543147d53f617994b6a9f71a4c0b091ae9d773aec07a8e68a9f322640a94813a292106a12fd11b04bd1ed63da881322c153de02f941ea71f4d7c9c783eca9eb1d5c21451a38946468a732c0311cc953ce0f08152a9e3028416c54ef842a043aa76c239230153ae31d84a4a9d3166425254e7893e045aa72c12f0999538e131835ca9c311cc31340bd8ef24e3205cc0bd000602e2a6fc03500fa53768cf887ca9b7036c16c54d9a9b20dc41b78afea9b3319c1b98ac4a9af19dc64f54d58cee0dc485554d385a618f23afc0970ebd5346102820f021d533e11981e4a30711cc8c154cd8c0222b2a65c233021d1c1e1268706a1eb083c87a475f84921d7a3d0c4050f411ef69c587bca70347649c053578b764d5a956c2e7255943be2f390ee915b17bc45654b98d3252e2a4bc4d9292d1a062f68680a99300ec20b525d8ade49723b3c6330ecd43f624a90fca6d708949b5526b8e9249aa93bc22d24ed4c362bf930c8f230ec43c854c789d652f2578caed15e1476e11791daa98b00e412154c3807610629edc3db27b54b4617492d0a5430f0c95052a7845a4a9a93cc22f24f1527e2fb94c2a72b05bca4f4d7d808235f29c4c69927114dde1d99376a34b0f148d252a984464aa2952c225254922663a688988233091c08c47fd8e961ff2888c503272916d62da9110a987010420b54c1812a180c14454bf89da1062a5ec5f3083152ee2aa8462a82f013ca0b54b98bd2179c88b802b086214b298ec69d26394dbe11a936ea95b164ca5654b78d260d1aa5ac3c329670a34a1d54b18142027416e54af8b824c9c23754ad896652a2a55c0210026042c0ed80cca95306842b254a7846e172aa52c20d040e079aa51c6070bd55286036821aa93f099c1ae549d8466036410d50d9a1b20c5c1979094a1b33dac18c8f3c9e773cec18c83171ec93cee79d832f2121421e86c8319210d526e95d83048b7316e406e821a91ef093420586b091eb23d447b85eaa933088c116822913a5525e2a594650b0e52564258836937326e429c89c499b716ac2d78cdaa927524c0a3813f1579524e53f814316612bc65788afb15e214d466d549185e60cd2a47c3cb2361523631b85eaa9171ca424451db85ce034424b91db2359226e3a5889aa913034c24a863108dd18fe11e863ea90f18c48de436b86d60da457d54858a364e7aa41c65f099952063308686a8ff000420c547d8ee22052a14c4d9285151ee1a583008d031b3c34051cb880213c49f39149239551e633d8cd4a8ef0b1417654758042055aa39c021029d51c602e88a8a8df20243bd93faa8db)))) (q (q (ReplayFast.packedGroup 6 0x48e425291852b7e1a1c9b3843722ba54242a185412cc229745e48ae6aa134c4c86c5367894a345417f87330e521cc4316872d0a5a11241068215009a49f489b93672a32150c67387392ac94d9e25296530a861d04535959f21b250d42d6869301fa4d9c51852398e5a564ca46842d2b3a149c2d384bf2a1248e45738194a4730b9caee90e324715426a8485430a822972a84c68d02a6542c530930d14f5337e66f823f0e5a564c9e596452b3a5422a80d66305d20b9ca805663ab9a150caffca1105ca28faae6ca1514855676396959d2919337eae68cdf2bfd598628985170966168aafec72105720ff4050872d040a081c1f9852b0572459cb2655098c7a56fc30882b906f205cca8495fd01d1597e98e8378acbb2fec55993df05ce596eb2b8bcf2cb314e45e256578a8614ec5e05239962e30c491c8bceacab04ac2865645802a008c0665643894a1122b1bc42f00e958c6103835cac5f140433653cb801e4f2ab14cce519d615f45b5562594e629ec2be8a0097930b9caee4a6b94d6338c1738bc8aaf31ca43969578ac2f43147a3832d214558461799334ab3f2c74602959f17fd542639987310e5a0d7c10d95472a1157ae1d78c1485db018c17655a9827e1ab43e955478e661cc4096954697f7023c5fd559f843e57aaa92c1a72a49545e39487210dfe1c0c2cb8688aa0f1d241f6427186b609c41af53cd815258fa877c5e50c793a8e3a283ec97f72fec3038ea30472539c31e50e3a662328a751cbfb0c0e18f47518bfb02260ad494590e3081610bc877527ba12a0c447ea51339f7e420418c90d4a1df044c15980c12b664a2c396913304fe093413490ef294544ce396827306f25894b2150e381ba4bcc08986070e52438c243862b08924f3420f8591226613fc2b24ea397f6181c24f863c99b305841a14bfb81d61ccc39487210c5a1cb49188cd9022656cc97980c9018258448d5823929da567ca4783bd22e20e9c93d85b901b256fcad4960104d20c04343863d0bca49fcb2885a3220a14b42958437025612dc5fd95072a2e2b9c29f8afe97f7168c751965315121d042a1854117f5584666c811301924bccad9872124621ca43968c592b2614b4295842d086256fc31e85e50c2249fc09a84c1096e0e942d095cd2bfe585c13c82af06b61c0c55796112c8a58142a1962eac2f1684394872105720f44b0ac6890df957feae695ff2c6214fcb1b55cdaa2e2b9caff853f2c61337e62885430a820b945dd4cd98e4248c4396849f2b523364a768c590c7a179466f94ef2a4f10ec2964cdf8e661cc439680c701820414085911726c6086c2958431026649fa559d5271566573457c4cd98e4248c466f91049567150c29d8cd8950f14dc5798ab30f222a1a66fc49f2b521cb421d96150c7a14b406380c10bca445a62cd61719be3164ae6962899bf585caff8cdf2c61585eb0b8c592c5214dc55f82e5153931662a1853b18b1585eaff96310a72585ab25c2e51765589631b80dd2c9601d48719624aca359442b456418cc20c0ab08d6112145581eb029640a1c71034ad48fff81ba121a7fed60718260ebc59b4fd986fa2252751cffd0c82438c7ff8fd91d46436e2fb94709ffb436c74e8fd328e23ff2b29cc9b197e4362b28c5670976169ab27c0d900e95786394872d097a5782b26c72905520e84b1f564b881618dc2179624a85f50bca1f564980de09a2b23c231044a08ac53f5645988a0b945d7564384e62bd2b20cc6907762cdab1fc611054158f611980c9021d53be10394eeac7703640b78074ac6358c457f5639803a00640078267222a01d2b1bcc5505ca2efab1ac31320f958ce8558f41063641dab18cac705ca2a8ab17ca7f07762b22b16cad52c570b9454c562995f22b0c1728a9eac4f4e548775363ab264d8ab12c2510bd60bec93f4b2d87520ed41db8b2cab67081cad95623827e4cd2b10cac3043e2cd2b0fc37904d60d7aaf7c6612bdd5876127824b0575586e1598112ac3317c49ea5617978a0b9462e4c5998b22f02b0ac2792c2718f430882ba83930ed4ae092e30391584632090a8ac1f311c6228491187930c60c7818d186158362bb8c90a9bf17bca6f54d5876e5352b05c223076a570497181bea5cb088c1da92e52b8158261da83a9160d581e1da83a916515816b0282e5076a0edc58c5605876a0edc5b65603874a0f42b00c60f08c157fe6728c6305ca2f3aab2cc0119c655946194c5999b20b9462c55fd8e661cc4afdc09f013a086a1c7c131071e0bfa571c53715c557e629b88f4abef14dc54e52f3840a4bcaafac50f0a2e57ce32f8686abe3103c204850cabdf563c28955ed841e0e92628c54318a157ae09f95bcabd312cc29d8bc2abcf15045de55e5970656f45bd55e382b60d7aaf0c6830cd9539e06e808f29cd56f63558577031e56f2aefc54118fd5406a808ba2abbb15042a18bbaabb7150452f55d98a82314aaebc72122d157562a08c3e98a3150462855d38aee310a654ca5f185632a42d895b09853165c31f4bfb97f6329c6148ccb0d2616c49b355d18a822872ae7d1b311bd573629b8aeeab33164cacc55cb8a8622d2ae4c56b0a2919ce127824d04a219caae3c25106bd57161da92caab871bdc34555c184460ed41f6555d849a092c13f47d382c25244179955d0fa556fe2f0863cab7b070c3cbc79723c1) (ReplayFast.packedGroup 6 0x2eba53bca650e42071c3d183f907960ef41d3936f016229dc2a187978e863c6c5468ab7160206342be86ad0f2e4daa78dc2e7092e29f454a8791154931860a9955928f21a347a74a7794ca1c840e387a32302081c10e83f907960ef415791e926de02c45fd872d1aee29dc1b28c6106b60bc478d8c3719d62dacb1496229e370b9c24b8b17231e2f5a630cfd117870b9c5c04a7794ee0d6c89d9143178529de53b8bc395660b9c6304a778a5a10fc21895aa94cb1c840e387a32302081c1fc83bd23d22fec3968a651e365482532c0b10e424dbc8f483f9077a0f2c8c0821d14ee0e9c5e18cdf142227f45188a75027e063433b86ad037e14ec3e9879314ca28843eb952f22952f0e058872126de47a41fc83bd0796460410e8a771786541278dc35b22763c3e8a18c66978702c4390936f07f20ef41e59181043a47a453b82070e5a2f0c2488c670a8646644ef4bc39786150c4e94bc38e86150c4f5879113b129de6bb8a7714e6280451a8a7b2c4a1d1c8c78641113d1e8e5fd8a150f4628361b989d48f4728345fd8a151176071c4ea8bc30f460ad415986070c7a1274315925b2a3e5914a518ba12a3204fc7a08efd06220cac79a86611e9d2e8617482e3162a0ed409f8f408f472fec0e38a15141a2f0c45d872d174256949ca87a30196030c11b9627222a00aca46835b01d2551a3d1c9d5142a547c3d19519027e14ec480931d087e10ecab247a3844e02c417482e30e8a2c541da95c1027e582c7a087f51e9a07dc0c682a9055e1e3478d8efd030e180c14385f100661e8a5d0c9d5142a1c845d091691e1e4fbcaec4f0f85d20b8caf34ba193aa285445d80b10e52545c45a9519027e14ec48093ef1742547c2a08c532b3a4f2c787863caa3f34548ae551785d20b8c3a28b15027e582c2a08189031e2ef45e5858b2bd21592506cbfb2b3e2832878d5c113db0b944f64c5b885a4c72533c53b1735283662d8a6717f6275450a81c70e4243c456f931d2296450c21d913b2b1e04d492c91390c22457410293730a8252045068a792a3e27fa878c53b142943be31b842d2b29299e5fd89d5142a22ec0e3854314e2299c15986070c7a1274315925b1a2a4f2cb228269294609fc21f90f101c2548a533cbfb13aa299c51c4f0f84d2184478782c51e35299e5fd81c7142a150c53887210e5a14ec56f8a672272081c8cc852d2b7e10fc218826904fe0abca8b8a0f0d0e5352533cbfb142a071c2a18a710a762b7c45d80b10e661ca4390872d088e10ec24e852d0a4e18f4adf90ef041a081c10a81712c92459c30883a50b9a577413f856b055e545c5018a66abbb032c06182372329573609a84caab53163437e559fab3e290c1b989daab3f0dbc1b889e8aa17542c5f355659e8e03f472b5519966e2c261738b0898d331a41738ba4a39b125c623442b80c610aa511c54314e1286650c91cd14454f66a8c93d906ea0db450c5519948627a41b48a24aa170b9c5b954af8e7a52baa84c3cb2381280e1db83b5140553f610285ce973315045cc53dd8e8a1d0452051ff91aa0b9446051e785c62dfa8e6c2e5140945be5e782e719c93c4e394872122dd24965d882e3188d22d64b782e71249071e39081c704f22fec789922d116a4962789c7211deb4dbc5e44a0f942e0b9453c48b5893a078c31e86110c0e0ae20e3c8b506c202c45fd8a0f07ca0ddc8dc823d0c7e17441d383bd079615ac2208d1505fe45748f381c71aee32a455b8b01151a063435682210f2e0712654c2e71531071e13c827d06c22fec77a95190a821274adf8687286a05fc0bd81c716b22db458f8b151652162c33b91cd0fa5071e2b581c719521e542c5889d194247348f04ef584f209cc13e82e71766150429d843b093a56fc34394351e0605fc98d8f131b0a3bd28f3c9dd14cf10ec53389ff142629dc53c8a3314463cee33b95a894cf1cb4529853b149614b40ad89f5027e071c3c995350fbe289ca7e8a36941f2fec0588a0f14ce311c50a82e3162a2754171874506c2150429d813f06f22ef4480960b244e063c5e54a67a7e2283e5fd89d5142a0d8405885410a760de45068a4113fe297c5338745027e489cb05818f14d92836058874114720b944f68a0b141a04fc913960b031e283a45ac36117f61ca4390872d116a0ad415686070c7a316c1fe8205040e0e8c8cc8ab318ce0b9c6308cdf2bee35da630d6572cb23182633d3df27ba337c29b89e298c32f045898b8d0b5e058c09f95b098b72fec5e4ca15178729c45cfc54313a92e6e4808adf98ce2832550c2e5147129c65cf8a7092032e6c17382e318b522d65e48bc306ee09e45fd8cdf1aee14dc29e8743116a2a841738ab315ce23fc54689012bfa56741de83cb15be2adc58084930f212a863a18361154229f454e8a93092e57f434991ff07962a9245ac9e7116a274c45989e313c257f4ace83bd0796277c4ec8f3b13d52f0e5fd89d4973f31841748b9e97372e6c1748bc294e357fc5384c67947a0b945334c6198c20b8c5e64a15aa12285463382e317a5285650a91e6aa13573453b5239955a0b9c5494d7795fe2a8c17389e893ab48e46bb89db05ca27529b3ca412b8227fa5cfc2e7173d48e656289e705c62a8266fca9f15f20b9c4f24bc9acba09e4139827d17f6337c1f283772bfa0e9c1de83cb07e602c468a964505fe)) (q (ReplayFast.packedGroup 6 0x275450a81ff032a1e4c171892f0a7624042a18a712bce071e5fd88bb28f2165c1e281c691732fec4ea8a1503fe06543c982e905ce5464a808b9917f6275409f88b5142a0dcc45d94790b2e0e9c1e281c7170a2e6c44bc5af2aad1e4e5fd89d503fe28540ca93f117aa581c623822705c62c5409f853b0a8256f44808bbd244e2f2a163c57f249107fe5fd89d5142a06549ee87932b3e07fc9b389ff0ff21e54aed8bfb142a2754520853b15be04fc46a82c7146648242b58543038e29c2163c8d5078a541451141ff97f6275450a81ff2ada2fec0ca89d50f2607fca8088c1112e28542cb81c714cd07fe5fd81950f26225c0ff82c713aa04fcacf8a1527ba43c417295010ff222e43ca92090ad6299c49681c782e62fec45d81c70e421cb498e91432b5e172489d84772946452cb0f9612912f275450a83c5112e0f1450a82e511725404a82892d8a82282a44bc8c12a025414ab6479397f627549f78a15032a283c55089ff2c0e150409f8a5f2b7a14ec536922715bd0b1e4f689f283ff281c514419597f618b416383a70f260ef41e5892d032a284491c83d90d260d9c44b8a8d156e2c0417986ad0e7207fa44bc74105ce3c6c53e8a95154a337c17986ad26ee18fc3f2856b112d28465088bf5044e0b9c5828b71170604fc1b9818d2bca150c5be951b16ee15fca9a91c4942318b41ec836d0d2628445098b6d16521ce417986ad0ed61f743ef87e710c607ec1c44a13844e04fc4e18c390a82150cade8c2b1866546c61749c3827e05841b689c294231a4c316874105ce284458385410a862c3c589951b2ac62c42508c2e706da089c50885410a8604fc33b95bd142618fc2b59535038606345c4858b1715284e1b68b8d2ac25244a86876a942305841b68b93027e270e179818d2b621dac38a94370fb906566bb81951786301a0cac22707ca270c1738b6b032a30dc675813f047a0bcc4fdd6292669270e0b0836517222c5c5eb82f3027e4ddcad887e90e2e55ba496c62d2a4224b44e189e713ae274c4ec89eb0e820f6434982f30d5a07fe9bb87e90fce1f7c45081ff296d270e49689c313de289c10f8543027e2884ade8a1f2a3657424e1c92d2a42270c4ff8a1314663cec53c49c38c5a24b434995210e82150c2a089c30c7e284451789f913e2162cab189fa945f15ac10f813f2a6a56f40e1818d145a162c5174a118d26540c51b858b2ac629ba4e1ca75146227f479d8a10925b35dc5128a01146a29ec10f813f05e64cd42b5863f2c491e4e5fd8a1513aa1e4c4e185430a8214ec5388901125a165ca0949c38f260de45fd89d5044e28543e9836d058e0e9c2a1853b14e22404496856b13862f5463087390cee162c52e951918be04fcabb4a5d85c62ec24e1c22705d20b9c5cc951918d2162c09f95bd17391e4e5fd89d5142a2e7c2a08a710f2614ec56f892d0b2e3c4a496c7210e5a17242e682072a4d1e4e3e9836d27ba283c33b8aa126ce1fd44449360858f2fec3c991b9142a27543e9836d06f20b1c4968a5d0a82270c0a98ba118a5270e39089c294bb071c3c98bfb237228544ea87d306f20b1c496836d2c0e3b7c07a80f91d1e111c851492d85d20b9c4964a19840e1732496d1b917290b1e5fd91b90fa6058450a836d07b21ca49ee93ef125a4d9c52089ff14261fd43f883b50fbe4e3c6e8876b2aaa0b1c3b182f103120e824e1c59723d6172424e863c925b2fec8dc8aa08f47165c38047938f2628643d1824b038e2fec3908a5d14e2337c1fe82072a160af4308892d13862acc5778ae6925b0b9c49685411776595c577d59d0c79297650c8a5d19522b5252ec5430f2728640e38bfb0e421cb450a8d7707fa081caf482bd0c221e4a50cc7a304ae092c0e38bfb0e421cb4afe8aef14e2337c46983fd040a081c104854114ba319c295852d096e10b42188a190056461430880ae95df1c845fd95fd173e0ff41038aef0e420ff410381c717f657daafecbfb038e1c8450a83fd040e57a4afbc2bd0c222862a85ccdf0c0e1cb4afb82e72a162acaafbc6070e5a542cb2b55e98c0e2fec3968d7715de1e4e31e916f0a7246643c94aef8c0e28663968a190c791e8e0e382c10c0e2fec390863d17920ff410387a315de57a25e0c54315a92bbe3968aef19be14ec8cc8ab305ce2f02577c72d0a6e150c8cc8aef05ce2a723d1c72117f6071c160860717920ff4103863d1aee2f14af487a322dd57a63968a19a332319a3e9c7d314312cee1d783b1167557761da83a913e1574e2c79256ab57010c0665595877656f261ac3bb1869072609f81c8aacb574c625554786ee0fe2550caa1141154be2a091691e25548e1948f6aaa2f165c381550ba33218f2a82c8bb28f31ca439085970e061c0434194a2a827504c8f3d1e718a54fbe114821f13e52f5663482e317a9479e1718bbc97330ba41738b98a31f087c7a6c13f2c213c4e51d8a5f05ca282a5e2c6070c552e965d283b1170929de7a09077062e3eba507ca0f148929961d88c128fa7542c17491e68f471c841e583fd040e16ec39685390f264664295863d2b7e181c8f58f1309f61a223c9cab305ce2f120e3ca650e42071c3d19181040e08741fc83cb077a0e9c8f4936f01622fec3968a7719be45bc1b98f4d179a30cc5b28ce7031a04fc33b86ad037e1f4c3c98c010fae54bc1ad4f4d85ce) (q (ReplayFast.packedGroup 6 0x513c20c444f901e1d5c40d87ff089e000c20b544fa89e151271ac5b10b5a38d2a5fc0412351126e4028841093538362d685ab1c19525626f84192446520e2d685af0ca212a2a3cc5ad0b5e194426d9479292a12a2a3cc5ad0b561b3c26d8580a8df028c0154d178b5a16bc26f86511a2e106a706c6cf0b01345e91184a890d31d5c212482f8b5e16ac0bf84d70a8e368c419883c889b16c42d686010899126e0bf8546893351e468b85b10b561264407882f28de126a24cd4791a2e126470685b10b5e21a2a3cc499088a38329e8c8410a8d38d604b844e9c3300fc27084152446368e2d685af024212aa6c3c80b109121a621b88689a7704ac01548699c3220c602f8424905b4f4425548018eae1ffc43e449989322ba46c34499900234ec6de85b10b560a941598da31c6a180c32085ef0c4221a424c48019b7a03e401d85b10b56126c418882d0ef620048d48e35054e4fec6d1546f81fa36f2145c0fd28e102668948099051606443aa546d8e9e0fe2a1bc60108a5504e017807ca7df15f41dc92788ffb08c43fe53eb8472539a9eec68f0e5a0d2412c82dea77302b49dc53cd8e42122a881d10304d13b6e9e6832f06323ce275fcebf06323b6a9e6cf0106363e929c4d2bb060126ce9c489b30cf627429c4c67f0cee26c29b3c6670cc61cd29b0c6990e6a199c297535d990a19dc641534d81be0b72507c2f3141d4d0e10f822113b94cbe32e865b0e694cae35f861707454c9e0a5814d01c5489606a9224a60718a42f552918c621254324528784761d448c052698b2e17227d3c42d233208542454ea59d4a0c6c7594f819f4e3e02041c4ff083d020604180010101492683984e520ad3c4ea098f12a473178491c524381ee3b5291cc6b32c2948a69c5802b01c601a416f42e1849a0b82909c22d18bd482e28b94830a1d47ae1d883b7181d479e11683ee98d331a4829907309ee3cba8e2c495248124b61db873f28864d323e2c7f50fe21f7c3f2892d068d0b362ce870483e756848a541f18e9218cc0f882cd03e607e49a141f18f8a46443f387f1071607c492151bb8e9249a41f55183837206f47924ce399c6339c2bb8b64a2f300c4a5f51758bde53228b7c61129a52ef60ef8bbc973b1d345ce4b778c362dda8a6c22727dd43c634c95aea1931ad4aa6476b86da1daa7fdc69d2b2d3f9e34c95849ef318d49434f6d806a531a79dc5f129893c6e35c95989e1f1ad4ab44ef58d3a54fa307c60f230535de0b69388878f0f1c9954bc19782327a434c82d10d1333ea37841697832f0464c4aa5954a333a4dccd771372240a6bbcd7711f614ec4da4d778a8657e25e1cbc309d613b4799445d8c1e1172453c8a7241613b466fc4d31edd331e394872d0a5e32fe106856499531604425c84b100506b6055855f035931a66348f3309e23c9a634c4f509e6415a633c4a30225318606d810e910322045764c538e8e48a43244ae398a62bb223bc4770c7922064408ae298bf490c629c88115cd314604d93ea9873484ca0e4c379d623be40dc8f9a985f320463f849118d9301e02e805f1ef12fee7a18f4f09be3d225eac5f520e92f2e8ba85f50bee415a271c4e309ee138486444e3a16e138c8584bc3a0ae13bc7934bbd809213f490c4ba182fe3cba5cfc63722f23ffa5cec5970b9d2e6602f805d1fcd2e4633595cc971700f472d4b898bea54e25bbc5ef1f992c1e02f805d1ff529b65368b06962f1d248dd924496234c9c95f4b0f8ae231f2511ca2319352af6a898c5115792c1eb2396209447577c569436b86d6288c1ba8aaa95df3db426f8f6095db1d241f84ae98bee4a4255ecabd15852b9e3a48648957b14f455e41c1843e0702571c7490c892b7e0bf8f40954b331c29c8ae8954322049214a95a6ba2bb45718ae494fb081c10a811094df0a3c06082ba94db591c1148223151529ae09a851294cb0a340cf83c30745297e14683c50571297605882b68aa31aac0c785770aa11b76ab986dc948b103c00b8409005229060a7850e946f04ac3364a2fa54a453494e4a278c5e168a511c36b1805287e0d2965085db17f41764a13997e327a508c4b90b4d283e1d7916b26064b2a505ce9501ea3b924fdc60f08e611723f6c8bb2c0a0eeca8c47318e661cc430882a1279a029410d47e387ae1a4c1b382f3114a1f8c3f6892fa96e24b60fb83889203095c16048bb97aa0ba463448b98762302a45ac5431889225e77180f51d251e5e34385128f27093c12582b68f230eec5224261a276390a0e3c06304c106560e38bfb0e4206549b789d5142a1e443c9854122d2479a3c9c72126de2854aeb8b988f232fec3908ef5032907fe1db8a64838f2fec390819526de28544ea81c70e424dbc5cf41c7aa5e29c20cacbfb0e521c843968195038e0ddc1fc918123d20e9c1de83cb043a0814103835b05e244ec78781ff1aee337c3a187971e3603e45468ab70f222c020ffc1ff0f26225c173854316c9225e2a18b128f274cbc5b541ff83fe1e4c09f85431866339c99a95bd0ad61594535479385ce0dcc09f854317a22e3433b946d26ed07fe8b7813f03fe30dc4fd8cea83ff0b9c3a3849717221e445eb41c797f628544ea88b9120257640ff819517f61e4c4ea89012a3222e450a8a2317f6275409f88b5142a0dcc45d9479038e0e9c1e28b9b112e304a480c8b917f6) (ReplayFast.packedGroup 6 0x32142be8c7e9667091c04a875495b70d943e949b5a5fa21f24d6c04d019924be04a825f925e17542e9825f051124be121892f0f4a25ee2ec9129051124be6798242910f0d9c17986930d5a1ce433b892f110e1a92497c7db0fca24ba3fdc04925dd177e068879e8abb081c8c044bf846603240f544999c7a393c18c8e38885f1c5c2e582050aba0b1e32f84ff0d0907eeac2848f09321744163842f0cde1c542d881fb03ea1c3c38b87fb135a08144bd855d097e12cc2ef497b89320b1c217866f0e2a16c40fd81f50e1e25ea4d6c7fb085e123c24c87170ba20b1c33787150b6207ec0fa870f0b9625ee2c585de8ff7123c16385b10932534c59e44bf891e126438b85d1058e10bc33787150b6207d438785af189a32dc56d83b9196a0dd425f8cb28e2f1d342c685c88bbf30f463c8acb0ff631b22aec5650e3a17220d4c5b10b5615720d2c1a90349010e021946e8abb32ec2a08ca6893316c42d58c73058f0b1ca89956f0aba0b1c3a8874d0b5e12642ef8c8b1882323c38b858b125a31ea38bc42f0cde1c540fa870f0b5e123ca538acf16820dd41dc84bf897e2bdc75145df893216bc64645a984720fda2aec4992b3112fe217866f0e2e07d438786410ab91266a8982c6890308ec2e542c7885e123c64382c70cbe120421695768903123c24c848112f6321a163c48f190e12642ef89b5058e16a42d584bf135a12cc2af45df881e10342059562897f5234aeb86b90bd6115c2448219097e1cd224cc481190e26d4163842f0b5a16ac2478b33199512064da9579190e123c240842d0bbd120664389b5058e16ac663820f09021264393924b0ac9331e2478c87136a0b1c2d5842d0916331c925c4b318fd336e35c85eb08ae159a643d56f136b4a1464389b50b1656624dacc87058e26d2643c48f2272081c1049246966713ec2af497b8aaa157a496c541159d13860d586c1074111f671684e11c110b1e2d782c70b5611f464442c788fa16b42d7848f0ba2172492c82c7190d07261b781c8858f15ac23e85af0b1a336c567847d085e19bc38a81fb03ea1c3c2d782c7125a2cca163c66f07760b1a3fdc3b9058d11f623e8215099e10bc0f791988abb0fc4297c7fb0d4912fe39385232b99126610c82150b52123c39a842d0a5e157424242c78afe4bfc163447d885e123c23e8499097e197c2afc42d2b7912fe39684cf085a553a24cc48f093111f6247847d093310b4245447d885e123c23e865f0e5a564c31b84990bd511f639695bd0a5611f4a4544998b56123c24c82072272262224cc72d233110be24784992b0a10bc2af951922720824a9f84bf2616492a25fd53f085e123ca8c91390416082410395850b92162c2af85a912fe25ecab6872d291a12fc295556d8d721cd424486992ba154fe2179585091e54642e4858b0b6231b4217848f2a3256142e4858d2a7d54662479585085e157c38f956d2a3216c4636842f2a321d34a9fc4990b6254faab6c58b0c5e081c2e555198abe544e2478fa78e421c7c7d3455f8b5e157c6464cdb8b5e323a2afc42f2b0a12642d885af091e157c66d86752a26172489c858d041232dc9858488aa27126466d8675085e16bc3a68c8ea617544caef4cdb8b6216bc637842f2b0a16bc24789b50b1657c42e485cb2616081422b9177130217aa4dac5af18f5157e2179585093216bc24787210b9216342c5956c88b33c3c0a9442fabb210bc2168459093219ec66d442f891e576424c9585085e1164aef95e488b357642d785ab2a32116424795d90b5616bcaf44459885e5764ac285a90b5e16ac247840f2bee1124afc89b5198612ec25c948d090a122c22c855f0aaa082410c92f50a2d57deaec95e78b5e16aca8cc42d191110beaec95850b5e16ac24784092bce57dca8c842d085e26d466184bb09721074015948d08b203842445519881216bc2d595f9136a330c25d84b9083a13e4a4685df09161164a8c55f9897e12cc4d695d6abef16bc2d5848f2bb210dcaf4d5bd1911579e24c95852bb2544c24784372bcb1214243872d042a4664ab75513899e107c02884e72a26155427784d51aad06960d2802aabb7576c56e55df89d6139c26a8e050aaa380aa39c01128e5576e2a08cbaabb316c42d58c7288b712cc7f393550a521c9c10691170bd6116c2b455d7a91a1214ae8c4570bd5522e1068215291615a2ae6c20f08fe15a2adec5290a4e0854396848aa52f4a5c1f655978b62565aad7d2e307d95616ac295998b5a16bc64352698e9a49a2ac2c5b1091e55e4ac2842d2b2f16b463855858b6216b4ac291390e3e1c84acb852cab0b16c42d68207041214b43969584ab2f0854ac2c48b18e155e62d585ad192155de24284870e5a08542975573841e15a2ab7c5af0b5632222efc485090e1ca42ef528383564a0aa7ec74d29f955b66468c8f0cea31eaa7ec58d29fa4322ab4cbbd1c39558eabc84848d731ae435e85eaaac3592c64f555781ba122aa4ac5f32929555600a802702a151d60089474aa9b1a642f5553f98f219d463b5535809a028c066444f8b6216b4227552f89ce3812a8cc0e5005532d62d885af1969544e2778d5aaa1b00ec71a8817082d542e2d885ad0136181422a55058b6216b42d785ab19ae10b465c55038e9a17226c3c44d1b0e3832a80ce2d177a357aa69c58f294d531e1958de6a89f))))) (q (q (q (ReplayFast.packedGroup 6 0x24244a586310e820f5c0cc85b101a61abc11394faa04f4c5c0148409002e103c1e491b912fe46ccb2e8155136647e44c5899b0ade261a3d8c969004a005c06687b09de71c741fe4ebf9d7e3bca42ed02720e60c647cd47b1931e4c1cb31885d223e1ec44cd8ccb0e9e0f2ca8490ff10a61ca4a9f47b1a4aa1ec2ad6c2f3124600a400b8909029e058409f83652b623c8292ac74f10a6087448a89510052007c012801707ae06344bb893911de265c2d880d305e61e621e0c74f078256b4784485d8e764c1cb31911f12a225dc48a893907ae063435685b101a618c41108029003e009400b88ef29f6265a412d255104a2172abac1470cfe55d2b32c28d056d598e31d840b081a039c2465661841a081c0f4565d8bce1a2ab2cc2050b994c5e0d09316a447150c4d8510181ce440246bc8d724290566a2a913b02620562257d223095d594e7e790b706463d8ab28d13b0a55592eb25832b2495592eb258f0b062a3beab25c313065a3eb2b24c6f10dce1cd2513ca270b4d591e9b384caa42f0f0c90b5629844a15c49015625a4fa168a76dc615072a0a82361c5570d8524be76d892e8c0f181c3048734aafb57ecabe5623aa7e0ff2ac8c69d2b2158862a18a4eac3f47642f5860d05b958565298a490a7a293ab09d559028e2a32b03c2d3057558160ef94a6998b2164b008cc4962b27fc1718b14abff4fe4afec135228557e62e585c92bef082439082dc998b189c16d4be78a763312562cbe706ca2b12af8c65f099557a64ea853f14e157961e491dcabaf125ca954ce5942a299c4ea4c33942a27542a08f12958b0d8c5624c0199ca3004673888718652e061b28b80aba357447a884eb1eb9574627684ef21a1573642c8626982f0eec60b55b9896e144aaccc72905b52f9e556836f17cd56167b184e71ec124964928a5095b72b6c4ea55838aaa168aabdc2c5051155e62d385a32aef15542894a1f943e168aab6c03b01f24fea9a0c5e12681558e2059582aab7311429b8c40aa7f082416f44c3881605b429584c30bd5546638f95b8aa27030ca3a548b8582028415c42898076025405b87730ef644a440482890baa105aa37c6f50c55514e06d82dea86f08942b885c08c8b1b5c43b8644a7f31a74aad53d1a0560c5c799492f925e3f3a9e7c55517214f1e24f9556a6d70a549aec6bf07494d0614888aaa30b01749e3447388e64612960c4fb2581156e309855b08c54c2e9dc86a908bd4bfe9e8881088eb029c23a845ea5fb163c0a952e78026107a960c65f250b1554265525986320cac1978f36a497492c18b83292109492e7ae83111e7d47162bd889a8f3305843cc876aa3070da41728ae2a247189489191c69c7b06341d981c484c309848a54e0b8a0a561a703c2c5298138060f493bb03c92c8e5968b3b164537ee27894c2945f15548884857854a3462429c3cb07f90e1e1799076868716dc9604115a53a063451787eb091e1e5408a80b126d507de179885710a61f7c3f28389070e07dc140834304b20b6a6fbc4cf02a631a26f2c2e9092a317a6e9c281070d37160c683849b5b05cc34e826306bd3656282841e9ae708cc0f44d3b808a34ea6b1c3d902c21e726aacad31a97514c5654d2b8e7e063c2bb92e69a0b034c8e24cf3875649140c6934099df1c441c44ccb879651b2664c31b1f3d221e1d8888697f7138c5fd4cc7a6ba19fcabd4cbb9722390a65bc96912ca00aa477c8ef11da00aa65ac37106de2b5a5b8c7bb2c392baeac9852b043604ac9bc492f84a63b6c84783171ec524b649685330a822bca496ccc90a762baa438c871125a323429a8ad6925b14cc4964871959a31ec29d8c828f77179431547b18bc618aa170c24f05c10a1e1b883b70cee0cd212fd2cf03c902f667b83df07c20f8c6d680bd1b2a32d43d88d2b0122371412f82af16e2379212fcdad19ee1eec682805d0f6202446e2825f1c0e02f46ca8603196a35cc2f8803304861e9489487af050e0bcc12e47bb84f609f46b987b1012237141858dd28f6302f46ca825f1c0e36b465a94c10f7e1dbc0588cf70f623414677805d28151ec605e8d9504be381c6d68cb529821eec3d88cb719ed047e07a80b6817b36b44978d2b017a03d468288711b5a24bc69580bd01ea341408f825f1c0e33dc79d87a50f5e32dea1c8cb6823f24bc6958dad017a0b9c07a8d0504be381c4978d2b07c60f7c9fb8dfb0c02047c438c27b1ae5047e2f893cf1e7502f64978d2b07c60f7c9fb8dfb04be381c08f8d731e7600e405e87aa823f0f8c1ef93f71bf6097c703892f1a5618041518de51996371413d8cef023e4e34705877b10e2469a08fc3e307be4fdc6fd825f1c0e24bc69593f9080a33dc1228d0519de01749c6877310161d54a1b8123023e152470091111a9524be1528d73055224bc6f2425f84be36b465d82a71b2a32d46638dc519974f94a128e0b065a352a663ccf707be0f841f18b7186fa2dc419d82791ba532ee6b9825f07be0f8c65d8d950c1a0a840108d5507be0f8417f4cbb9ae60e9c14082b7125f02c46b1425f9b5a33dc6f282ab1b2a32d412f8d0500ba0ad41588d2b19de24bc6b9425f9b5a37941558cf7056a0ac46958d7327f200e412f8063196f10fc6fb425f9b2a33dc12f8cb599ee0b146ca4cb3845208b44f24c878c0618920ddd1831d4e06ec7644c4d967e) (ReplayFast.packedGroup 6 0x3d2427690b092bf08dc2cc81e692b35734a6d495585ee0e924a8c63b2c0125265098c9a928f18c4472494383be24f605192749267017c2fe947687d71cfca2183ea92570edc5a549238c06246e01a88ac922b13ac26a90de920b139c27284d121c106ee0dd920c91fb094412786c1074923e61118221118123d6b22879291e715a42b186b50b4d23c61db83b516b923a6a4c83e891cb1d24a2448e1845e237e24b92ac91b7202c62847978e521c023acc3d5031e35822f3c0350f61103e3938700803f16c400f440d8eb201fa205c74f29d9102611980c918c10fee77b8f1906323c7a0a8c28105e255c208ac259244900a61ba8884804b0ecc903401f8c6a35b200bc0290812005c207801f0f2e0454479850f0272053c207801f08121e5c08a88f30a1e00941fd411591c21e5a012c1510816103c721801f0bce00a4204801702aa0c0c28683c70cde00941b083cd155d00963cb840b081e05442948207003e564c38f85cd0e5a103410a848d11e21c9c2b0815b0d1e390c0128905129226f44af822b03320bcc1a387e10fba4f6c3ea893329220ea408a40258f2e102c20781510a52081c00f95930e3e1734396840d042a123447885b10e4e15840ad868f1c86150c3a188e511f223a41ec86af05e652dc3ee87df0faa218ca488635075200923cbc40b081e05442948207003e564c38f85cd02b6390c0148409002e23f44e389430a820db44b4850d0a1e19bc09c87b711b627240a783c712b20bcca5b87dd0faa52441d491b30f2d236e00f840f081205442058529040e564c38f85cd11fa271c2a089690a1a179ca2b48538e9e214a2f1c6311bc9054600f85e70bc624ac46d88f5136e054491e83fb137615044d54151803e00a42048017081e290449588db1236178c2f388f5003e00a42048017081e26ac0a8814121ee3d842688f5e91b7007c46d8a4511bd236e00f88db247a0fec46f48f19342254447848ef9f1a2ba481748e18a7e255246dc93d138d235e16082bb077a0a82463c74905ca192a012c11511c1007e00f8947132d007e4c1801f12c224544cb401f8816564c206840f0a5208343938569035e248c2d18029003e009400b88ef11b6087c20595930e5a10342078529042a123410687270ad20f6438f8997130e25dc4cd85ad031e1ce43559231131e231c46b80d329f5248e014801f004a005c4b0859711de248c4bf49618052007c012801712c223ba4b4d223135d25864c58543132d255629e890492974a0c2d148df91be14d44bf49478a76237a49ec53b11f923ce91188f2926b4f248f3492b930614e446f491591be24ac2cc8914925715044bf48db8816103c46d49238a82265a0e1c223031e070a490c6ab0e7e1b6a48fc097007217dc302841928321ffa109c2130e69246602085f71a7a5192487c19f073912c62d785ad0961242e28986f90a1d24262f7887c91bf00a400f8025002e23ba46bc6330c6224acb31897690bf453c20c47b1a9ba01fa2a5c54b2781071e2fe81c6860f1c9c37f4169892e192a08ac169060e1ec44b48029002e102c207911f029e235c8dc81151242247c42f8e430a6e246a08ac23907fa1c8491f82810bce1a1c39b91b9223e237c08a89c9138e54b447e48df87760ebc4b04115a23e04544af854311d1045611285e70d0e08e406d96630812103c0c681151352274448489cf0922242c09f95c92405235e00b8029029e179c88f83050812103c34388d7124227444af8905043e04fc983894905e63d3479c856b0a2a179c343840f1366337c4d848d7874e005c014814f11ae242c48c854111bd242e4d985e70d0e447c48589550a8223a2485c5e70052447c1829307121643fc484490b831a087c09f8f3f05e624f44a586ad0e7255d246bc5e70d0e005c014814f23e9217e4878923110e242a3d8c169291e1e5e014801f004a005c65b430782d207de11980c918c2111c8ef416992d21ec40b483070f2e0ce4463856b2cc61034207933d223e57948d9936f06c21c743909359137e217c4e689c712be4c248d683b103ed217e443885f11d10efe1df88d690ab496492547978bce00a42048017081e248446f814f0a86150448f89190b2e1e5a183c16912d21ec4463856b060e269446f911f267a23f442a9119128d21568d6885510e644644a5893512921ab41d891e0a233179c2f1840b081e390c47a85371209269618395ce90bf150c4ac4307a60e242c99e89430a8625220b4c9690f62231c2b5822110be447c0b48307134a4c1c49a83b1027e063435681c30f2a22748f08948934b4c1c4a5430782d2447c4639663060d25462a189a4860f00a42f38339060e06bc4a889a912c216c4ad64951a232254292ac16107b2499c99b5119844215ac7a64169918e598c0b480d311e105a64638169260e23920b4d6632232447c0b4818d11d144662d888f082d3447c1ec8221121223a40b482030fd60bcc9bb41698bce178c205840f02b605a429488f4a04f1cb416d4939a23246b242fc9690f62447c46988c70ad6598c1108029003e009400b840b081e263c4bb898b12a223bc2d880d3235a063429c885f1306358c46dce431271234e1e591b88f6325a43d888db0c7e572c46947b192d21ec48d99026a1ff221c4725027a04e0fee2f38409081e1a1c28643cd846a0f341fd49bf939e25844d489bf13a2)) (q (ReplayFast.packedGroup 6 0x2a96066961c952b2a545788aa480e301c4a5046d98e7619dc1b886d9252a511287fc6830972143287ec371045a0ba44724d7b9af6079a87bcfc306363e8a87ac0e5005524ee356893aa1bf032c0618d2a9087063c91088431109435e28193a4a163149c98e869906050e5e1cb83d0a107049c0e5814ea01f1ad437f500d8b161734103862e9fdf040407f805f005e025c03f944d01753f061e781ec8f6b0144095850102a9071e3da81c69ec3197c27f912a9e9b00c49e94017802e587a79cc01726053c6600b93189def005c9a04d3b802e34ea021c0170085336e00b8cda8d73005c35c445b802e116a779c0172a99069600b81a484bf005c12f4ea5802e48a2713c017264d389600b92ce9c47005c9444e1b802e4b5a708c0172a4937fe00b92d29bf7005cace4deb802e58e26f2c0172919376e00b94a29b97005c9c147bd802e1ef26d9c01726f136ae00b93809b37005c8ec4d7b802e4bd26b6c01724fd22ae00b88aa8e0f005c383488b802e222a6b0c01723291ac600b86b09aa7005c8974d3d802e4452698c01721e934ae00b9116810b005c042402b802e00aa2f5c0170bd525fe3fa87f10fbe1f944bf445d8c4e4c2c22e934c9a1b3a947604cef8d9e188a664ccc91f15337e1e482c899670f0c0a742138422084a490c3b91241245627389149233136448c48c78c66231a5cfc3c525552d761d3964a967700ec20a4ae7877234aa543c0a12c99256e2f4895a92ab068c4aa4a458be637ea520c231196527460fd8d52939f07ec6d949cd83f637fa4e4c1fb1a19271e0fd8e24938b07ec6e549c383f6376a4e0c1fb1b3526fe0fd8d7a937307ec69849b783f6389a4d7c1fb1c35267e0fd8e22931707ec70840e3802e0b0c17080e2930f1d0c543498387b253ea4b7c3af138525b65cf9556839308a40e4495b8d36589a34bc5af0d2d1e8612387a092af0ea459d494f81ca58da49fc2232b8923d61b4938e91ab1aa49084793879e0b264ab88d5127e46cc164878785c21e1c17182e712dd1e1e8ff82e08593092c12782b90c360adc46288d5127e0b24117822d11e90b2612687931fc6093c801899f1b5602c446a893f05921e1c3a3874911e91e1e46a893f12de1d2c91e89c085930b84164894f07020b2c1bf879311aa24fc1ed833d0f0e25bc4a292771306123c92d89c08f0f235449f82e111be1e1c247925b13111e4e3c98957931623524a6c989092225d2494c0dd09111e4e46a893f2366235449f923d0f260ea43c98251049e24fc90082e1117e256c4ab82e3045a18cc24b892915da0dc44ae479391aa093c49f82e1049623044b78793057202c430d923d12da23863a388e091eb48f44b648d591aa23d249bc027002a053a46ac93f251a2352488c74d255d2436103835e91ab261c46a8251049e24fc900890d12220ebc4a6490d91aa0944127893f240224dc1d4890c926f0ed446ac8d5126e253c179899e93574fe488249838b560b841ed8251049a1d2c91d87f90fe2080c4c18860929f0944127893f2402253a4d4c577266d24a63fb887b0ff21e14170824b049e2b9c49492a693470ea44d1428587120a141c549a386c60e1a4cfc2e104a20934127900d203a0b147f7499d83f637aa4c1c68f2bc525ce2bb898492a7150c4e0493f8496093c4c1493b831a55d2494c61b01620afa142c2850bf523ee05889a885c324a4126824f29b60b8246ac251049a4fe43f1c5e90bca26e2339c2d907071c84104918085c30b8449489af13561292170c92907060b84ac589b711f6124c46a42e192520b84ac588c4867f14b449f42e192520e0c170833f11d6150c4b9433fa716093c12682d904121c841fe87210bd20944013824b002a4dbc1e5814f0d0e4362170c3830b5624a44d7824d049e1d2c170898d05d2254c91d87e327160b64396862d019e19cc19f893a92a70b844c682e904a2093c812837d200d0b86494838305c20944126824f27160b6439495ed12b523ee4d789a285c31d2c4d7825105d20b8491b923b0fc6254c47e899d0ae215bc48b83c7134d1f8e3fb887b05d248aa170c9af0496093c1d382e112a61e4c15c80b10c3643f21c1c9ab125226bc4cf89c10c6216c4128824d049e562c9c582d911a226dc39687210e52033c10782090ce60e944a0895707b20cfc4b683fd074e23ec4e282270e821f8c179900f07061e6219fc3d904a2093412782e90e9208b481290071fd20dfc19ec381067a0cfc8d749b7935624a44d789bf136e23424dfc9ab125226bc24b8495133d26f67d48fb5061a3c124ddd279246e26de24888c885c30944127839d073e083c39482e0936717a434349b18e3a48b22f1c22d0bc526be073863b05c126ae127824d12520b649c582090e42562c4d596450b9a26bc2cb8b70935f24a4ac5824d049e4e2c39082d9041226ac2e69645135e16345b849af9252562c126824f27161c8416c820913561734b2285a52c3a092c12786fb056d26ae390922d0b361eec5b8824b049e4ff24d4c61b2c3926968c687f307d12686b22961c9337435c7e083192105265e128824f078a4802490c5771241263e058961c931703243c949878496093c4c39645056d15761ac83570e3e15724c3c24b049e523c4c1c7bb057125fe677834692ef0e741028ef3073d23f60d588fc92d308ec44c496192c2134c26b8f4292c3) (q (ReplayFast.packedGroup 6 0x4aea475c5b3268d04be2d9812e91cf16cc95e40658b660192383c5b30e0d238e2d98d5291bf16cc89b48dd8b66442239ac5b30e69086e2d9821a91b7088c1d595af2411236611183b5134a24fa468c5b326ce539205bc00b000a02da467c8db0f492336a34846928b2203a465c18f2c51232640284ac918b1dc47a648c18066360440a48bf8a0e53ca45ed47d0f4122de0199365233e00cc02e807e83170254123805d031520f609481e1107922ce8cf8f4c916327540a18f12915f27944f1853713d1062e0c58e0690eb003c987484f81ea4f62423c29b0745210e022946a907b141c0ab48398a361e849f0939e904b0b0415d829507a12066022814e8f43146c8b045b781ee26d22d9c5b30b6e44123cfc22915a51e4e65a8c4906e62ae23c3c56f193a32442bb8b448adf1d2c5a5856f16851dfe56c856f15a11d2e2b8857d192d15b62b6857b161d15b65a1856d167d195617296088bb7017c2ed46499b363c622fcc5f91536150c5df45f98a7a14fc55145db8a3605fc0908547107a1d5c41985da8b0f42c40b6852882d31fdc43d873b0c6605a2298ceb51dca0c6476b4521865e3cd21f5c6ab0aee0faa19fc18f1351003600685310a42236419f8251049a0de49fc88cd0a7622ca19fc2c906ee22f419f83cb11b90cfe19f8251004e092c00a88870cee22fc7cf83bf0bf114c6290800d11b20b243c38377117a0f2c1de88dd110e22fa290c00d11b20cfc45983730a421e1c2a191e911a100364c98587067e094412686490caa0034030d3f906f10036006853b1301003619f85870c9219541b082c9074e23fc4758741045a0fa43fb887b05c218cc19f806104fa192c29880f700ba003232ac52106e20dcc47545878b0e0b843c382e7128a272c1bb88ff23d2254a2c3c5870c930b2432483cb16e119261648023002a0f2406645c1a04a41a418c8f968b0f0ce419f8787155e0de4290454f9d623b1418c8ed4801b0cfc030800d08ce0b24128824b0a9e3e7c7c58eb106363be40ee96448a9f00cc03f87690ee21d5c404945b293e153c18c9021086e407a2a7d05d086e415a030c25104960934030453184a2092c09e452184a2092c1a0d03d1f1a0c6480d433f8bd21a1c16486f70f262682141c22f01fd09063a3864a836715dc421413d9cbe4ccc73840619fbe3dd418c8fec801b263400688c5092a25d2006c2c9074e0b844c6800d04820b9c0d98061027906ce17387470c66462a09ec98d027a0904141800d246a52240d982e105ce521c2a6854f045e0b8406882e708421d1c2d582e10c660f6c128824d0c9644b443f88750d1e147c9ed919102b60b3c1a0835f067d06ce120898d027a003417082e70e8e18cc0d9924e85070a0c16441b385c20b240d98283934e0f2c4b541b3845e0344173878501fe0404017874710b617042d583db246a522404b86490a4214c410181b30b0e0a0c427464981a20b9c319864910ea46448da82cf278220e48b0464985ce4b32120c13d0592237412083cb1181100e259852884830034170898d05920e9c0a2c2e500c104f64c6800d0e8e16ac170863305920e9c1ed813d1192051417289bb247608c462f85790ade1b1c3fc87f11196233c43088290d1e3de4210851f26aa23320a2c8c119be22dc3a5952b117d04f6006898d048208bc3a382e10806237c06882e70c66192443f8785020200bc43a91911052314c2be82c9074e49740a2813c8807100c30d82e10afa263c8ed440385c20b9c31980d10e8e04f4927861d045e216c3c2882926e2040407f802f246a025c89f413d8592245c1e4896a80c348ec3fb887b118d00364c68023001a2314013801d002a04f465b400d801a0b241e4964516e100360068793122500364c6800d00c222fc20188dd0caa22f444388d88cab094412693f9119a22cc29d88d888070b8431982c9074e0f2c3c38b1711810186164806107960b844c682e7035e09441258023002a04f449b84031e423be418c93d10dee2a92201c13f11d504f617080d105ce18cc16483a7027901864c6800d080625d417082e7035e009c00a80611366053c3bf890680c316c411082e105ce18cc1ed8251049a1cec32a818d0d5a1e7c45880610162587430d87672522483c43f868f27b6056c1a0835f12811e7e0d785e9004e00548f48377029e1a1c3bf88e3110e240a3bfc251049604fc3aecf331e420c6477c4655835e17a40138015029e239c343895d027e19dc79945f9829e4f42201c027003a008c00a8cb704830b244c683a705c20b9c0688633027b484c47d9240801b00344cb8998801b263439d88fd06f60b8431982c9074e0f6c1de878711f2003446488cf118216c406a818f0d5615dc54883ef104a187c3fc87f10fde20a48c8886124423de495c85f90279003647e897306f6009c00e8023002a003465b413d8caa1e82006c2e101a21cec31982c9074e0904909924123ce187405980b50ff21fc43ca87851052464409e8847236a0b3c02e91d70f7e00342019489115d1d2e47e88cf0ae2063c16483a7077a265c46088dd0e961ff48fd83272c510a0e3bd80ba828b4afc7bc92b9244a4f0441088190ee21d6ca06853922c101860c682210b620b8406882c9074e0f6c12080ff0f3e1df43bf91910fca208c8c692b9244a4ddc95f8e3d037e0a0c03082f50aee05143ae881b2781) (ReplayFast.packedGroup 6 0x4a3e10f928e9f570cac18a8faaa8070d6cad28d3ca8030f8439a919f049e580c16452bfa57e09341ab50e18ad2159c27c85a689e70aec1c682a089bb137427990e0a7fb144420f438d85760e3416053ed9f6a361485753e39b0a594a9f0cc5707762cc294bc6ab252d4f7e2d385a30ab2144a944cdd701ae58f2632d28918c9337629d8cdc9c47569471153d98ad213e457553d3878a44ec48553d185e606344bf53c988120f425f2c9030a552ad696b8ad695572bec55a8aab15f90dae1b58be485fb0b2417e83a2a71f04c410d40ab81561862608cc490cee312a59acb35076a0ebc6084b35966a0ea45935389834635b29c1cc9d17e6221c60f530da61a2a2a94bc73f252d4c3657e930d15c94e063a288da971b2f445be8bcf110e2e3260bc7390cee1a9217ec29505fa0e824abc957182d4dfe34f8734a6f334ac2955377854a47243455209818e0304695922b2c9e14a40998d6c83a7074cb128516845708ac55c52059692328ca958c22815302a415051f9a3f24824902897485db16ec17653678a1e04bc90542ed989a15e42bd8b4a821b0b141764107821a041c10d406984b233dc03492f300d5332609c8cc8a6cb197c09b40ab8156117a062c0bf018a00aa9b0c22307e14d6647f8688a69b1ad439a53478e521c0a9a0c66106bd2bde57b83eea54f1c9c9535337834a158a999c20d015e34f2997c4c9114d2c3e1d181a3161e0e7a993c3e11a7a00ac10d813106bd462e8c5821a83a7145c28981d30ab2168a2b6c56d192231fc2ba8b44926f24dc2f54aff82da2bfa48cd02f206640e480d903712323e3298cd14322094c5e7c890570632407a987c3df04354c2ea008c82a6134c7488253038a5a44126c4cd2b1a7a1a7a302c4310055026e302809b08d23624a344eaf90723aba807d00f0b4d4bd6792832f20992aae4438aaaa5af2b64558888715514b4e6d994caa59f2ae4624853b18814b3601f8ef897ab17c45ea4ba197423a028ead1d527d944660c081851ca5354e88c8d53064a3daa95fd19f06b54af628b8a9485370a6c1c69273a33e0d7a601c2af04fd2e061b28c0295272a4c1b98b8095272a4c5514fdd91fa09fa57fc4b70a51130ea5c84c31aed284650885a2810f021c9394a9f953e595c5e747438e861ce46734aad955a2c0457f8887156d2dde2f985f716ee3f728fac3a50d7647d27b8d1af1ee12eee2fc8bbb153e15045e74f039e0624bca7b9434a57701546d952b591fe240c28952af85a609fa956d5fd22954aae39782170a594a9e30c8ef2a53f1aec1d252958e4e4a52549c36715254a5630c919ea5231b04a88518b8032462a947c13f2b294a2633b8c62a4ff2ae42a18c48a4cf082c10c810ea4bb23fc3434ce38ade338a92dc56f175d49660748d60a49f08cc0f3524b8e4e0e441af5241a8060c0a915c10b020a086a914c4a309012a964aa8aa4a44b467c39a52238e4e0e441ad4ea580323a92910cfbb24233e8418d8efca41f45a4252520da2ce161a279c4f312e948264ba84f723f1481e30486bb0bd5480e2868a949d4b003c7524343868617aa45acab9116a31228afca5313ba28e447a8a1a97cb2f948af8c62943b298c5308a1d110e28b2900c22b13b547fe93883a523eb1afc2f551d98a3250ca8eac9a906da2f828dacb6f0af22d9a8d7c4ed09de13a4872519f8d3617aa457d3df115d465635c81a50acd463630685eaa31700840ba5179826e038a8b0d5592c262b328afc36d158545561058219022d38461648e11074544fe1fb83f904124ad2773d4d1299d3a6677380f901ea3a6256fcadf1d1d44de12c8cf711f20d5430385ea91e723cc2d04ea580363a920f4c20f041207a2897c1db03a2086a895c80722f1448e0bf84ad233e020288ccd531e09445e855832f1e810bf617e85ea96232c4486a51158e9e588a884c6eb11fd440e24684a4a1ef23fc2f550b1ab7e376a810c3271f8533be094802a999333bc6644fdf9fbe050c0a389d29fbf278409f89f89ef347549fd4f5f8d621bf276bc323064e3e7a762c3231f2d38f60d285649b030a5430c4d7b8d7215826a9c323064e3f52677c32f27a1314e81c81b91d8d1ea63d485d518a5337e8aa8cee996b17c42fa8f72977f4dec9fb47a981f200e43d48bbe98a703e404b915f177d2fae6958528977f00e49c64b17a7f62ccc3b94b11865e3d52587c8f906052bc6301912295df0f9c5f54aeb8d72159a090c51b024219449f187a0954b069c0154a9b86520cac7994a918e6a1bf41ef83d093cb2794191830b1e7927967a3831720f5272e0d1802a9377172c2e4820726fd26a61b4837517ed269e58892a4934b05ac09b485590aa43dc77f438786ca0e1a35ecef326c5115e22b86bd2ae6123214cc299034e4a7a4d0c38d227526663a6928e80d701bc035821a932712444f245b7806a16da4c7c50927452606295816d02a925d64ba89811ede13c47af498189b2136c7b1497595de3dc24b9c0a90435184e111836f2a6d1186230845f0c261592445c88b0c5516ce2d9818502fe3bf22d9ce6303023942120c49310f60902038c5b300e125ae2d98d7a92bb16cc9c449538b6655f2303c5b30c0d25162d99646928316ccb24493f8b662baa49bc5b326c1245e2d9949a920f16ccafd49038b664d9a47fc5b3265d23f62d9910291f716cca4e48f98b66)))) (q (q (ReplayFast.packedGroup 6 0xc3484248e791ce59ecb394e998d621bfa720ce9901f203f472048139d92411407b8e748c47204c3114973814a25cab39c8e72ce5245e0948916aa5b006c074812c95ef1cfc57b53339d4e03dc7964a03815a54b23c8ca030f2227ca0a4c603029145268a48416a4a708549994c6398c6494c5614c6386e60dbc631530b862a0cb479a525386e22bea581c14b039601c40154afd806a01047314af38df6494a459c05d1165288e5798afd0a6e2c0a29fd30b144614fc29e8ad6ad0f1a0c2f54a278a26149451356858196030c7115683920e03324bac975205d2f962f58ef317c94e0659f8acd190630fc60c813f27015a067d2830f1f9d59feb3f8325061e3982b3fce8d061639aab3ed0791f620c6485b43a1a53e0aa41d0567b852a17aab3cc14b0f79337e2f88cdf0485474656a89dd092a2b2a88cd11923a1557e37d85c891a3144c997955f11a12d5e29d8b56acef04b4181566b9b0a4272a91d66b20f5474e21d9102a35f205c6284927924e46bca91904c912f474c44b9034aceb467c1ae5673a56217aa513c5130a2e148c5135671a33e0d62b37c4eb09da3d3a66eccdd19d159b61148aecacd7431418c8fb4acd30c94b33c30f1f15445e88b8faeaa470c947c753e1825a0c128d7c92720591936396864c98770ebc1dd8c3aa1bb379424248b99172312a7c0c3a9076e3092478c8f127c10fee1fd8f81062e0cbc8084f719ee246ba0e3c51b038d422e195952296232c447df4a5b94b6278429d8a609f975274b31962928964b3a5f3cbe719a532f651c849518792966a258aca8927124c52c8a75092a32f252cc491092e2962775ced906323baa627d08b1f952afe55f8c4f0a6614ec5664c4f958e14d462a4abf98ba2afc2a08c4ea113437418c9088a117439418c908aa8b71d5ca2d566398ee31bc29d8aca961b18cc3188b0cacbb30fc1db8c84aac7051c0a18a80a67f1e343094b5da67e49820d3c021034e086a42acb5d10a924ae4958c4b07762cba495c3b5125502ae21680ab2ac5592637586e1244956c631d8432a9370834a4d55938e423a92aaac2c903ba55528ffc1a323fd4e3e7c98f752b263e2a94ac3e1025a4ca2673c72d2529330618295bf122d29e64a49648892729e46738493198147e6ad88ef892eb36147c6412d825a4e3a46ec8dd02a913768fc897509ea1372b2bc74d0d1917e62fc8b8c9f131f3c1754f819f023e22b29c3c903d9593610290c8a0470aec81182c0ac970f2c1605649a40a326a0d3c35f034e5152ae2c7ff10665212942d4bb0bc24a12794cf292b8a4172b23d31d152959162618a94ac735904330930f826204b498783009daf3b5ca3256379e4640f418d901aac470ca4b1154859f263e64a428f8aac532b54645853b193d51bea3786f52811589e28b8597282a4cbab12d45f2001588e18b901cac3f3e3c6c2903e9e5f13942768f2eac270a8c89f56099f2e2ba48275601a05e13b4791514fa05e3e348188fe1229e527aafecf8d1e460c5c80d534d8e9e4d32abbd5770a2d23feadf88feaa6f17448825193a32654daafdc02b2bdf0bec1af55ed808e3652a6ed4dd007e00ec75355e3903219b2ae7d5e50b45572ea04862aab9343745748fd4a327464c528849318e93b5e76b8ef9064a3cca1c1c48707061212ae2c32f1f2556c61968f9ea42f08cc90b55af862a0cac7d44ec59d8a3cb297ac7890c55408e14683d09f2b4bd47c74a6b9f2a408c18c9060903304ac40c47a988d21ea24efc12914d5264e4f3899313bd56b624384852692082410a873094232844289559d871a0c12ac9c8391f31562e7cb95859e5a0cbc834557d871a5152abac9dd15aa125c56949378b3a14323aeccc90eb91c363868936aae7181c31552aba5560d0a912c3e1244954b6662952caab7553c54a555989c20f041df85a2816f1dec05b554da692189aa9fc73528a63b6aa9bca4f18e6125464c41b383662d1aa96d3b909c24fdaa92c52d0a4e05b496055118e5a1ca43368de4a29f453ca2d54f7a07a3c8c27b902ea49353dc9245509856e53ee306862aa9ef13ac2739052a3073fa482c90251072418a613c20b03c92d965d48c81187e2fb48c18acc96a7125c24a8c2693ff2d4c4ff849316c953966cd82dea9bb3b2c01b8f26a9732d1c59e84911689333e01d8ccea947467c71154a1994631241dc8b48a93b27749e0ca530a76292a997c5170a26162c26641b39942311c0d98c92a24b133c9974119823244949e0549b840e079249dc3b1127505a617481688eb3088c3ac4017a90e005a8c1c2292305097e164825e91171824445538b8be2321a87fc59121fd3c669c58f18a8bf00eca2f548d8bc257ba6d5d4871b5522aea4388aa8e871d043a144578c6e115a14cc0df053148d624a9234a90f562c006547d811a0224047800d0055261e2a18986926b088449a5255843e4952322c73b0c8926d601a89b4803f0f6c00f47598b5a1d62a3bc3bb2ae91e661ec8798a30718cc8c14099848e0262909c2e92425386e1288e1aa8cb3c8c7c6832f207951662a18a5296cf2d9c5b0853b1515515e194832b1e9d512605082a927fe511601582fd83460bf27b8c4e51ee146be8d79584a8873e4c7ca8f751f2e026c7bf54339e4e3e4418b901ea833556c6244f7189d63dc29c2d0571f220cbc7934d539aa64e129b2c66126c9) (ReplayFast.packedGroup 6 0x290457142fb8a2a43fc06580c30c52003479c8ffb04e61124006837907c2467cac88d3d06be44ec17d8661005601b4897920291ab112426188d4a1ff18a428a800d1e723fec13c8273079e112487f8dd7003250f4219959106f150f62169104a1ff11241e7800d06f2467cac8919b2b6205bc1af86610f2e167454a4ffb84e610ec1bc8ffb220914561398515001a18a41e290ef9e720de4828d19f05f245cc7844f69817a36146b34b01ab9a4fda28ac27904e6003431486b10a2a0ad415586f70de60de49128b011e7b003479c9581220930d66bb8c351f2135de6c290512a712c060a980551602065431e875d21de2a5261ac5b71cbd29c6b4f8a70966b2e6c3ae4515801a3ce413c86290a2a547c59a9687291a215259acd7706f114561bc823f04f200343148d772d0e2cd479e851510a92cd61bc800d1e7235dcac086292d0e133c11f827904e63da43cb8c35166a50f48c9961f10b2316259acb35195530d615b84a5087630d487f8215236b4ee42464f6990ea003479c95810c525a1c13c82b7233e0f8413984fd12825aac1a68c350e6256c42244f3d84f20adc0068629233e0f8413986f5128221541a68c350e622c4442c91929aef18a41399591152930d615b84a5087621649fb8dd70e6202942464a7b8a4e2a52512c68d282a0c045124a359696309463c8bf9031a16c40699254944b1d74a1a892f0c7e15ac4eb80f51a1a361427584ed1d59275e4eb8fdf186a060c5008a7b146a58445124ce9940229eca958a349443275c2a18a20987728845394c35943a15044eb4b6f915635dc0714b2b9ed23bb47ef40e381c60b6218dcf3d1eaa435418d9080964f30ec5b783b1165515fe59383af186915ee8da857b0afe33a2b4acb8d2d1b2ecc2a18a98a00b5a34b4a4a758032375a518d0051b0a3dfa510ca751442221c51849d793ae27a44ec888713d5145689d85149ddb419477680f51d392a7629b854315395b5e33b88ba973728545cd85331e25466e8cd82deadab006c99753ad82a61d72675c1b327e2334e9d689f4917722ec52a4c6b987e2b3447a8bec98ab33ac63582e914f529865308c5505d2334ab69c2e9187d5b464ea854114295b3e28b850d0256473ab66c9d506f2285434e8a668fdb1fb43c856cba07e4134275961ead9324acb0f56c78b8655caac6d58d2271414607b8e7689b7414482b84db20a5454e3139152a2031aa49dc91009ca300d401f8e50a99f21d413452d3a9a24b4ca675679829a59e2072c0e504d15b162a18d54ad87030cb60c0cb00555afe18996231f155af6024915d28d6049c1ce56bba2ba5ae6a8f8125024e48aab5bc6eb11fe1a22607c6a929b61292598cc0f075e2cc2b5acbaf05ca326232ac6551ff95ace07b8e5ead632ba498b56af9f3e2ba482b4f3dad5e3cf41969094ad5f0c4c18a8f6aad5b23c44ab90e509b95aae79c86b10cd95aa67588d851d955a9e7cb904f1d9e401c48f905ead4b16747e056a3a87e473c092835ead434fe454a569f942a14dc5cd5179a81249cc1bc502785b2083c10a91789647083c0f2c20903c92c068138b2295c313448284ac995c227ac56485e316015a76af4875c97772af4a8a82e5177557a6af48f12ad3711e425252d3829605349695699a902459c2894a3785b622ac16c872d0e52038c0948a36ad2f038c16e55ef9f362ba482955eb814e50728f2d5eb16712cd659a91e5283214dc1d48c1a965b1b0c0aa8d3d02520d7a591c8ab05b20854af780e2926f44eca31893728d50e6e1a6834f0736084c10d48cf919e090a4abcb23165a255ab4acb4b07622c92b49c0e109195a46335850c95f3264c56e849515f12196319886498af17cc62b568f892619dc52b568d87760ebc612473d8e861cf43a38ceaa1eb18f439a40e181c243d2b2ccffd1102577659783af181550f659a8ffd092e577451c4eb99622518475c47978e421e5a9d6ca51147249ac504440f8e3e103a4fbc49113ed44cea4c8ae2987330e4a1e4fdba11614aa75ccfdb226528b6194832b1ec51b0e00893ac8ccf1b9c33386c293f328ec4fc83ab1459399e73380f71d7159260578d2a9c5f13ac2698e2eab5f03dca38554185921ac43804fbfa63e2fa4334934a9957433c6c28fbe8737086c1cd93e094c7298c33b8c5519a629842f18caa969b2d6459889f90bc62d3266acd3d06bd315e04a85b694c7315c66a8cad0bc6298aa54cc71192612545264915873e0e7438e9658920b241448a5145a28a52a28f5c5e318d930b68f58c57075230b24cdc71f133543ae8a18a94a1cb50ec5c89540922b245487284d321d555061cf839d0cce55027d5c1a10ac5266e393872d068506b67d5899a826704cc0d645df87b6177a987cb91296644ea5adcb5b24f70c04adf895c96b70e8c587820f2b7e59da5abcb5716b53e163148dcb2c912da69d880bb012e3e12593cb6907622c9a8a4c51322ce21527edd5af24f53eae7d58fdb062242624fec9ff13fa12545a8508b8e4e1cb439783429e0b4c3c1814b119e0a2c427eac85522ce229a782d08b1faa0cb47824bfd946a0eac5004a9797460dcc54b495383b607444a94621a29218825f1c6b90ad10d9e1b3837106c62ff23d8c03500ba1ec21b3cbe306ce3152b45d0af09be42fab44c0f520553cde8168e8f01ea3b7a764cec9064e0c3c79b4ec99eba)) (q (ReplayFast.packedGroup 6 0x6cc28b8f711e26331cb5741b3874e09e41b0813907a20dec926890d0876172c0a9821d0412133c335850d0912053c253802d03662f2c51896a92d4e35dcb598f78836706cc50a8ceb11764fc4a54959513e924360a9866b0a1a597c266483b85c20eac139800d0c563bdc9db84c705560e9c13c861b06c215ac41d85c30892243444084cf0b1626345e5958b14625aa404a8c34931b144c25389d519ca45347d388bb19d606cca549297197922064408f131796562c51896a91aee5acc524490d87a20deca7984cf09fa21d41bc91430866119c6728bcb14625aa44c696a71aee4f0444a8e6690770b841d5862b0c122f149db94151076112489c82050412082c2448607121a275c28985232daa10ca4ebc5a50ad2148c438490d90ea0de434e843290770b841d584c7055609cc006862b1dee24345e2941504f2123c24e843b0b8a275c2c5883b07a20de41ef931d11a12a168738e76907718ac30485ff04f213f41e883df0c0e0dec1bc834f12aa053c01696cd179628c4b5491d70f7e44a441d87a5048652124ebc61b1e263da43038b65069e4eb2486c4cf29e62206b688bc2898f2bd41d5c2e1247a0b843a69231121a0ad41648f3904e60b84469874d07561bd4330865b13ae0de21d5c90d04f20ad416486b105c21d34380862911a63ce468a87a327461634139861b06c20de491290510c5a564426388a7157e1704a4c89e32d9622041d549e394b62b341748be6921b0b844698c67001a3ce413c827305c21d34314836106f2467c48686f50cc2275e50c835e921b00343a689d72abe00344eb926902a61d3431486b1233e3ce482887010ad624349c049d99bd64c9a486d5912272449448649d78e9a18a43589225233e127421d90b113ae0aac37d82d9041217324ebc74d056e1c043d1828f05aa17140a98deb00aa4c9a49fc2e916b20eae1d58c2a91cf239c4ed85411485239e5fe854113a60eac4ec45c196ae2a12176c53313c50b8617082ed0b82239c1bb82b50c5650248d5871f04720f74a0a82c9018e0ab415989d725e656cc22492b122fe0c0449f885493af032415a82b3020a5aecb3b88548b83170417682b505c218ac5e293b70196030c16482b313ae0f749b7823504e60ddca048ef70e3e0b2454f844916062a5454e9148960710c47d39258953f0b2421d84a526c612340708a95029645224ebc5c105da0ad415682e10c5618249a58bc5276e032c06182c905661d4c1bc940907c209ccab98ef70d3a0d3c16489d708922a5442a8a9d83aa2c0a4ebc2c908761294538848d2d9603844eb814b10a9275eb4e8c2d03be49222e0c5c105da0b8415a82b3282a3454a8f95cb06ee21e618188548b830bb4170837907c21d4c15a82b32ae6547cae5834f10a90bb647382ed22fa123ca6894ef22ca03ac170861b06c210ec31593b706ee09cc13c86090c1a502417d82b70a5a14a41e4868f22ce49f42d1853f099e17042b7925b21c6338c31987430c8621e44448c17193917066278ebf1b0a3e1c7cd957b1ef90bb613c82ec85f70f743158ffb0c1a0fd415b42ed84e6239c1bb82ed099e0b8417d82ab077a0f242e08449091e50549db95cb094a303c180846714422f04b4a82e72d5228c45359317235e2cea2e0c2fb0876239c1e483f5077a09cc1bb800d07ba0b8431594152b96275c77b830114422f04b4a82e70b8128865108a7399d229ca4ebcffb085a464a409ca9f2cb62a74551457f964e261c2bf457b9c82204a176c8e705c209e41bb868d0c56505430682b7077a0f2418081530b4e0bb44eb875c85db169c0a9868d05da31342bd85412619275e0a9868d286a3afc07a89d6a4074fdcad650ff801a18ac77b8a709ff7505434f957295eb09e4a844a7580da03a24cbcc590eb926365e58a312d525a9c6bb8f751f224df472f48e785c21d4c1bc83e12ae60de434e910485f75424170c2e105f61b9e1e5874f07fa081415691e3236246cc68a82b3040e0b2431483772a3e0bfc42a86e71e710bee170827304f20bec1e5874f07fa081c16486291e725504373d68703de197c35ec52b15290d0e16493f7015a511217dc3cb05920f743a786e71e721bd41fe8209040e08148d891b30c520bec22486bd0e1a0b24858834311ce29d4219470da48e441235ec44910b2464c35e90f1086621d458846bd82a62c4217dc2c9087643ba170c2e1078a265c1398ffa85c309e417d82e1079e102406492888cd7595428b42e18e1a0b8415a82c91e7209cc17d86290d7a56cc4c696870a1a103c3358af4931b455415a82c91e720ab4a6d80c7018218a44c6863d2212103cb22498dab6603749238a948d7b1c3417082b505920bec06380c10c52042c082843b0d7a2a54b4385172a821c9446f47fd817a361468e470d8de21bd417082b505921ac413982fb055a536c13c86290c360d8428a862d032a5b2c536965885c309cc17d861b06c2499c08994ef29a2123c24f843b21fe0e9c15586f70df61ba437994db0e1a0b844b2891324d62632386c6290c7a3ce438689030aca1434482856d18fe1ff4a0c50ff85f6044c21d849f29de499c13982c91e7243fc90190b12212103c9815203a8a61cb43cb934106f143fe16482fb022610eca7792670c521bc4877c70d22091456912837885f70bec28a800d04e60f3c7fdc62921dd2506858894095c7) (q (ReplayFast.packedGroup 6 0x24fc4738eb723c924fe4fc893f16613ade0a9867b11ce524c7a74abfa536098c14782a704fe0d740468d3c8b832afc1da85c09d5f3abc799831f20993abe19083271e4928365068a149d37285478988b12b3539ae816903d065a3c8a386c2790e192c4609682fe8ebf0f7421a84a5220218ec9a6470d8136214c10382090ebe123c38691928ebf145405b844116211d3eaa485268a2b026c00680b7243e0144a3387b50c7e1d3c1e4814b23664edc5e2862b282a1d7c304860d0a2a4d2c8c98e6b05664dbc883871f1d2f14ac8824e6b87923ae23a7c09b0e9e0fd41ee80b7079618ac303941528ce01440a783770d3e10dc57f4af5ac1a32723a7c0b700a21d3c68a814e8e9f02dc028814f024a2bd405b809b243e18fc3da800d0c521d3c7ed91049ccf1c4c8dd4e4f9942125463c4cbd997a311a720d565165d38e652a89f50aee29320cec19d015d38de1f0834f0c0d35de1978e5e99d7295462582e91941332607e80f91c7238dc1978e4e9297252c1e84c2da9620b740f480cc8637464c18d4b09888202da541c2e91611299e6168b2300a6287c3af451581c23794244409b84f202dc28a8437088233ac31594150c121834533809b083a2a0c15a958b16b24d3c68a80cd013e0e8c182875c950702dc675862b0c1a00342209415086e4edc86e82790c360adc1d38379263a178a33ec32f1f2d026e53380b719d618ac306800d0882505421b93b721ba09e413984450a2a186c87d841f056e004c1d3887101364c7479683031991026e04d8d77150613bc33e8e531d4e3be4ad78f0c9aef292464091eb187d299e05b8ceb0c5609cc0068ef7086e299a675c0b7088210dc0068f3919d63f9c6554ceb84e60de4314959110e1239e7fe82e911cd178ea4e9629259e178cb314ce99e1a0cbc7ba409ba0163fb482e809b20c1338e5aa84f913752d5629385290e3e54f2552caa526d51e8e3a686b10f45227e07c889e95933a0407b8ed0951b10d498e4a839592150465149d396aa150453f89d31506178c5464c5598aa15045644b5594022ce45b585e316a9303e1748b2e8ebf003421a96930949145605b8051083e133c21b87b504e6110413c827d243e00341bc914319c60ad41558515276e18aca0a8c0f0786052c9a7830521fe2d643af4c0fa8d6303a28ac6f3079e3ce428a814f28d65782671c0510f6a107c8a184cf086e1104671862b282a182430682b72a3e58140a5934b21fe2d64182918299c701443da841f228632ae93491048f7b09943de4c4f8d322602626ca53186b312464f85e318ed30b621a9102838f071c8314c2b8f7a09a2607c14f07a2049c9ae4bfd881e5aaa5f3d0411fc6411c41c901c8ebf39f47cb905920ca409482f8ecf20c600cc02f875e96d33a14921906896cb04ac5f540b784fa02da5acc00d282a4edc86e919296af22ac16c820f253d2cd61de82fc946321645184b27ac52527417492ce961f03842454b039ea20cbc8684ae381c21292468c517093a170c2e2858b11a12af650182b694cf0de450a89d5263a299a54fd0891f8d06960d28be2946b0a3c0714a31a2a62542512c813115e0b9c55949e393c62afa1cbc3d107be0e5a478c8f11e26331c82649d7aa2a2b8c55e45158c521ba428a4043801a3454021498dad7a255a4bbc3f50ea524363a6923291ef51849fc4881ad6a311241dc03300f5131eb6b8a14872f086c1cb873488ef143433584cc87f711dc03988f724490bee455927101c50b864bb83a30d760c0a05bc2e1016e0bec1d5c0c918cd0bee17083ab016e4cf400682fb2b960f0c15a82b10c5618249db95d3282a08dc1398ef707f61664992850d060a018426643fbab960e9c3158609276e574ca0a861b07f6529c916849d08761c7caa784c5120a3c4c53196ae87f7572c315860d03c20de444083e108765b1c98e834f16690bee05b83ab0c561824306934b05c24edcae99415001a09cc77b940904f20adc06580c3001a4cf417d9169269e1664335871f087614349b184cc85f730ccb658c2d2492077c5e140b785c202dc17d82b518cd0bee05b82e123720b2411d83ab09464edc5e28273251624a408b8087089236cc21995ff06f106ce27d93bc816f0eacae582e1016e0ad48dc82ad075609e4139800d0c563bdc0d9951f0a2e091c78996ad2d9506ce17083ab04e600343158ef70c1202dc68a8bc5056a46e415680b104f2547c68c824705f606cc49596ca836728543f68cab03663614b6b8fc285f746e4123843b0b860becb6588f112ae589c98e8b0e85f73c4cb13931d2291091eae887ed178506ce7de90d11d2e3fe42fa828a816f0b841d5827904e606cc1bb91b90ba218fc17d82ab077a127421d93b7282a0c0426390f3107628943ae843b125e56241fd84011b0a105460382471a1a1ffc40480f5012a02dc3aa483b899e2892263c5190ad60e9c2dd813929e6133c2c584fd15fe053c01684c717965aa498b94c31b0a5712263c4c7131a3acc4868eb6898f275c2638fa510763f124ebcd85082a2024402877b10822da49a185470a8a275c51a80f50cee39aa4ebca552b2a29324c6cd851dd524367578ebc90773ddc41c8fc8898f421c41d80f5098d20ee74d83191d11131e02f88a9282608762e994f50ed106ce26382ab05c20eac13c8273001a186c3159415276e2f142ff8ef71076) (ReplayFast.packedGroup 6 0x572c00b4ef7a1f647bc15b4eed95722b54775c2e913b92846223827e8113022450881ec9da30d645574d598f0e37b2508d6611c4a030c09b947c939728442d340a9873a35644e540a5854202a4052918a9d93052c3834eab81ea3aaa564ce5701ea3aa22e0ceed0b822b225f2cbe515293afe66390aa9d7b41ac26f90729d7310cc2244c5798ae532243cc8790a513ade282940e9d5f1a0c79c4e9b861642722edc4d70bb52bd69a285b480874f2c021474b8e962bd21d0c6bb074139aea4394e49c97009c8ff46678c12199a39ec5bb0e7933be284958699d3032490b4c2da90e3bda606c25119dd2e96127918c848318c412042858e220a1219ec3d706792d4e127944896631cb49534ab78d724f62533c2af26ed0a6e127829a9453094489b418b805e062a36cc3b70db127fe21d807493fb16d4a3588c293ef0fe4afb83f6926f264c5a98ab690f3083410a96488fdb27fc4fe849713fe27dc4fe470d9c4a07aa36fc71f24291b260a6814b0055170607e80f91c95166e5498fd105ce548218dcce91fd9097e18183010262478a123c2631de9007e9f6968b2189005e00b809b2372091c2cd8017016e18ac306860926962f1404d82350a2a0f749db9415003e0acc13b826b00a6594c591949b04be299c9f0894f0635007e00b851510aa005c2cd862b0c12026ca0a837710f1005e2cd9415048e1704153862b0c124d2c159870d002e013c9db801f03ff09bc51b401fa82a518411b91dd03fe095488381eb033a06240cd947d02aa4d3c8b4849d0e6e1c7c1ad8aaf13c6275445d8a15098e1f4ca6a90ab21963a540b08693110e30345d286c90306007a0ffd41528c2186c2b58937141a275445d8a15098e1b7c85581ff07622e943cbc2e71451005e8ee81ed1646166400b87ed0ecd1c3612385c1054e166c315860926960acca0a870d28c22cc42cd9415048e1704153862b0c124d2c159870d28c21aa43cb4b31a3ba2f2449bc79313c51c36a0a8b23002e4774598470784b233dc38345c18b6a166ca0a8247118651840948be92672170415b934b0e0e1c9cb4246539f762ba485b45c1855a54222dac5b50ca617048108efe8b830c8418f8f0a8b6b445ca2b8fbb065a3bf22cdc2470b3646cc04d459b8e1a16d415386a90566091c8d283cd001a23c42e0804f13f228dc98f82651c4a1e5c11b859b03d51e5e2529193126117060f6859b0b8116d62da800d048e1c348d289f9268916d638682470b6a166c3cb8fc1055a032c61648f193f22aba2dac2470e1a469446188d1227616d43549101055a10b4b528a948e1b091c38682b311e208dc2cd889903d63f040cd804f02a923c6123870d056623c48f7859d2d4a103c88385011d2d23c638682a70566091c1e6862911e2013c5e483cd1cd64b241e681af0b3a24dc8838e39257e2aba735c1550252049495f8aaf13c538e681c90011d8e40f48178a45012a315e01d92fa91e30f343b396a50fdb283474d470d848e48f412383cd11e1091e62b8279048e315c386862b0fda50541bb860910f2145442a4c578fda0fdc10283f90e3a38e415383a328da4edc12b82b318ae1c8410482471cd61d9c75791d309120c6a757d41510f20c149568a249cd70fdc1048205015e0fe438f800d029e04ac9bc91049c731fb4a3695090fda51b4a0a83f90e3a0fdc1028d15055a0e8c18288c298af1fb4a36941507ee082400b4bfb88761232588d66b1f5d1fb6006824701361fb44fc8b311622095c04d87ed28d6473c137932896230034123809b0fda27e458888d118b631644934b118fda091ca8f81531e7a542255fd207074527e655f929b260a1c9c396860d24491fb6123809b0fda0a9c12b89f916222cc65e4876696232abca358bc913c527e655786a9094a464c498943f2c2d1fb6123809b0fda23c65e489268fdb091c11f809b07c6230c3f688d10d52039c1468b1091a312948c98d528fdb547cb3293448ecf3abc735465386460c741928f5c8b8312948c99616873f204c5598767115d091e8dc839f01361704a0a800d0ca60acc15382570c562f149db860913f2494c123457b9d9258ca123d29b07c209ec1378ef506ba1c7c2bd844111a2091c478457ba272081495889570af6567c3f6902c93f32abc43c913112ae58ca48ac71f1431194e2e0862b0c1a194c04d839f25361e4ca3287ed898e1fb48554653873e170432948e790f22152329d4150c561834329487986060bf41804653856e345443c439f873e1704a8f827b2a110e7e1cf951f01361704006862b276e183447393b710ea547c04d941517d22abc48a8957214e003415b8f3704ae465471c439fa43e547c04d85c1282a003431593b70c12183432985c311ce2fa4557839f12ae428c80990ab1d1e427462b8ede8ca71704315860d276e0034a8f809b0ca6239e15b8257287e1e8e137925306ad194e315860d0c12054c27e921f099e50545f48aaf073e255c6e79077214a42ac84e8edf1ff6194c09191d9167517063a691b70f26026c314874d0c3600342e082a704ae1e8c47349e3a05a40f418a901a91cf00340a991ef1cd63a6c35488e7159a278c84589f9127e439414c937893f33d0409f8b4c91cf054c45395d121ca239a2e0c74d001a1e8c04d88c3124e18a40068153222e3a6c98788e7051a478c15b820d21f63f6c5fd85c091cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eec77287a921710e4613086e7072109868f483832d1d074e00b82b101d2131c21b806b056a161c26283c9077a47a40e9910504c2548422280728b0f548c6a98129243e01443da814f0b0e529c882439197920e446728ce31e25131e00b82b1098e2f2c074806b056a0aacb0496af11de3b5c192830f1d623dfc7c88f8b012a315c2db81af1086397a263c0e9002e0aac30d85f9098e13141e483bd23d2171c3f68a5709261d0c1b98af9126e264c2df85bd113d171e35485c6898f17e4074801705560ac41d3861b0ca6199c26386e78d5233ac33b8c4c8ccf03a400b83bd23d244148c9931318b619dc96b8543193917e6074806b002e0ad415885f92b9213141e483bd23d2074e0e98d528bf3194c9f684eb215d171e2cd8c5b144914569f88924898b00344788a0c872322ec33a8a14803f007c89d952283a70c940e9830f10863ea20e9c32503a63aec53941d386e60c9433b8ebb13d503a6ae5806b0136174400b8377077a02dc15894150a2a0c0421b8b5921b101aeae5806a81132f74a958c0880d7005c15881d301122844074839f04b233dc22083a70c360034361815329e60f0c0eb81cd00d60e4424e922d282a507438e94610ace47b448284c513f228746358c34898b09a48a58870873f0f240a940e9802e0ac40e980891422110415a82ab282a0e448f4849d01d206bc1e1916929d2075c0e6814b029a518439087232d2e30ac8a58ce51c7259a4b5740e987221274a0a80170562074c0448a1104b233dc006947310ea0e7ca9d8be913f20d541a980e92ae6171c10d439f872212740e99473283a21d400b808923d20f441bd84cf0562284412c8441056a0aac1d3861b001a0e7c4fc88f10dce194c675915f0cee30d21cfc2692296178a1c8d415002e0ac40e980891422096467b8441091e0ad4155861b094a1aa4262875317920e440d783c303c2075c0e68e3928c223f4631914b0e7a0e7a1c8c0170556129435482b103a60224508825919ee21d41c8826906aa55ca262c3c9077a51841c8c87504d2452c8824089811202da0e9c01705620e9c30d8b090882572c0e983910bf21274a0a8ed7127e229c2628f710b1e199a262cb91098a452c4978aaf2cdd24fe5308acd14c60dcc9f18fba8ccf005c1588ed705560e9c30d800d07a21694948866713a6229c62a814722ce19fc4fc8a0d1e9d199e5308acd14c654745a645f98722074c00b82b11612572c15584a50d5257a43c9946487232c2400b91e9077a0f240e982b12b96123c15584a50d522a54a8a8c5b1dae288417385f883a7005c1588b090882572c50882ab001a133c28b941503a6199c24e85990b860f4449f8391229624bc5578d852422194a1c8c25919ee0e44b4c89f906aa181c87a493f8a2e162c289801705564cbc8d08e4a8ccf12943548bc91dad074eae582ab05620f241de91e90a26145c3339579094a074c3548a251dad247e42195e291ab42dc18c90788ebf16ac2d785b119611b9e7638f8d200240cc48f902e8adb15f452a41bd87961bdc04d4089903e1452039cea11de203d48344017801a005c786807307c615b47578689221202248f78ef7083e0b4c023827e811300342b680171e1a01cca3688f107c63abc34491090c76197c37a81bd0112054c91e84a523261d7c9f64089837a00342b680171e1a1b84039946d11e23abc34486611126197c37a86e7011a02247be8961127d1b9e0de800d0ada005c78686290dc201cca3688f10dea3abc344865f07c6442431d8661112607bc13f82d3056e1b9c91e80c30196129446a46e79efa24fc7838a7706521b9a49fc93f162106f6006856d002e3c34370807328da23c475786890cbe1bd41f191090c7630e43168661112627e4362861b054e0acc59589a3091e12940de923d02a52cae12b826d25aa409c12a8152837b07b40de94931fbe3cdc7fe82e9226506f67548f411e963cd47a18f491e8a06f4a4b4a7b809205523afc4a523263e1a373cf0714ee0c4479a456d9e1a005c05b80730dd61bd4006856d06f23e1413192df08824fe42e48a948adb005c786881f00e60f8c37586e10dea46cc8dc83fd040a08246d586830cbe196c88490fb083e15943af863b008e15b48c98b2a80e71b9c6278f0d0c52005c006807314f63e9487d841f0d1200443308dd7257e08347844a7b8bd61114341827f2afe107a039c00d002e3c3437386eb0c521bd403985eb0d06197c3309143257e081c4ebc5cd152901ce00680171e1a313c373946d0dd618a437a8aaf0bd61a0c32f865b00e6111c21f85c914f501ce00686e10dd617ac32d865f0d06186c13f8f691a0201cc87a848f2212149c24e8a710c5a275a373cf0d002e02dc62786eb0dea1b9c1bc8fa521f6107c34492df0022197c6eb8f09040a17348754fa59e1a18a40069687002d2af67cb904506523cb2373cf0d016e313c00b86eb0c5200341ee91b907fa08242f58273088210dc373866111fe2af42434c4f802e3c34314800d189e5a1c8f74f87a18242bc26c90be989f3c3413c946d04ae0acc15380170dd618a437a800d0bd609ec13786830cbe19848e49671155e268c6278f870b99268e44b8a1b1472268c5154f8784161274b5b4c4f955e3e1c6278a949f0f25847898f7da03640b41898f229eef40e42de90349ed309fc03984489e7b008417e82a09e1b) (ReplayFast.packedGroup 6 0xb241bc82390e61194e06380c9059210dc20f964f1ada215409a93fd0b462adc35c89590685185606482c9091e110421d96cb241215fc95e86e70ca510c600e85bb059209cc30a948f0e0a1bfc74c837928a61c7c35e87b306f20b241398449086231623d9c0c701820b2420f84f926f2316235ec0c701820414085843b13b1185613c801d0572031c2dd82c90d7a185411c83770e630ff48b89189010e1c746d98b53166a178418088548c2b56cc13c82b9018e09cc1bc86151406189c580894f1c3518561bc95b30c2a09e415c80c9059209cc2248431257a272c3988c58886310c4aff8d6c8d7b09e400e85bb0c2a032416482730876482435e8377257a45242d346bd84f2007421d85bb0c2a031c06082c904e627e41bc85171a7a58ec35e8bba8c2b09e415c80c7059209cc2208437083e56ccb278d6d15fe185411c837707fa462438e8b530bc2239a30ad5b3018e0b241bc86bd18b116ee00e85ba8bb70b243a68e988b77128c97992ed237208ec2dd827304f203241bc8615016e0ab421b90fb19c6247c2e592eb09f2255c3d990471cea3c942ed90408c2b031c06484a325e608ec04391b901d60ae448593ff0c2a264c4ab89551fc639d47c7904d00ba1f0a4aad1b90592128c11d80871ada57fc3d9490b85720b243738e1b074217aa3d9ca730f662ecc29d8a988f6729cc5d54731a8a60a3439687290dfe0d7c50f83048537532c20480d713a5007613c801d0226110402a827329de10ecb2784a3137a02dc14d948f06f24c7435e899727a62a5235ec0db28a639ac537872d2bf50a6e00e811304f2110405b82bb094653bc4bb829b04720ddc8b283c9077a1cc42ab853e8537007408984a312ee09e422080b7057626f402a94ef04e60de414d86bd071a492c14a8abf24491af61bc897729de53441e8823329961cc406b8db32a7e0d3c52b89a485370a6c9e444cda8820b147c487b2803b09cc13c80c9056a0aa4a6d8ac315f200741bb83f5291e0ef49f584cd087645fc513853e899b49ec49280eb157e155c2d38f711e05007657c8ac304e60aa4a6d827906f200741e289552b661334b50834f0d791336ad9890b27a6145c9fc835f0b221a6c52b84cc92ab10ec98e8a95056a249407584cf27a63c0a00ecaf9158609cc06080c716062c1c97995b312aa00745068a94960f0de421d964696070de406485170b46489c8824af98946174411d84a3010e56cc979827325d62552561c441086e2b0ca4792eb26120de2561c273088256cc21b964f25e6031c20f82a929b609e44aa837707ea0ef49f5915924f6253486c4abf832a1d724aac2a901920de41e8924b074a25541288d6c929b44145e08aff080635b44b6894c94e758a417292ce94c713042d247ed9d3a3f4c58387ec8aaf145c28992b50b46155c259937e894308ec06e84a1022d298661f8c8105ca2ea2520cb031f7912f65208705055a3bdc25e8f3894af1d7462c84b7177528362188a0c9427150c5094a4189f2107a51fc2e5176928761a58f04942b127c8b74a0d9a56593a4fcc0c101920de469e93df245527aeabb93b88d7b44ec35e49e5a01e16824e9cce924bd26f605b961c8dff1c8439486fe93471adc4c9c74d0dfd24fe01793fa926f2d1c1728b0a8dc732ec8a542138dda1b8c109492596ee3f32482d64f1209247e1648abe920b571c99348f18e4a4be2467cea11cd20c6474548b993ca26f2453cbf5110e308244fc71f0e4e4b1428486fe9087301458e857717fd1fb645487c30be243b23e1c5f51151178e9db85e28f530e34a0284f28e870aa4a7745898372162239ecd6d021d11ce5208473044e28fa391c215026e0382374c43b26111b9e14a82b88ccf0774a8f4653939617aa2fccf81117111ce52084731585178e6bd87868b8f00842dfc4b726f1161e98e920c8a2b0c4479044c784c62162262ce531aee3a12246c42d21b911ce117920087f73c94b118f8e86cf11842b141bd89e2136483740e5839a053a00fc01700d606f437486f3078a1bec31486f707960f3c15a82ab0562003400f84410b92039435489f9232623c48628fb5063241ec98f8d5281cb1e4c2e4800d01ca464c1b3872d032a379476b8f77123e225c5274367886e4894245820f041208642228fdc81cb10dc6ec84c51aa6548c0ca8916803f005c03581bd0de60f1437d86f707960aac158800d01ca17241b386a9232623c400f4367802e01ac0de83cb05621e4c47782618a2a4fa2072c01700d606f437486f30df618a437b83cb079e0aac15883a70c36003479c80e50d5212942e6820704120b7439695270bc5039650880e508e6096467b800d244a240c134850d120a444c1b38f1328c903960068a1107f6096467b80e5093a56fc955922512062abc2868b9b11dd0396508848f001a1294072819504c249244778fe718b60d9a072d22501ca1232130c62d19a62acc909941883a7526453f40e9a09e13b4796406bab96005c15882b500d603a4263843703a613149db82ab04c240f476a87c3201641847cf905d18a200e44108771284e111474242618b0e09843c945879d8e40048188f8d206617d401c8469119d13167cb8ecf20d240d482c85f50072090c3d5876f284e0e462228e7c83a7005c15880e9098e10dc9db806b056a0aac1d3861b03a60e4426291e90706464a1c8c391217a)) (q (ReplayFast.packedGroup 6 0x254c847497b8ee63eb401984410f6a425421b909701fa424410ec51b00be22a410e807c92a71dcc5748fac92030dec9cb47cb88821dd6089801e8ee71dd415882af0546426c76e902b202209ec746802f01ea4fec3b991291c0e24023bac7751dba0a94137827920fa40ac8088ff1058a1f2c4fb855d15251f2e3ba8edd20560a94808826f1fe20b14842827920fa0f9c0258b9504f241f451b831f1e7d1dd63ba827b1d1913361f3805d28460b14266897b0f951dd64a9877494070174a6f4953a05603d4017827920fa09bc7f889530eda1ddc9c68a032125254e02e80f5005e50824a7d41300be42423bad011005e5a249fd87750f9a421413c907d2056508c480c26f1fe1233ea26807a916315549dc46218bde1882427c445211d1d3e047801e8e4709dc00e45d59f2a2a6c8fc448981fa29421e7c57b079b4c2cb1a8f4e878f2a5c1b8836f15450dae064895286bb14ac16ac2c921be526a14bc2c925a509566cd963e839343ac1bc4017879e005c0e482cd247a14fa0f7c43b0a5a2a520e8cbfb091107260e883cf06d6441c12a8fc1002e1ecc96282bd079a09bc13c82df06ba1edc1e381c925d22a820e4c3cf002e0dac96283cd04f20744883826f06ba09543d982df04ae09ec16486b123823f040e482bd247a5a1c0a58aaf052e07bc015894f05a90f361e7801703a20b021b5c3cf002e074415e8595277224046ca859d0d121bb42ca856b03a20f3c16486b1002e48f436281af058209bc13c827b079a0af41b582330812539c93388fe86d71a2432d92e9118e197c2ea88cf0e6a0dac31d8b0723261c8a1b5c62d05021d3c1b596148bab175442c95e88bab12948c98a71109e175486788b1215d17562ea88ad1dd200ec723484f9dde430c4278e9e8bab17543008a0d1ddd29c685d90d311630f9c55347239cfa419c827905f1dd253321b5d419156646f41b592d1175d18162479193085a56b2239d01b1fc240dc41c903085ab12948c98a712069074691e81d10d0614fa0e8c3cf059207442f5428381fe0a0c23941efa1ae4de20e8c3cf002e074496282c90186032c91e92e9220a076e9b185c70c0907462ce92e903be02c49dd81db1a320f3c00b82b903a21674164923d0bd62b0c3308a8705aa2c420edc1db10a6077c0e886ed0b3a032c06483cf059248f41378279054a1a2497481ef118e197c33090271162238c3918b11a25e437c54a48b1955e369c4588d44839303240e440178c520f3c164923d002e0324047840925a658f493394ef04aa0374378863d17c9005e1e78016860f1c7c1834b07894a10ec8804b03803e0b020e4c08f03912be61088c2695871bb487b4a41a3de0b02516ca2d14812afe02e85e295431b0c1504a9f987e0ea460c484b9bd60de226dc84b083106f626d81bd1d79295e81d8ec72c4a40ba513c4a3002d283604b8c5693f300e49e294c491af18c43198bb690872a24871854306da210a257c3dd11ae237a1cdc39b1e09000e328800b0006137c257841887ff459c9bd83fe93a7428485290a7285242724e5c9cb13a52796ad093f891ef560447b49d98a1218fa4e9c49d085a3e9c96d848a9397127421687212b1926f61e1925e934b077cb5d4111811e04424aad23d29f1235e4aa83dd008a01248b2804f00220074b25940911ad255602880b6929b0f74346801c8b7302dc2dc4027802a009c0aa4941888602da494c4fd2731247eb628948918f56941ac86610bd51e7e1728aa1118d08c65ba8369153108ae115879f188908ae118822a92170aeca45829307a1239e8178f8d207240f42788d84919f0f843f6caaf1b4d1f0e88590b309a6431a3d9c721268d1cc61e591148dd3023c93146e7825e4b0235ec58b096640342e687272aa5194e39a834f12b9178e01993d683d70774b5d41c9846653440f5401d803a044c22080b7003a09e42f181c90b730f2416041c9803a5344a7785e3047216e41bb811304f20b041de948f0946072230ac5292209178e1bc801d0bc61ba408945e3803a319a2ddc5970e09072630a8ab4803b00740e485bb0ca609e41648049019202dca35921f0f6a12045fe85e30359194e2dd8273003a09e40e482c90092032415c915d10ea51ac501812b034a1af48dc91b10b46194a35ec0490192457409582c910ea51ac13c82b9140606940a995b306f20d7c38f8727113e48bc50f86538f0e06b22ddc01d01925aea25ed5611891072600e80eb03ba456c0a9915d28e621d4b5d84cf0256049c09282af056a072411c837707ea0ef4a4785b9245e09cc25e8507124a16ec6aa861594f2150c9c145bb953e233c6c2941f00ba3dea25ec0eb0cd60d9c21b8787129a1fb20e4c1dd05524574093815322b60de40e48273135510c64568f9c839308ec9178b9d0e3a580a00ec01d03920d0e5848112803b072400e82790581072600e827304f216ec0e482c90192031c05b82ad088210dc87d94db25e656ccb278d6d06863ce425e95b5026e4ff44b6866512810d0e31593b70c12287c9fe813510a907262dd80b1003a0b2413982790182032406382b908621854a4787050dfe3a6435883790ad6514c39b871f1a7a1af4ac581c90c4e253c1a141c99252583c6aa81c9297118562188279003a0ae406485bb04e6185497995b30ca61b9c1bb87530e62279426796c88e6337dcb6446e7818e) (q (ReplayFast.packedGroup 6 0x397479980fd1e9e06144f384cd0c823dca533c033048651c43d2849528b527ee8bb8cda93e7017c45445e3830a178a403ce5d0f5f1ebc13d8f0a8f5f11147b18f3304ea3c5471987a50f5e201c7b989f31d5a0ab478f82c5287210fc7b249f3900e3dcc2228f631e6638cc3d5877904fa094c2238f6b2ada3c7c15585b4900f11147b18e330f56201ca5f4945861617f2266c2b3054e09bc1588f331d5a3c7c78a8f5d01ea0254266460b8c161554a5d89fb0042251437893b693c703dca8741a58022028c0d24993a29628a477a498d87ee54641fc490f84ee4772478caab0ffb0dcc5c047fba03a4134187902c8f872cc42e3472b8e56547c13c95e48e5709e4118472589ca2b821cbcfe31cea01741cb42318462547a2a5d04b2006411c82190491cea40fc2a5881712110e5e73a904b207e0b362f785e68463005c11882cd054a0abc2fc890f072e299a118c231055e0df63c9902c859b08c415782cd205a41341be830f20390df615282af001a01243fd837d0252012498f830512b60d9e0619472859b01241b392ef06ce0acc1578397059a50fa1cbc12900920e5c98f830512ae030c4ad4397854a0abc006804906fb50fc0e580c31f7e3b2495894a286cf0abc1188218862b207cb1742318462547c00b8cea84630984118951f00924e6c15286c50d520abc0ef81cb01860d9c40f8461062a0e5c764837c872f207c071814b06fb274c3e1965c862b0a9494d8aae84630a94130804903fd08664f18309064217f2108cb37150627ca105d0771fe6429441c909e835b02c439787330e56084447880bd012208c410c8d1d04960a94157820b035a0c544a182b306fa186427e866d0bd50df6152872b07be0f8c1ee82b313260df445d8f1312ae19fc6fa437d9b5236ec6d28d8d1b7236c42f9837d0da22bc218ac2310e4a48c2105c20b04621c940ef85cc84334e9c10883df07c2094c57a820b0e4a08c40ee82170e66086439783dd0b9a0e5c44c94f2846323c411882af1a3a06b405e8211177a38bc6c24231835a085c39783e307ba08c45de852b18b108c605888f1012208c46d283151b5108c61088dba835b06b40ee82110e561ccc392872f07ba0ad454841ad84221ff411888f1016202440d647fd91e202f411884e50ff908c64c682a5016223c4048821119ee1cac1ef872507c609e415787010462369c6f18dcf1b2236fc36982c506fa2e4a118c2a519ee0f7c1f082311b7636946c68da906760df43698bde84630a9467b83e107ba2a5c19d8231058a36846c986d315dd2a5e2fe83211b8508c61f083e307ba08c45b9498d816223c40488dcd04f20abc6ee83091bd923c69d382170e4a082c3978441227223c48ce8a9491e3085c10584410e4a44e41f0872f07c60f74280852b18b21fb2108ca9705660a94157872b0e4a082c10883dd00922a8c42780c9273614242e688f10aca26346ac4aa3952e09e410b872f00924e6c29583e107c60f7467287ec95430f841f183dd1b9e2b6c6d44a9b811e09fa54bc81f152e02f43fe84e509a601249d793991c512a5e267850b0ff90b4e14782d30e5a4abc12b8e2291f333541af80c729dd049e0cf8fbf0739039609380e48de73a5418c8e86881f167400b840f056a1bcc16484410cd6145c43a8d6c8de7103c06080c7056a1bcc15682c9056618a404792f326e62a842f546f3811e2a6a207c59d011e1bcc20788f90e9a044ca77843b260523e62ce95410de7005c314859d011e1bcc089926729de48c421d844115e619ac0a7801521dd167654b82731546127c37d86f104b233dc164859d1e7209bc46185b511f25aec8b782b695471bec54b82c9011e3ce4137928b02264bcc15680c123c62a864ad8af4952f023c54b8a9b816e00742209154952f18a4a478a970df60b243788597011e09fc2f582b32c360a9c7f394ef24ce534424f937329b659d431e895d155e31644f14a97952e023c13f843b2c352a5e21b80b6873723e41cd4a938a5610ca543c039276a3cea538d4550b6928360948cb3263d0a2676f9013051242724fbc21f2b6d266e259858b26f5224e96c889292a7127493489cb10e10ea6aee83b507522c924a7c5d106f123164cd8526909f054c064801725ea0af23e5cbe30b4517f62fe8a7121211dce07b90da8bfb1f2c7f8884f1d1a01743b98fad006617f44a9908f118a01f43b487570f421ed484b48c5909e3a344a7909501fa40aa427c953109d17f679f85fd118a3a3422284ed211d23162fe84cf1e7e231484989f7211e107c008801309d2135c84c9285212d27de3e58ff100ba1dcc7d689f71e7d23163e58ff100ba1dcc7d685fd1e7e231484789f78bee050c2f348c58f963fc402e8f3f129e425421b909128d2231440a45fd8ee63eb42fe8d85211d17f621b87731f5a3cfc01e894f212a1f2c7f890910bfa018c8158d85211e27dc2f8909b088a3a3407e807d10aa1da43d79441055640424fbc7731f5a253c84a909120561f2c7f88d85211e018c4bd84451d1925ee07e88a8929f254c220908e8f971dcc7d6897b1dba09d44a9908f129e1eac79d87cb2135253e815897b1dba09d474680f50ede29c44a7497b93ee25ec8158a712122017c3b98fad056a426c2f888a901fa42542208a0c94e31dcc7d68437141b2ba4847497b8ee621544bd89f784ea3a324bdd02b12f6) (ReplayFast.packedGroup 6 0x976b2b85ce848b0f144d142218b0e138210cc3db10c9085e146839d041e224a0d1c2c9051a0a641d182b70346095c015826501c5074e22389fe835b572c04d410d86de3d02054c279054a092c0258db30256036408180dd020a035c10780a9055e213c285850908c21f0c75c40a98152036c152824b009636cc0948105042a082410782af073a24c41fb80c904de0d5c086830712ae2abc7f99077202642a41628641171e0bcc5bf410d820a02a415780db054a092c0258db30252083c1ce820907ee032410a80d701ba0364498815304de0d5c09580eb26f22abc21981ad2c1e19547f99013213e42a4320810c835b133c2ed8957041502a6125804b1b6604a40d682a50496012c6d9812b0252036408180dd01ae082410782af109e142c28480c901520fdc23083a90a9506b615780bb84321fea048c0910882024421b80bb042e1cbc1f183dd088a45542968ce4817b08848a681d281774e744484091848a0b2c05d80910d9a02c40d688568123364c04882b707a60af417a9425144d02461ef83dd016206b40488d1905ea03241d440bb859609146c683e307be4fdc6d88da9017a17ec0d68d210076025c3f681af01761de43d5825d284a0f8212ec25d01791fb66d483df07ba0ea22fdcda907be0f741d48af90162215a165c80d0fda17ec1658279144e357418f8dde944f0f7c1598a26901b1fb416582451be209e415983d315411fb62fd8281048a297468c45fb850209140d682b7048a2034a128da907c3369413c83091b4d0b2e14082450c360b2c0d682bc8597186c1408245057209e430d8281048a17ec16580b101220f846a48dcf061a370a1f0ccf7058a0f846a283131b7d0f8667b83e107c60f741f3831f16e60cec6a145fb87c20f743f642cb857a091605e8245059617ec15783d305620a8c54842f584f2363c17a8d90952309e41f083e307ba275456d8d271a8a36446ef8143027e517a2fdcd1901621b3217accf707c20f8c1ee833b0fa50b2e1228d3f05964f946dd832f064e359c13c8da68597369416583171acd0b2e6d28d3f04f20c346d3425d9c66359a122c0bd101a09145748d66848b33dc0d6880d1a420ac46dc94251b4a09e46d3833b0546363413d8cfb00ba097405e85ef0802180c2fd80950b6e00ec67683a7061e0bd46dd80f319de0b2c1228db484bb0974a6042f59ef20bd458b480d835a1b361e983dd07c609821e9c08f24cd0b2e1f083dd1589091667b82cb048a0f7c1e983e107ba1e7c5ec838105ea44b43aa86cd1019289e1ee83a715f20ea250ac74926c1121e070848693a73b4c07b9066934b13fc9d2497b8a161a324a8c0f501fa3bba039c07301ee03f476a48d182fe39d243fc2231a71047e017811e8f8f552c3e346218c660b3a0dac7410c9506c609f83b5066d04762f586b10c0e1c0a02dc0950bde16dc2008603036a06c401788ad0c4221f44da873b0ffe03b489494c10c66192c43f8203023a016c59948cb89f2107c00880132509222e0ef96b9131d201ea4580cc84bb446c12e44c38bc2130a3e7c05119fd167637a859c800717cc0014255835a2692127c24f04a91ebe01a91848b8f004c2e3440f8e9a103a1bfd48122f10cf61bf833c8eeb1afc55241a787c2069a3a3c0491539009e0138b2c8bd30b24b3944c38bd2130a386c2c90e191cfe0d696ba8e670e9cb5f471ba3725562035c4a300d51c0675a8ae91dc11ad62be8747031e1aac46586410db9183616081ef056d103e35a95a886870f6439c86930e350aaea2e86a4854f014428092188443087c110822313b507be04781ef09460a9a0f7c08f03de0a9e156811283df183431582a7068607bc399808f093e45bc00e8a1083df023c1a182ad002e0aac1539267003a53bca68827f11162e9424f840f0c4e1c0438f81ee8e031c0448188f28687023c1a1824f29f60a9c156811324ce3ce48848a1504fd0d0e15683428def036c73542898c52007c0478289016e110437b90fb02251bde20786f70d060b242f54289803e023c14486f7056a103c08984cd894614fa144c01f011e557414482ad02261334513853e8513007ca4787930c52023caae85eb002e0a2415980c7018209fc12c8cf7099a054c20f88ef0b6a1bd488491c90cbe06544a883a92856274a266c01f1d5e103a144d48f011e03ac08994d1056e11049b9826f07523fcc8169013058a0a22244c0db1b5510a6a398c0c85df0bbc3a4873f19410bbe623873b189501f61778f7300fa3d8c21485ef082e20243b887af1cba1334785842904de09e424444cd80fa2ba47b144cba78615542f08475099652ac09744899e2a46147a7442980fa3d8c01a8806884f190424442ef80fa02dc7a78f6305de3c2c2fb801f01d6023c72e818527a90bbe03e80b70f5e39742668f4e80fb0bbc3d78e5d086e3d9402f84411ed63ccc07e84291e1600cc4bd807d0ba61da43ab842708ce11a47b394110ee910a6220961b003d0bbe17784371eca11047b587af1cba3ccc21482791e1510a602f8cb512f50bbe21b8f651e9e1ebc72e82ef1e1600cca1387690eae017c2208f6b1e6625ec2e98cb50616109c21485fd08ce11a428c851b1ece3dbca0893b70992044c93488d085df1ebc72e8f4f030a11047b58f3301fa02043b687cf1522044c1598f730c820bbc15783e71eb92a462208f6b0f5e)))) (q (q (ReplayFast.packedGroup 6 0x39e04881c50812579402b8017031608943a984a529d61aa407381d1088249744f542258316005c02b859904c1067620e8054831707140c582632bca102412c819d074e457c1e186c300ae225c15782a9044a1aa49a79192833b071420495e50316098c361826504b2015c00b8ceb290e08c40ce82d7076e22d216bce8f214603f48af4231846e16648f992c72d8207b20cec0910d8607143a984a529d61aa4146895d24ba0f3a0c5c23104fe095c0e29487033a389400b95e5059617e4616862b10b2015c204879303163a3c8548427214653a4130c4412be9062e13f825710b2102460182a312be0b6c07194eb232628c408d90bb202e3fd47718e93218610140c54231838a005caf2827f04ae0b2c2fc8c2d0c5647bc3c9868d198e117474a90cd1fee42dc60182a308023b9407190190236062a0cec1c5002e579413f8257059617e4a438c2d0032528c00d805701c60a8c3c98adf1569015e0e295e5002e1024a43819d04fe30b412b82310c560b2c2fc82d7051e0a8ca51931f0fda015c00d940704c219243968729062a1e4c79b8e8f2152537c84e47ed838a521c364845d8f261fb216bc1c5290e28dc16c8e270d19067613781c50812067416b826304b2579400b880d074e07743c9915f0d1a1172406c80d05a2049c15c92f515e92036936868d15e91b0e5628aa713523baa31cc01f057911766638a0a85af024413280170812521c31d82d722de117412b872b0d862f1401588eb0579117631d916f0c72005c204862b2c0e199c15c419d838a0994a438e272cf21b24764863b22de067422e8f1b1b351fee60f8b45253a32723f6c68d1d7d1f0e0108a348dbb1b7464047bd85d23042397c3d10c560b0236ed6d3149109863de8f18844b354c9d988b884432d0429d8a80838b0714110822519422f048f491b9193e0ddc1de88a6844b08840e288d3178108860e2822504422ed4469857c844308941108a09038a0984585933d0af909861308b87077a46e42bed68d175d0986aeb8baf23d22ecc1bb888716e9089611081c505ce09844fa872f074e0ef41e58a2b14aa08941bb8a53110e286a112c73b031a1ab48f48a4f044a54ac2be86410dba04fc4ee472f84420b9c0e28a5313ba46e4b10472386ee332a130c221038a4cf4ab38a528443088413081c5291e19543918b4a8cab03241e48655121e1832391c1c504421c8c5408b49077a2c944438b1b06ee47a4376472396922a048dc86ed8a862d1232ac3c9052d08860e2948f0caa2a641109287265a1ad61bb8ab48443523c56c8ad70cee2b5431981af04722b4c1129353220a539c6aa8acb2a5647ec06a94af15622b4421083bd044119560e2948f04c208e410f86551766328c64f813f077619d464d86b5192a326c65181af220a12cca738a1318ee29e44d386cd88964a0a33ad48f19464a1c996837718462fdc8c785772a36325232ac1c504c245640e2948f0472150c64e928f0a76324464484b3244e2fcc4438c1f29ce0ef49418627287509861308655038a1896048862523661a341e495e50e46183232ac1c504c20324312ca81167e2d24a478b4b0cea054c346814300f9098613085e3835e054c2df868d198e01f22dfc1af027e558c56642e58d1a01f2130d48f038b16fc53081c505ca09844b485e2838b0b940e28a3f194116fe25e82e50a8258b2172c261038a312c94688b4838b071445a85e3038b09842518261097a023c08980b1019216fcb168229126e00a41dc85410ff229843ca84810ad6162c0e2818f19260b945d645fb8b8e298c29545bf84c24a2c11d808f022e035c0438cb71572259425e92cf0a8248bc530871f0b7d178e44084bd0a8658ac5e045dbabaa31222e7c01305ee500a231c6ef1cea118c729831f065239cc13c8e5e89b3171c8824463903e435c37686eb0d8a39dc7408e7f09b23a0c89384130ffe200c419886b0b9e44d464386251cf639bc2ff80ad08c5173e73f854926f635c4a318e7089c313ac276807c87c3389470043df910e2daa145c129131d087614583df1ea208747ad83e11dfe17c421b84451ea6396402f85e304e63d02145cf111e4a0f7c7a884411eaa08747ad83e11dfe17c4270828b1cb113861ef84451ea10f861ef8f5107c208747ad8f25088a09e472c8f4109c23d5432080fd030a279a270c4e107bf0f7c2e7454b859217ac15086bb1e790f7e1ef827b1cb10f7e5748eff04f208747ad85ef10fa20243b8803515d23bfc1378f1100ba0f7c03f43e18a960f847a885cf95d23bfa2a5c08f1cb208747ad83e11ea203ac1378a031e210f860478e5901d608747ad8f25088210dc7aa92651ea6190402f83e11dfe17c445443e19e4a023c72c80eb04de0a9478889331e39087610e8f5507c213862208f5087c3104400f80b70b521e4c7a0421d843a3d44247801f15d20f8c77f421d891e007c1f080eb03de3bdc04784f91cb2044c7ab82b31dfe087421b8f5287c30b247ac83e109c2007c04792f3022635cc87d8289276e2adc240878689c3007c7a88ae91dfe0f841f1c08f2c350f867ac82c908823d445748eff003e023c251828923fa0acc9db878729a22baa10ec03304390f7e0c28f4087bb0acc2da410d827e04321e9c31d06120c7c77d42f5851a0b7416c82650e52068c9c483a285970a3417d42c58aee1aac3f9887323c1) (ReplayFast.packedGroup 6 0xb445fb8b1b0bc64a3c16ad51b17e10b4612f8c23169254c48c7425f910e2c942f1928f2a3630720e8c2d103a1061e06583cb038a447c9838ab48197071488f93072372032c5698aa915622b5c55a91b315020ebc0c6853d159a007c66582f3290e097c12c826b270e0ae43ee82810fce0e12065c1c5223e032c0c3930714a230845fa8c9f12de2d1a168c1c5260e0b442a18bf685a3150c6118ca31692438c8c74187838a4c1c8d98c2117ea327c4438ca0819746e40e2911f260e032c64d8bf3183e074444391b31939032e8dc8187019646e40e28859094a447c98394870a7e44142a1801f17ee308c179825f194629e41d8921521021c7c2e382fe84bf1cc46e586fe8197071498391b9030e02341b0911f290e0964132826b28b2150c5fb8c2305e6336400f87e105720b04a45885b05a20a448d6856b0a7e441406592052d0e1c12065c091046a032c6b0422581b6521c17a408581b6521c94d8263252a0a3ca29808505a5043604681f70389023604695e5011a332c0e2911f23d24c1c55a810d03a32fcc5278b45193625bc60f410d838a0234983911f19962ad48f4810d030f150c989410d8a864812073cbe105d22fd2046ceed038a04340e887290c76097c361808d051a0f0c05e818b027e089416a8a3917c230f407383d902c216c40698077030e26443c58189031e208c1d28c43246a459c36642d5844a043404683c519d60f0c05e825f0d860e9c174950714361fd44448a530d26305a112c10d011a0f1417783c30316097c3618eed14a2311c5fa80e72b82058403b933f0fe9023611282750119089612f805701ce0892046c2d503a21c8413d843f038a0b64104808d14222dbc9fa42d583a20714396810d290e0a3c151827f087e02349b18b2684c358a4174949c84bf07140e8872d2536098404682d283a30714a4381d10463098c9518c2d233d074608683a71dda071436181d10462005c67582d514a228e450d8a2b0452097ca8342d58462005c67581d10d8604341d38eed044e0b541748be11816221c62442d7a46a30f216ac1c5188e2fd4610939304bf0bcc3fa87f10fbe1f9466c86952ae108c60e886c3021a0e9c776818b027e089411882e917ea30840b0818d05e603bc4bf870f2b8108c65f08c0b12de3122112c18b017a1b0c08683a71dda294451c825f143628ac9e8950683a31b0c08683a71dda071414683c324da1aa416d80bd0316033c06f825903a2039c5288a3904be286c52383d52a0e16c43fa87f904061f7c0c78cd9149a085e178929083a309b4ad5801f0575043677681c503a2039c10b818b027e0434112892b173e0ea2112c21d2a3e007c96e410d83a2039c0e2872d021a098c94d835929c60984146816b04ae0114538410d838a18ec3948eed042e062c09f81d101ce01dc11386c3021a30f45f085b101a60f640b08991031a063c60594b3188504363618eed042e062c09f81d1038a0ba41da8bf5021a37440b0951f01de068c610421783a2039c0e2801719d6089417482170e5a1ca45328c2104622fd44438c9e8463098ca71968504c20114a4d42179dda08940e882e9042e039c0e294871d4a0b5410e81430dba08c464c8543193d0b560e28ea5002e0b5a112c217002e07440738eed038a089402282d51d4a0b5eb3c845c85ab0714396872914ca302c1308be1263e0e1a130c26325360a3c7114225842e07440738eed038a08740a186dd044a1c8431d8cbd241e1e4c85142259dda0714a438ea5046231148e687930a72428c62084a5087a0b542019100842f005c67582ef038a521c1db85f9188e0a34950821705322994354929b024e2c8c8b387270d4e1ca461e86c317c2032c16d863126f2096434b8c4083a328e40e883b7076a295400b89f483a33bb412f81d100ee28e41b7822914a21d240e283ed0fea1e3411289f5030e04e40a186dd04c251645274261a90e08c4ac9916884bf07140b081631436091c525422580ee06bc0868613103205840b18a1b2286292a0e8ceed14720dbc528874900ae062c1da95c1021a1fc4a8f87e50c720714a438281051a0a44515818d070a0bc41798a1b04c659c2073c05703163bb40e8836f076a039c086951f1e6d039e02b818b03a20ed4776836f05d204fc05e81c501ce0a341518c2104fe06341318bf502c20bcc077897f0e1e0fb2073c057031607441da8eed06de0ba41ea813f017a0714354929b18ea2fd42d880d302c203bc61083c505de039cae0951f02a61fe444b8203094a063c64992910b160ffa0e8c05703160894a8f825f074e09840e88c0b003e0aeca1f8e4b239d098602b82252a3e097c1d38eed031604fc0e2828d0546302c13f82630d862f8498f816105e63704077425f80ae071431c828d07521e4c79b42259dda015c0c5813f038a039c112821d07520a3410b8b9f0d6e4a6c12f81a30cc20f7437f422581ce3bb402b818b027e07141d383c51816074415182a904fe098c3618ac883a33bb409f81c50d524a6c61e86c32b762f82073ceed00ae062c09f81c51256039c10e827f07a2095c15182fa83172d1c60789f481cf071413186c304b2015c4958ceb043a039c8af8e571dda03f407a8f471d520abc77e84411b0a43a2073c4cf03a1015e0e28409002e5794675805701ce062c36e81d18cfe0b920c5c1c50812579477681430dba)) (q (ReplayFast.packedGroup 6 0xa60ac8119030e032c06f82ef038a03bc0a883d70316087c0c6808517c22fe45fb935117de1ab401485af0d221fe43f8820327221f9498a408582b2032c04680df030e046407781510316087c17781c5098e098ca29862d042e1f943f387f1044631241f6836110a20212111c3d70446312c61e8c410d5a16c434888a084470dd47514217811a071413194db0502054406580df030e04640ac80ef03164a74111418b85de07145a38b2f16962c6c5a48b410452131c1ba8ea30b5e1a4459e935b0fe105460778159011a07140a8826329b60a34611853b18350546077815902322fdc29d8bee81df056408c80df011a032c0e2822501de054414694db04c62c6c5fb85e30a864a3c5f9899b17e105460c581c5164a302c6118bdb110a098c9fc87f505e21f5c09f828681df08940658159031604640c3808d01be0bbc0e280ef165e08a41f68b1b0fe2098c9fc87e502a2536a077c225019605640c58119011a085c077422581be088a077c1590232032c0778be0842f071444287f10fca4a7414094db04c62fdc2a192ed17e5062e0e28361048e47520acc119011a032c06f82ef038a2a0456a8ab915522b641ea84c704c62b2ca6d8ad70b6218c4140828d15621ab494e87e50fce1fc445088850d220d841238ace8233061c04680cb01be0bbc0e2811915022ae456c81fd06c6570412f87f50ff22ac43eb87df0f2a0a3493794db0e5a09649b68acf02b22b5c34982c506922b440ad862e82b316fc566867f25960cd410b8ad08233032c0ac8119011905660ac8187811a032c0e283a7044a0ea20acc3690452023406580df05de07141f687f10fca0564a6d8281051a061c0e2854325da1fea0c3cb4919464a74611415986d2071404680db02c2032c06f82ef04520fb43fa87df27ba1e34a43825904ca23d466c936d16920bc464685e305a2184c61180770b8e0a349378d6d0e5253441d24119838a31242a192ed1889037e06f80cb038a02340c386c502320ce41d481c515022d1c5978b25045226a40b0950705e61fd43f887df0fca33641a382590e22374ca6d40df8196071404681870752062c13194db28a625643c9828103de1cb406f8a81168e2cbc5a48b250452541c3f887e50a8649845a28b432192103c2c6815922e5062e0e2808d030e2f6c16a8b1a811b032c0c5808d01bf1b1408c408d811a037c065837881bf032c0c5808d038a098c6168eed125604fc14c82cb051a566406f42cb8e5e0f4468a915d04390a661318c2d290e06b48cf83d12d460872111c119169506b613582570595037e0e281190d8a088c065808d01be0de414682632b4e1a1a06fc0cb02320714362828d011a06b416b82d9041e037c1d2829924ea50fc15d42d781960714aa2808c8533032c14c80cb00fa04fc77642998d8a304433b94d705d2294a111c0cb011a0714146954505b504660e2822305ae04641e286b70532068c066808d04ae013405b8a5e82330b5c0658119181628ac1748c2085af088c08c81c5030e308c558854325da307a111c0cb023207144958c25051a33aca6d822304c62fe2111c1c5051a032c6258363044649bca6d8ca105de2b6439482592a0e04fc0b087f50f1a1f7c3098cd900ee0bc41d2818929a202c4b054187878a089208cc18702320b56065879305ae04fc16a8be117ee0de43a288db0ad602342a1890d17e50b56065879306f6071413180ef13ca071416a8c9f191a0ba429c8a5325da326a16ac13f0e8a14ec46d8c8b0ad60ba45258543121a3222077c1c504c604fc10f80cb0f26521c1618c4901de28e417594db28a61f34140828f0e5a1e9c16a83af031a0e143f487eb0fae1e5419a8331037e19e4a6240ef838a131c61e85b104c604fc1d7837b01de056c0b18c410d3a568a16bc0cb1572032c0fe8793075e06340e2948715522b5c1318ea30fe21f9477694db28a60a04147872d070a0b5617888f90116335208cc0cb06720b440fe811906c62a9a0fec2231571046606582d104be0bcc1d7818d038a0b0c16a82d71572294c34994b71d464e1c3e281fd0ff21fc412c87130d5e20a43f28859149a0e145238281023211b416d848f232628c4a7e42d7831a0ebc06582d105aa0bcc0e282c301d60b943fc87f112fe20a43f281fd070a4c841c4828102321c4438986a9068a096416d82d91462083c17a82e905ad0bd66498c752192464c23642e5875e032c16882e51d462b5a172c0cb15710b5617980cb0fba1f6c3f387f107121c241f68ab885a30bcc1d7818d043e04fc0b0836512fe0b543ee82d10fce03bc38a838885ab52dc1a38c490e165702168c2f3075e06343f087dd0f2a1f543f381bf29220cc45c4838484bf0bcc1d7818d038a2ae456a822306c6541c3fa87f10fbe1f941c2838905021c44a6d82590689061e0658ca31896088c1bd83d1075e07143a2837107da1fd43ef818717f2098c56c85e3027e14ec10e88f7191d061e1bd833905e61dac55a40cb838a4c1c88f80cb291e2ad40c3825f1946150c9768c9c84bf523c0e885e3156a0b445ed8c230a86097c60f42d185a22fdc8c7867526610b462a18887251e0b545f941d196362d2459288871695061e06581af0caa032431240cb830e032c1e583c9038a447c98381d1038a4c1c88f80cb07920f2c0c382d114aa30946518bf912de2d2a168c1c5260e) (q (ReplayFast.packedGroup 6 0x353412a863889ef14bc24d832d09ee379a2a2c4471a0d13de24d80010a5e0cbc1578d7489eb0cbc6ba449b89aa000431c849b04aa13d4297854509ee342c20d8d508a8b00d401f8cf489ef14bc27585af0b5652f440288410a8a1a8c27b841b003a351a24dc4d5000213d424d8d0b128613de67a852f09d600fc31c85af0b56451ca4a87ff100a343c3ab88410aaa15148cb86a308e2340c684842b04e633e224dc6390a5e00d47b6841b0ffe52543ab8539093613dc6a8886f1aad13de4a1956889eb14bc27585c709e200d420d82a7292a5402278c02919f9137e27585af0b5651447b6449b9c1e250c6a74001807214bc69680011a36106c26a8cf0883713dc2d785ab09363db2153c44d102e106a000c039054e347c01c80011a6613f4297832b29e634a226ac4470c71000601c86390a5e129c00042a7807214bc1538d3309be520c3b0880504f63db467842a789fa0a9c29780390b8e34dc69486d10b5a16ac33c8c7d190a244463f42778b5e16ac361867e8073176429785c7136e13544cf8039138e1b3c27889cd04ee1ed44e8427784ee26fc36785ab09ea1624426886d27ce270419682a3133909de26a899f09ce3834426886d06564f9c18c899d138226844e240398bb214bc2e389b70bda00e44e6803b09d6106440288410c0e09dc4df4607807202c430989af09aa267c19789d1063213f4303427789d616bc2d585450d4609e44e1403989aa267c2d885af0b56232c27c89af0c02114440e880b1082219c01c89bf234e267415389d109de15142a386a302fe270c13b89c8854f04aca0b40398b621144410877b09aa267c01c832f277e0a9c4e844d58b5e16ac35789cd28f2271c26a9483106a20fc366850713a20cbc4df882f0a8a2724351827713851b3635789cd28f2271c8f789bf065e0cac4e894f313391b0e63f89cb18f51abe01d8d168d2f19d463f46958b6216ac3af84b3194d19d62d685af0b5632242598c90854f06bc153442b8b6216bc21545d98b8e17642208e09007610ec70b85c70a5e13aca5e87ff088e1d5c34a45d9888214bc2f685b10b5e111c21d85d91a0e37e402f8425102a204440787c10f5a210440d84511bfa19d426784ef09aa139caef8d4d1c0638145c891ed1162371c2f08d97275652ec6f381e128e919d62d785ab0a8a1a8c6ea8279298a35d22ecc43b0a5e17b42d685ab007619d48d4950d100a21342ec8e0f09d619fc706849d1c2a155464845d9807646a4401886b0ffe1d5c29785ed2a1a19d422385b10b5e10942118539000e17646858c57115a228c27581af0d8a344433f849d2b051a5629c8d128cff16c42d685af18de31c42598c6c8cf313ac29746758a5e00eca4a85c71c5a46a43ff87570caa195e21d8e128cab14e4329c4471a1d00062d885af1a66137ca4a9483000200d441a8cf10eb610f42128d2e8c93365ca858dfc8c7700a46d746398052273a309c9b9139a17cc275861289e316b42d58a4509e232a2312d265003d184e71a88172985182e77993548b8f00a42e3801e8c0f4f3c4e245c7939e16c42d584a3093e31ca2abc521282114e62d885af106114be0148dbc8a43127c00f44d98b6230f42d58c450b5e272c62044cb8f8e195a236c46d112e00a481d8e731f1a23bc2f884371152017c818446d888210ec22ec8ef0e02117407a846d1f623ecc7dc805f29bd11b657490b5215a17c44f9445d9d222ba473144278b3248f434641ad835a297a202c0b705810fb633791f6879f0f1435b89950e050ec633b813f00f90e6e0b68d6c871316fc59f438797524bb429f43858e8a14bc43f436b8be249441214363a4420d8c03e83170bf90d8e18c852086b306341c44349827e0872048c09111150d1e04884ca823b024408e43458122182a19cc0912aa10cc604888dc862b02441b542fb812225ca17ac09121ed0b9604888c485bf02442ab41eb812207aa00ec09100390b5e048865285ab02441cd42d181221b9a165c0911fb9029604880a485570244b41429981221d1a130c09116b5097e0488916844b02449ac422381224f82096c0910259086e04888fe842f02449b341f7812249720e2c091245501c60488070833302444b5418b8122181a0c3c091120d056604888fc82a3024447d412f812204ba032c09100c9046604888e2821b024446f410781221cd2073c0910435037e31784b3197d032e11d82390ea5022e04895bf120502160488cc1004254b202bcd9b247d00a6014810d038a037c0658057185a00a400b8c4b189202145f0862b020d021606f8029002e032c6088ab91896312439c8361038a021410a805710b230f42d88c2d188e18ac318808b18160f5c356853b0556310434796511b59021606f80cb038a015c42c802903ee28e400b92a118160b7c65e8c47189204640738ab90bf21ef429d8543188231146d68085290244ec86a843b1c85046662488871895015e014827304ea015a083c08b110e302a042c0cb01be0714014810d010a28e4625872914ca302c3568c470e420e9c3de888701ce098c0468cc51dda574c29d8c43188206648b48dad187e0bc42b9910d071103be26c853e81bf07140658029021a0de413181c5185a032c014810d010a5644130408d80221f0a045c3c3051a06b415c40858122521c06d963d23be022c6ff827712820de40838a6f1a79) (ReplayFast.packedGroup 6 0xa9e01b82011a9e13b431c80df093a111c684882f0cfe384a0fdc1fb0372037c31c85b10b5e1274636867f093631ba0fdc20103ea00da0dcc201006e07ec0dc81f589da13946ad41b984da06e471a880b0ffe2cec01b41b983f6080401b826d0b5a16ac70f8d5103ea06e42c1884d119107ee06f81fb0b1a162c2b58201006e0afc01482a709da3502153c26d006e00a401d80010cde1c6438a82a7190a191464042bf81be07ec2c586390b6207d424e8c6c83f7037c31c85b10b5a127463841f5840200dc2768d5081bf16b42d58c9101be00040fa84fb04ee16ac56985ab0a82326a0fac5ab15a6326c2a08c7f0b5e16ac64485b118e610b422b89890c15037e06f826d0b5600a45a281f5037236da0fac0290402350206fc20103f61c642d681f50e1e16ac06f81ed074e324401481a103ce08d426c83ef0fee21ec3258c9881bf576431c85210b5a16ac64895d90ad606bc000866f0e321c542d785ab0b2a0afc644802919323274216864504da00dc01d85b10b5e17bc8d4950d0ffe315c06f8e0e857f16542c995d90c7215ac0d7820104da00dc01d85b10b5e11c42aa82bf0bde46a43ff875718ae001c2128d4f1c32384a15fc201006e1044000866f03f61c6438a870f0b56357c23e8ccd19a2190c43b86d68403000415f868d09620afc1008458857f12c415f8201000216bc2d585090a0615842b18727041a18bc64444b18b5a16ac64882bf8c72127400082bf0a1216c42d79597008e31ba15fc2010c7216c42d6849d18e20afc2d885ad25fa31c215fc1531362574a100c4b1057e080400084dfacae48b40a944b18a7e0afe1008639000216b42d58503057e126c25884710a4e14a4393820d0aca3242258c6390402000428182bf2bb2126e2d885ad08b611c463880478d7a1c7c023445b8a4e245429442bf8b0218e2100c6390402127400085090a7d08060008509040216ac2d895db194d08060008509145e0b1c31c82010c4e5494294865b281e33bc10a84df057d0b1e21d8638840318e4297875e836f00042d885ad0b5e16ac284850326f6450c16341478a06197cae140df800e21a2023c71d01bd00de13684b1093635340238585028e06dc10081af006e16b42d58c910b2631fc26b8e0308b615546fe420189621614100842d008e06dc136849b028e35342d58e05294a14a42748696840357640dbc26d0936011c2588585028e16c42d689cb09ee31c20a3cd4d0b6216b40db89cb167a31c40dc8e050b16051c63641b78b6216ac63980010cde07ec38a81f504021c3c2d5849f085a37e45278029168a06e40db8e051bce1be42d38c9d099e1b6c03291408b0b011c2c0d56f0a5f16c42d7849d18dd13de2c781a1046e079a258c441008d12363c482e488b738d489e93be885f20bc70942c799ae12746574047893627344e884b1058e09b44e381b9000216c42d6804708b610bc5a7445b84da271c0dc80010b5a16bc4e5842f16bd011e0dc85b10b5a16bc2d58b51123a2d8c5b0842d1516116c023817f1391116e22d841e858f000428289d11b2a004c00a8047139220bc4cf865f119657c47b0848d2bb21c5c16344b193a200042d685ab0962271c27b89c9105e267c46582c71e1e48f464844f7abda0002258c4b109eb11144e444b18ad6529c4e884e9000216ac0bf882f133e13fc572449b8002126c25844df809e14242e28330893709b421d80010936136e40f8df88937000424d84b1903e2732215c42b0a72362c13a8d068937126c2a2849b005e017c29c88150ee2502c6d7449b903e0002091c659024612c220dc675093a19fa136c0291a45000600084410c71042621a8d4e80cb16bc2d5817f25fe14e201ccbbd1c2900062978001007254bc33c803980ca0424000852f007200d42c4826d0e56126c26f84db0836171c297893d03ba0cac6f944df800200e403280350b120424136872b0936171c2978e31054e387c49e81dd065637ba20dc52f0be61064402884d0ffe202c2e385ad0b56136c2c08e210da6542c6f982a91b3d09b6000803900ca00d4297841b04d9126e2e3852f1afe136c6c1426d8b8e14bc6ad84db1abd00e608480010072171c29785ad0b5634b47048e050d9e361c6fe80a304da21242c281af127a03346a6804b09e909b629785c71c1200047028d871bfa00e4696810904da1cac49e81dd0c0d09b629787570c72171c70480011c0a361c6fe86cf00ca16c42d685ab0a7237e42388517194e32942078cac80cb042400680010c7200e42e3852f0b5a16ac26f8d2d1c12381468386cf09ee361c6fe843d008637e40d780650b0a3534424875708560cbc6c5826d1ae901962d685ab035e072c0ea858500ca212440588330936520c69d8e0289ef137c00085d889bf14bc275800109be135468844df8c72171c26f84471a25137e29785f31c1a213440284128213137c27b81090c7113de01c808f19e1137e27b80010c7200e403b84df1a5a35340858105009258f40864607a98e35d22ecd52f0a5d137e2ec84de89b717cc26d45d98a5e13ac31c852f1eda1ffc4028757109a14e4706843b1c29137e2e3852f1eda137c40481850f5a378413c8e331b05042608484f08b1314bc2f980390b8e34dc69a84db89b6383227bc139000218e42d885ab1ee2145c251849f194d126e05180a10c910006000849b09ee))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c17b825d049e4acc2ff810700521b141008462857f021413c860c855b1bdc06d8a1c854f02148d88379054e43ec44c84ff26310a9e15380850c190a9e04291b123de13fc1bc914311324412145c2511bca037416a42778e9a545a12ec02105ee0a82042c085078a4eca042d2df04ba0f1489d91430dde1be40429233220909b61a7835504fd09761e2946327a50866547837114fd080e3c98a8118a63c8a042c661078a1bbc00b82510406366c6f2808508821bbc37c85c9079608fa101c661078a0c0489d91430dde08942208caa840308047c8905500660daa100c03515d210c20fdcae91f390006000821883eb00041a1405b8002016a0dcc0010bbd06de000833c8353000492a418780021e62091c0011ac50426000898281bf000443140a980021e6a050c001040502760008762812300043ce406d80022292032c00110c1010e37786e5020d00ee01d92cd1f2100ee020803d1e4d00e61fd87330a2a3be201bc79311cd002e606940280131d741a58ed6800b02a4395400180160014000843b137d000606f8001001200fc27685af0b5605fc2a38841100a10642f78037000a10ec15989b68017001426a800b08762722005c009000213b40bf8064800b00140058d09088e262a005c00500120004276803f0b5e16ac0bf80650a8e35e44208805083217bc0db8e168003002400280370002002c6fc898b009a110c20f8d0909fe10ba005c00b08762732005c009006e0004026843508722724417809080130014004800b13a204246a6400b8012002c01b81d50002207c01d400b801200dc1b3800b006e01240008039008600ec9dd84350a1648742e595052aaa444c99b40438a06486201dc9cd0e7e00da01cc00b006e012400085b10b5607740e581df05920a649cd83310072380c4e68e0508f2134426f8ca6807300dc0008435243a09742b195048017001426d80008013001401b80010012197c00580490a063f5c01c80430076061c03685251bd2077490c403b806e012400085030cbe3f5c01d800d0256501c015406d806e0004281865f1fae012400285b10146028497781870a4a37246cc8fd91c1d010e11b9218807300dc0008503025600e402181d521f100e601b80010a06197c7eb803b001a04ac8888049000a0274070802b0d2a01b42728038808700dc00085030cbe3f5c01d80490086027c0e580cc808700dc00085030cbe3f5c01d800d0092039ca898d2a807704ac02492192aaa072c0ea80c51b6605c4073400b8012001401b800113a2353c005810b020a04bc251803b099e07d46b495f10ab214940e2403b893e1a54a82400b93a20024000800b19ea007c6af80430ad613ec01d81fa80872744021849d001207d433f40438b6216ac63980052bce353a01dc909102e1132005c0051a9e10f44e84009801200146a7843b13a1002600280430bee037c01d8d250ffe20cc00580eb0246195c2d685af0956002445441238002001401b85ad0b5e267c4c584ab02464ebc08d89c5090245748a295048017010c01d8d250ffe20cc4058001006e01242d885ad0b5e00340d4899f095612a4091800b0236177432789c52106455c22a85eb28c64cac4d741a98086001469287ff1066195c2d685af095612a408d864f006e00048ae80170d0d037e278800501be10fc4c540df888e13c2032c5af0b5651446924043806e001400085b10b5a010c4c589bf04960abc21f82790e560a944ce89c9139e01942d492f3109e0f9c0c28ac1157614244fd4043800a010c21d8d7880cb35bc4e18043806e0124395810b020a0324086403b806e000426984e5275e38aa002c03b0842010c00289b70e9e1122002c005008600ec22380df1a2638240d48d5f09da01920d4d0d70001037e00285b10b5a16ac00f852109461d7c65c8add096606a2002c043000a00dc4cf8e2d01be343c29c880f103606e470e950b055a36720dcc557006d037e00280de808700140dc804301bf111c4cf40438372023c01d80370002197c10089cd01be26bc021826d269e19d2136c037011e010c00b86850001080622381b883f700dc6a883471ab506e601d8005000207ec0dc84cf0402380c683850300ca3532100c4cf03f600142f784130ffe1d5c20d865483f700ec4e681fb139106e60dc803b0c7506e600280df03f6343c0dc84e504ed07ee2f788010a7106e601b8d0f1a220d1c68541b7856600da06fc5b10b5e17bc226844f101610943ff9528807700dc0268001000a00ec22180918106267a01dc001000a00dc40f90fb099e13fc6ab80651a1d00160028037000206dc26784d109ae037c0dc81230076207c0488e04836f00140db81b903f627346a680650a8907ee22081b70372274403284f4837320d43ad80050002207c21541b7800a16b42d78da3024612ac08d81b9036e353422089d0836f000428589cd1b8e1edc0db9462837300dc53d80df806e43ec6a640058b6216b42d784d301be12ac254800503f5037e2d885af106a1d843ad8805084610942e9947e807700dc00089c50516271a01bc0df058e0a9c1368037007616c42d685af09a606e425584a903f700242eb885f084906e601b82c7054e037c269826d007616c42d788350ec21d6c40292990845037e16382a7000218e40dc81fb01be171415f8201006e355c27680650ca50afe2aa847505a1) (ReplayFast.packedGroup 6 0xf601f803d1cc905e6100843b0b9614242e8934f02f108067f3815b0d0d05e63c984fb2286056c49581d10cde011c0bc813f040105e60148ab915b20fac568415b80d6133c614928d001a1ac413b815b00521e4c14e931d06f205e4157897482f309c42cb829d185205e491e931d06f20744014813f04050a7621d926882b7056c9348597086a13fc22d42718052226410390f1251a00342cb8c29247a011c4e5806b28e6117c1388be9053a140c40f96870d6214ac13b872d0c320a8c3c9837912310a7644c820724d2165c03591f72a4d09c6934843b263905e644c8207251a003461492690d8a01ac0ad96870d6217fc13b8085005205e2100caaf06f20d1a0bcc06b0f260d1c1bc869d151a09c41af826b0402394a0add28d001a165c3a6806b1ebd04ee1ba887f0fe621cc3fc87ef0f2a1d1410f8519099e0ee415f818f0aee154449081c30aa62b9c99d8179094e19bc33881390276112c05885110a26101c2e188371036114491887f10fca1fe40068435083a14a4172887917d6056c140829f053a4f6c94e8b86857f011c4e58c7119260dd415f944b14990afe02389850d8a06bc1804179899e14642e8926905de011c15f867106ea21fc3f988730ff21fbc3ca87f107aa15440e1855315ce1aac99d813b080e20dc40d845102f21a843ac846b00c90afe0d78c491946528495487f90f2a0cfc64a40478b16011a031c063117a3d32090c4ef02410ade2b285630e52028caab84608517328424b8c9c84ab0ca4195807c82a30c944a240cb86aa3c12045c02911dd015e144801f2b96015c03580af0ea62c243dd941503de023c01584411bb64edc244808b0566534425f85e915d65b3c4ab878717764122045c2b701921cfc28b808a80af007c04782b529de0b54158806b05122c243dd941503de00ac065843b0c564edc02b86090ace1e1c11981512996493c16580d70d921b8c54a40cb856200ac220828a815f2c2400f8289282a023c290802b00d616a411c91812b960ad416a871f0e3a458ca7795eb0ace110421d852d08ee556a045cf71070e0b0c5dd8ed68057007c065802b011616740a9408b803e023c015806b0196169c27e85a30f764edc5f1825529a100aea37802b059201ac00f808f093e02bc378859d0c52022c1a2941129de3f6c54a408b815e00ac164801f011e1bc40f7859d1e72032c035849f16120f74a6882b711e6022c13794da815f110403580cb0b46169c1cd801f03de00aca1d82c9011e127c584831527be55e450f80af038a0acc6b6806f057d02bea0a806b03de2f1415b82c904ae1d4c18287a305bd00ae37d93b70df601ac06585a30b4e0e6c00f808f05620ad40ce8b7105aa2c240f78a1f0ad236cc057802b07ce0e948b3826d27290f9e00f808f00d6032c37d849f16120c541e8439b8c1218aa18ad48f0b5208e48c085a30f760ac415a82d50e3a458caf58a1f21c24aea16ac2b529a1032e00b95cb003e005c3dd80c90466127c047806b021e534406c80d72bd6032c36481e10b3e1834027892917c5032e00f80c90466023ca68806b1612005caf2875308122f1477382b104fe0b2c5148993132d01ae1cd871f0e9a007ca0a806b01961eec1f38489011e128408995b3010e0c546b685fb1d720b5400e83ed003e023c91891a3094608ec38f811325e6021c94580c107f60acc16543fb856a002ca3783dc87db0f9c946801e87cf007c0358480873748c400f4399809a033400f948a86e358a4b31849529390daea0c8ab305d222ba1b3d34924050d3e0149464869b3dd47cc88391f250d2e1598624812b02542fb85b6811b0234662434780523c8a01cc5d5276600e21a1cfe7086e144a19ec5d12325031611992c7059203140f6814d0e19088662d93f281534bc405441d1969208845408b490dda0cf411e885303a10cf6597833d16922a041ba89f513962cf4a258b46867b2a045a486ed15022d1c918928d0ea22d2c597833d16910c0604792310476128c180433d845200a41ba8aed0fee21ec36289130a762d044e58b3d0c62512c88e89f5091e023c918823b0603120404381132b661c7c2fd8d6c83a347a48dc8377077a074217bc68f0c8e1a9430d83ec85af142c96f42d59d6e1bd4a0a42d189923bd48b342c7825250c20abc04f0d16005c0ab42bf803a09fa08cc0dd01b60462156d4ef02e20e6a153cf2f09d23c9a145c0292bdd098661694a284bb0e341e842518c4e0ae2127c0331715088e4a889d2842f4ccc07e8eaa842727d42b68a4e8357450c4d0914a834f00a44ba4103950627b2055c085020602ac33086b728f61bdc1828021256609e415c40ab810a069c05582050cc21c7c11d820704a217ac97b913b1d2d069e081808504f2023c15c808523621984128868906f209b4b438611020d040e0558205010a198412886eb0dc207bc1d18ddb05ad02ae0428661055a02ac37586e103de0a2c130834f1c6e18f408340ab8cc20ab4042801704a20a9c0819639025a088c50e834f069a1adc07381a703120e640d58e1129a2045c12780b122ba012c482868904ee097410980ab042d09763308689091e02148d8801706c21ecc0ca856b09f6450c55994190e92226c9728b66849f02143308103044658e41a680e707320ae2081c2a70cc20ab404291b104a2036406b82bf04f2040c6b682b906f2)) (q (ReplayFast.packedGroup 6 0x4c641bc413b8052012401681530056013c15d84fd0a120d0c09d894b04ba0f448118825093a170c1a0839507260de431e9400827700b40a980510092013c1a1850909fa04ec01483bd099e10ec1bb8273263e5ac49c7413b8092013c0168153005614240148013068247a4ace843b012f3f9c882402b80561892016c1530092013c014804500a20054016809706420aec1a1850d1342112409d834106c2051c31f84a3093a0de498e8fca828f4414259878710b904ee15d83430a1a26841e5834106f209cc9fc8f5f0e9a441204bc02d02a60124096804500a211242818049009e005415d8097277204ec88285270a521cb410a94ef23a504ee0228051089218fc251849d08b61e4c7e54097857635ec22486170c4e182c24e9104805b054c024804f005201140288015002604b415d802d2afa140c21d8113012e4dec6bd86170c4e4fdcb43842d2a6e408a04bd3b9012e49a431f85cb0f26081c48c827306fd025e074943d232500b60a98049009e0d0c02882bb005a2684286402d812e0124027802d02a600a40228051002a153c09e885d0276051c31f850d104a12e42f5414780520114024843b01d2044c07b82128277103c882409780a2012402782bb00522f2c02293b90a9e04f498b8a6b012e16dc21d8146805b054c024804f068600a40288013085a143425984b5025a0aecace828108ca0744016813b07960f140ad885d14d615c42a68c45193233cc60f413b809e00a4028804506820d840e8850d096610b45e580490a9e04f498b885d14d61e1c2bb80970c7e31e465089b52896312a016c15300a200a40278045009209041a0815300a2143425a84b30a3200a40278bcb099e01240168013016e56740e88ad1192e4c5c42e856f0f0e513c31f813b1885090628684b317960d0c1d383cb078a056c144913b057611946388c43192229ac2a7813d262e48ec04b87f7136a0904649434186820544b338f9e86871834581433fab3a1784279433b861e3aca190c04902590c7e2dc95e484bf1c9c911825f06b50c664fd920a862b3ffc0068486860716fc10e4301805239ca174c01703a10b7e913837885af4d3c20f42d5a4ea052ca3e42bfab7a37ec25b8b0e8557121424381292a210a7e10493cc84e300a407441c785563db20cdc21d14ee0c8c1868fa281d303a41c8829f038e40d40cd8ec4838f066c796829f206a09c40e3906901d209bc7f482bf0ed21d5c16a82df20c50b5627f82d0857f09bc7f4819b1e5a0a7c81a803123090a7e0cd8f2d04f20a7a074c0e903360a7c79640e984f6066c7968e7d02fe03a482782bf04de4df47f442bf83363cb473e817f01d2413c7cb88b71fd209cc7629034838f066c796867d04f2066c79683272069066e0a382bf009e107c15f82d705aa3fa40cd9067038e41a426785010a0e418c83286510d02220c3ab82df8f42448216bc1c720d2051c351827920690b561378146857f071c83482bf1cfa051c8278f6d10121dc413c90350f5e09bc7f441c7857e39f40cd9067028e09e413790351fd2061402e81c7059a413a0e3c14704de3fa413c903505ae142c812843702ae416419d81c6857f09ec0a3419b8696051e0a390630336134c268904f243e41920cdcf9703363614827419b828e418c7cb881f20d211142fa8e7d064a40d41398fe9086e416446087a0828f051c15f8f9721ae41a43da906520ce1b3c273904f1a4a200c435832b06324e2c82290251342401a0a3c19b206a3e5c1929069063a051c82242bf857e13f47cb9069065653cc82242bf9f2e0b5440f82bf209d0b5632f84fd281d0afe517905f20ce18048888549293e1ffc4058453012e2ef476741578256197c0ab429f9f2e04e414f9584855720243b887ae853f3e5c09c8abd062e409414ec085290109c61869024837b133c63491ed0379066e00f808f016e207c00e41759f3a0c6481441378b324c92098c321063e01f2096c0570c49020e6b68a7c803709bc096801b01063ec413a8e631f1a0d1c098843b27da03f489141318b663ec47318347007a11247d9940d0ee2202420c85ef00ae3ee200dc12d00363614041817504d20d1c1268317026241e2041c1750026020c009841f00de05d421b801b04d211049a4827504de14140cd8137040a4bcc2e591931171066e00d8269049a04c633081310bd652049d986b1010a211a0bac26f069d04b6137812d00523b5a096c12d04ea09bc0b984cf0d1204b4037801326ca08140cd82aa825b006c134812d01b609c40ba896084e3197c6d54175899e4b9a096c26f099e0d1c009841f09c604d41b14125944a47a4672406f849a081c0378275042a0494096827304de08341a982cb053a0bfc1818669051a0e8c532911f02ea58e40b99157068e3b5c138829e853b35b46304271842a081c1a99639025a0c0c8b38342824b081c13a8215024a043c137827302e7007c23641598de6398a092c26f04e605641b1812504e105660ac827304de049401495fc82b309bc0378273042a081c106824d1ada5b0c8ae83472bfa05640b9829d053f3f7ca4982e922c10a7644c86831b562f220b9c6870742255c1e88a7682b309cc137824d00de5b0c8ae95fd1ada0854103820d230247a41fb872105520b740ac8173144909c61b191571185080e00b868c84032ae456a89dd1a0a2b2a01fc0411ca1) (q (ReplayFast.packedGroup 6 0x2b544ee9575050605a40fc811d1531041e0f781ab020e55d456980ef15722b54014923b256e1fda08ec38b296a2ac2083c233023a00a40778ab903562b4c083923b0fee21ec3238ad483df002456c80ef076e2ae204dc1ab0052026c6aa81ef0356026c6aa800915b208040778ab915a623b4014808f2c7a083c06b80d9076e48dc2b58579249e1b24566409b840200a404d823301ba044424f80e88223123c088409b80122b640778ab9076e06ac4ee800915b22b540778ab915a600a491d8169013508060778ab903562b540048ad90e7602c411580c913ba55d4100822f24ee026a117c0b10456002456c8ad5019208044ee81ab15a61b548ed809a8403277407781ab15a6002456c8ad500522b2c10092e10daa24e2115c1ab01de08ac55c8ad5005208bc5658d550c62041c62f422f816206ac5698ad50d522a6447080c913b903be1178239023a09040e881ab15a6002456c80ef2a560ef4558411d83562b4c24786e91a9503be0048ad9048207441dd81ab15a64d4c11788ed005216a48d590490e3e023c077811d003a0ddcb20871a848308bc00483c9019257940478297129908be12081ab15a62774117957500122b6456a911f153246fc9529371235a074456885790d822b34a569104848306acaba8ad300122b64558952b03a20474af241ef894a03a20d5c1ab06c247a40f74115a32204520f7c793035507360e681d0835704ec0e880090356133c2f141ab95ae04ec0e881ab0ba209040f78acb139600a40048ad915724aa456b8acf0d221fd44448c16848304ec0e8800915b22b342e88ab9077200a49548481058a162c56841ef95722b54a2589dc83572b54251849d13ba2b2ca258ab923d246e41de811c827704ec99e8ab8827704ec4ee808f075504ee11681af15aa002456c873b00520edc8f387f90f0a20a409d934f091e12745659489246a034c7f7413b80122b6456b867707ca1e4c0148ad50e760edc8f387f310e62b3434685330ae640f45678ad106f2163c98e94d3086a492208ec0090d69041e00483b715b1026e3548a98805b07440a9813a8013026c4ee802d0012005c0e88ad515721d2401483b5248a1fe442d8ad70f26041c56995750a7a46b4a1b8289159a44142b58ad1244e0f3c1ff8aa926462ac2083c02d0f26026c4ee810712a64742083c02d15722b5401480e9093a296204dc02d0f2603ac0168009002e074455c80290512023c81d8e7301021db43bb83b5205a58647c682af05463b1c49f9000801306ac946802d06f2277456b802d15722b541b08029035648f40e88a150fe246443fa87d7076a002404d8acd0b7e19ec2998335159e0bc46d693f926022a62004c1ab247a07440168ab9020e0d84014891115a22364566859700121a0c08e4107820e02da08ec74d11da4b1408e409b801200b40d58597247a074455c8ad703de2b541b08029142a1fdc43d87f511121d2404d82f70085026e4ee802d15722b5431690fc801306ac91e81d1005a2ae42cb83b506f22b541b08029142a1fc43f2874d013647dc20786fd0e0a091456886a71562063c1c5835905020bc4004835f040e2262004c26b0012199c15d41ef891e06ac56b92eb23a249a44e58acd0a662b3a0d5c8ed15a607bcaba8d55011e2b5c00e853d159a14dc34181ab159d07be1748ad3005a2ae41b0802922da1fe442d8ad50e9250dc56891c5159a2b5c16f93f2805b00a456b948f0796214c8dc820715a655d429b853d01d20a245678acd094a10b48cc8aff080614a4962802d060d06ae21681aa839b054c18141bd813202820ddc2ef045600a456a8ad315b2277455c8a99076e05a41f741ab9bca4f1a0a3ca1b17e6125c5fa413b8b7e0d1a083c057020d04b601481bb03da0742083c029003e4a2c0f7808f083e1894979828901920ad403587bb0c564edc0e892b1156e1d2c2d190052091011622380e8806f36142768346805b13ecaf8402b8e4a41ac2699052802b2a3c1b78b38802339dc6c28e5e801f0124028804f00560054008800f0d92005c346802d068607841e48029006d00b6024812d06c2012402783430056075c0f081cd07860f2400b80150022003c364804500a20e9c0148013057600b4630813b0d1a041a09dc9a105fe450c438410780a200a49248049002a004400786c9008a013c0d78bcb187e2b3452483d504520fa498b813d0a9e03b43fc8c5702f6024c050402d85760a041e183c9002e0e9c4de8edb27ee17843c48567037a30fc60c8acd18fa08a45ae83e8805701240278343005201140288015002600440078153005a142427e802b0576041c0748113089204ec0a381ab1db609041de829506f217ac8cf866c8483044c07484cf27ee5aa4120949d01ee04f2120d143129e18120d5c1ab085a450c19e83788357003c219827310b1051e1c68273067e0bfc42c91431d7104ee028804502a600b40838449009200ac014804f057614241a18013001e0d04ace838d05fe17840d581470865041e024804f005a054c01582bb06860054008813b0c2e156c31393b929c212742c8824112ee041c1398b01077a467c1bc4241809200b40a9802b0a12013c0148341028f013c0248011071a13cc263931e827700a40288049005a054c01584fd009e0d0c022813b0d8a0f2c2cb8793028e084e81d8e73205e40cc300891a828f) (ReplayFast.packedGroup 6 0x7b69a7910483d3532c224800927824414b1492cf28961274b314075859201d4139801706fe08bc8834075802e1a3400b86870cbe09cc13e8235046607b4b3081e90a1e10dc03a822c846709e42858027063d08be0139660845b0b2402683e0842f54847e8849711e10756b388aae807b00f4780415f807650cc6c2815e815702aca4041bf92da465a0dac633036906de21b89ba83630f1496141adac9a26620afcf9d1efe05247c8415d80860f4206ac3bb069102d607484c5042e03dc039832f1d6101660db80d5003e05745d480592cba06b454f405982ba06dc61f8059045a03541b0802907d21fe44148c83016a331c346837900522ea402c8263098e00247f68c6d0a764c6ca448c80816b05745d48059002e057c5f684c7016a034c636415f81aa06dcaa1415d836e057400b965d02be0f0c0148cc70d1a41320afc1b7187e016411680d506c2057400b8c8527261fc43f287f50fae59740148c190d5a057c178913b22d64dd400481911906331c346828715ee14ec199906f0be220b4a99415f82ba005c64280d51906221c5f680090a7631ec13993f882bb016406880b581aa0d840db8c3f0052016411681d1076a0fa43fc879507aa007c4bc897d00120e240a981cd0bc63cc41e28c19031a02840df815f02ba02cc05a87550f4a1ffc79d84151df247bc7934059949208bc00b81d101aa023c00e80ab005206dc61f836100123204b3687f123221fd43eb866f070e007c641853b18f607541c4815306f206c479893f90be222a412c80590c4108be06a808f0d1a00720dbc1b7267a14fa0dbc1d10bc6234c29f41158bc6074206ac0d523d214fa06ac009187e14fc11483d5005232043a4811517da0da41f887f50ff21fc43ef9191105205846408c8310e214ec349876b26be272c636863100ca1a9c06a83872636522452440d585e200a406a92b927b60a040db8189074a306208ac2290052320c43883751a72272c1238ef50fe231b408a8ba8845708f48c0422182fe01f2108c53b0011077e24a917a83ab00a41c481531ca5072e79782a720a501c60388483086507261b09292828f2cc4673869e808b0114223844504f609f42e880290f2623ba022c08f008a464c21f827508ce00a4222800904f609f4989914f06da08840a3404580520112081c21102062c520c5ca07171e0b8c519413185a64a6a08ec5e105f20a8200fc057003d044661d8b8d05ce3002070d29b051e0982035c2d90c9a0b6a02bc0570512572a02bc057011e007202bc057011e4a0414483e301c201ac38f81f725160d0c06489fc81c30a245e2406b81c2062c02b808f25020a242d4806b0ea50386144862a818b0d8c0888325023902fe098857a816f09cc93940af977e4ee2013c27301921cac05f81dd0592077c0e581d50092030c013863f094a02bc15c83fd08761c7c3909363152a4b1c4fd80e12369009e06180c9017e077416481d50092009c05b82992d360cc205bc0b7004e01240628378816f009c06180c9017e077416481df03aa012496386c905aa0de45718dea804f02fc22080bf093a077c05b81d50b9a1c74064872b03ba0944ae981df03aa173438f923d01860774164804906f2009c66a82990b0e4684a40850c818b4e6487540bf839207740ef81d5018a08ac13e80bf009207740ea81df03924b1cb0282c901861b2414c919301c2212a062c0870189039e24380e1014634f407340bf81d209cc11581dd03aa077c0e492c72c0a0de405f8449263a1f3c00e836a817f03a4b0281dd05920a6405f94f1179108ae0ee81d503be0724963960505920124139827d07fa1c7c390822b1e320b2458784490f9e140400e852723262894074422b81860a620e4c049273258140e49605152a077402486df1301086e0108b6484030ae40ee82ba83fb12940fcd19301d107c631991bc83df276ca7f85410a7628ec0ad8a3c82d30a540b440cb8d7e3602011c665019500660118018826304c41e641bb8d32130a09bc237026d0106020824e8357087c0fe41a58042173a0abc50302ad068610d85ea83334d2c0cf8669073905c6064829a82db092c17a41698bca1dd20a8c15111a9006600c81a4829b08e4257411d861e0c9c77d411180fa17f41868362820f14c40a8833b1d8103be24e934e815b1274934409b90ea003c2144009835600a4569800901364d4c0778ab915b207441dc88ed15aa4fbc4ee9237091e352c8828083811e0374923816d02e2020a04dc00915b203bc55c83b7013603bc55c81ab15a62b540149279246e27746a5823301ba0324088409b81360a040778ab907aa06ac5698ad500122b6439d80290ad61dfc2bc8acd015a119c31884910c4e495c7d5924d0d4e12cc5588acf075a48ec3fc87f110521f94032838b0a3e07e423740ad80122b640d58ad30efe026c14080ef157200a456581070daa48ec3f887e5015a06eca5a8ab12ae20bcc2638aa8815b02b4058800915b22b5408386c70daa2b2c0d58ad30af22b343bf81a10ad6026c14080ef157223b40148233067212fc992874307860664558828f03e22a62056c00915b2041c36786c70daa2b2c0d58ad30af22b343bf81a10ad6026c4768029023a08cc19c80c9097e079c9928743029a3b540cc939b015a3eaa08ec02901de2ae40d58ad324761fc43f287f90f0a026c140800915b2)))) (q (q (ReplayFast.packedGroup 6 0x32e02b8171011e043c00e816f2c3a5344a7786630e5a1104251848f01d62abc63183c729b21a74065860d074e0514a0c40cb84de0d5cb3a82d1234244ec06592f7285e55da075c05702e2023c00e844101d607041378029207a40bc81d8e731fc217b4a8741c182de015c220808f08ba148c0ca417182de198c00a868682df05c421d816e837f0f444ab821c836b137402c417182e20466047811882e30324082810b00aa023c0df414d91a20022057c029001239d40be902c802b05c400880af011e557400b810f094629b40b8848f087606d454a941915661a0c2448813029a316431983b5002a23920dac52d0367023c15640af821e1e4c0578347011e0c040d8c17f001102be0b8801702a6015c44f88750a121c9c047955d001e140c71e9687099e51cc396810f088202bc15181b10c3105c60b8810f0f2505c636280570882023c00e81710e0a00a40da82a311cd05c62b5810f0366123c0148170837f00a40dcd119001106d6014902f1ce640ec49190008367043c251801714da123c24f8c73005231144a38c988363127c22f41a78ad600240e8802d027e070c2c88c9083431b641db8e66833b00d420c410f811e0464087843b29da1c7c293819589464412087c4cd29da1c8438e808f2aba102c2d48057032a12ec25c85eb033a15642aa861913420aa4a76871f011e557411c94ef021e45941ad8db304ae0b2a0cec2390882023cafa81eb021e003c6984195811e557420585a9047211040ca95f503d604ac087800f1b65065620584a32b9d050e0a18008831745d443e8e3e82df128c047816f220905c644d927e82df53bc296416b9446338466e4163801204fc0e840d78182035c8b1890a80f701ec003811e82bf1ae471e415d80a220f20a6cab328321e7c409411d823a59ec1824147801e3032099d2f3230e0b2a08cc0110039038e2e4829f0b9503562708f0109de3f3a05ed637064e0c3c79040b780522f0a057c793034d02ae0c58b850f2e062c60940a5804e457204ec29d28da520204bc67305b5005610c83730029023617689e880eb5204a0481d480e35534057406b8a6a150453440618b92172c38f9630808705fc1a3403989464a34250922f090208ec22495b30e3e06cc0438a928023004403a800903a200e421d80430a7e01642e8854118920ed40e64043807210ec03091050ba2010c26784370052004403a82792d910186021806b02f2081c030406b807210b421d802903f200e4021843b087e56cc030d0f10d0d010e01c843b005249a4882842d03f209cc055948f00c100e603a81d100220d84021806b007244149468c2912a63f2a01cc0290b0e4c741bc8279291e0f0401c951f068501ae004821f003e14fc02c8871251a24444a98541263a31dc64a8a5317ee063c2ba80d307b2058404e878f038202c413c8342808700441648043277a12344384043abe6010c26794810052004403a86871fce441431f892b04e62f9a021c043220a3f9c34340438a0a142403585c502f201c40218ca280e3002429d8043191d01ae13e844880870044004807501aa0742008c27900ea00441f983cb07ea26cc343868d281207dc32e865b0086023c08c9231022e05340878441093e183cafa82730552031c0d08a1f01c5010e00883cb0d0e1a3402184370882174404b404380220f2c139827d07ea07dc34684cf0d0e196c32f83f3053a010c10782150a5601c4224847b094a2764014938f1b0a50ca021c01107960ddc139827d07ea07dc34684cf0d0e196c32f940913660fcc14e807500aa57d42b5806b0c5a010c21d8029271e00245748a8480870ef41e585d10052010a035c2e50a5655240bc820d011a1f2a021cab3115e50cc6c291bd00850156007810c8087486c555401186f20a741398011055201ac9fc827d00ea01541af820d040e08540b7816b008647d439e83d102ba1bbc0ca80a50df2275a052c8992d0e18dc0fe40438bca00344d994e70c7a010a02ac27306f20a749fc871f0e5a07dc37c8055001a48a43f140558e3e1cb40fb83c50df208941bc83510cb61a3c03a827d04e6004402a829d055201ac9fc801f06c219bc0a380a5086e1104a9a89a525e60adc0df40a58896133c2878133014a123c0e28d1506323394058815f017a02dc0b88c5d158e2e8c5218c1502c606e40c68b3882e31d040f786a5111e2234414887b246a06d45cb40b791ca235c1c28b0c814b1724882405586f20a749fc93af2a3e1cfc24091048023007c03a837904fa09cc02a961d053a4fe41b0866f005200240e880a5103e435ca39800f0056335469e91052c524b3c008868f233e0dfc0d88a15070a05ec61689530ff231dc5d989f7184502960e88029003e015415d829d186e2ba45428437088203a493280a50dde0f142e4836723250296b0e86870d1a242c32d819d19a90156b0e829d1c161be467780550d0e242c32d8cd480eb01d42138273002e520405283c913560de2052c075002e1a3428489b304e602941bc837f02de05acb61949a814b01d400b868d0a0a1424343865b03665024a40827304f209f4213801f046a0ddc1df92150e4205c415c835d014a466c42c964280eb01d41e48075002e50244d9829d06f202dc0b7816b03d25b0ca5241e980ea005c34689b328120a741bc80b70d0e0854ac0827d06c2142c01381e90876) (q (ReplayFast.packedGroup 6 0x132c12d85db008e0194621877d0d5603fc0808109012600bc0c894468123150402c406d988e22d403689cb03a901b611881d1116a312406f8be10d260bbc62580b1172a18cc1ec88b50d5607d40368783012208d2058cbe1116a02c4624874d18961cdc11c8c47058614644e58c3d03aa02cc06fcc43008e023402c40b38c621a4c1ec88b500c61aac0fa80df00da209c3ef80912912074498d935f027502c645a8239188e2f844b1896700c600a405881151886272c61e81d501a648d4415809103a204ec113812303be03fc0cb8193005e01e4a23409180c6034c1ec896312ce00a40d5818f03be03fc0488123005e02cc0b38164822b002445a80470bb502c645a844b047a02c462181ad116a011c08a40b1916a08ec11e81d100c630f40698549031e02c40ad8e4103a22f8449581a9001102c611d81d5005208f40e88063047206ac61e80d301fe02c45f080590436068c11f421b83a201640c781ab18960bbc10d423f941e302a11ec8b5027645a42ed423b939622d211cc2c30012311c3be88230f021f7c5f08519116a018c4e58c3d29124c6c9af8c4880cb22d40238c43188e2f841ec923d1892312c17786930d5601943188235939630f2118c8b502b601640048541189106460c881931816310c36094ac82cb0594206421b8d5651da0fcc2af04ae25c406641a3878a1adc0d141e39d0a0cb47294027804e054a0e7c71d039d076601390f88027004c10d41d3804e0712010c0210a95073e394825e82b30a2c02b4077acfe0562039c07700e5066e0b688c682df123c0fc4069834e01a40744155801e055209ad48b028d01061468b56807f04a4052403d807e010401e4117805204d2055c0ab03a612f44438116826b007401380e703c605ba073c01d039e078c01381d9009a0abc00890fb088210dc28882d701d21d740d3813501ce459a00ec029038a0abc00f801104fa09cc00e89250336004477c8f911f3e397c7ba88b3228d066e5e18d8504610076139827d002200a415782a901b202c400f8119045a013487d8441086e027c0749443062a066c0fc8bd5034e49a467183d106f6007411a8e6f1cf639e42348894846b03a45cc88a9092a598a0fdc1fb20a9040e089810303a60ec425e4233963e2db41ef8b28846339dc7f28a85157d05be0e580110a2e0162006c00d02dd031600680c482bf00340af411d801a047203ac00d00e9076e00681da800b001440340ab800a02aa092c005024908be002836a845b00144d64217800a085a10fc00514e9086e006821a8223001408840e7801a039a10cc00d0461085600682aa841f0014619420d800a0e620fec00506e105ce002817283f3001419e41f7801a17aa0f9c00d24e5040e002810283df001439541eb801a33520f4c0050ccd079e0028bc883cb00142cd41d5800a32f20e9c005117507360028a2083930014b4741c5800a547a0e1c00d23e90706002879080d7001403541b3800a124a0d3c005232506960068bea8337003455b4195800a52720c4c00d26f105c600288ae82db00348cf4133800a49d2093c00511d104660029534822f00143e94113800a275206ec0052a4103660028d1481af003469e40cd800a0332064c005047d031e0028a048183001450b40af800a2822047c00514a5022e00289f0810f00144f74083800a2802034c0050949018e0028a3880af001452a4023800a2932006c00d000b0464002401d83a200a46238ca115ce324a00ac1850011001600e80050046023c00a85a9047246248b883cb079245f415a812725e6460406b80dd01b2031c38f8d55297204fc02b800b068e0dcc4a44057811e0b2a00ec057003a03240318127005224ac1be40638f26022c21b8005001200a4882816d0b0e0d0202bc793000a005c536802900120744016813f068e21d40348bc1116a2bb41da87f50ff21f5c3ca80570cde140c34183372286094c24482691535015e00b81d1076a015c002808305921c1403181a68107005c034800903a204fc1a38029024e0f140f9931f068101a6002910480c70024011801526ae020c48f4005811e00540028112807317bc0c5400580d2018c0258057049608ec047801509024bac917871f007256cc08b84a1010e36cc0028eb92b7214ac26080c90b49018e034826f003a10dc0348053024e470c125823b011e005406491ef2b66045c24092eb245e141c27c8db30e3e1c7417e81c912ae06fc7f990a5213e018c0974069803a47a454d824d0476023c00a92eb245e1c7c94580c9018204cc08b80691b66002c0d2895707a202bc0df414382860162046c541001101ae52d806b011905be21682be811b02344f0416d8052207c0229118828b53dc52b412f805239d2076c13902ee03b2093c015011e0abc089410f919e4542085c4e11b090416974816c81db02c407681e703120282075d1810f2503860cd83d3068e0ca41898fa081b71ea415d82932859032e14683c3033e4a8409381e4818b095c13180e080470054138401d811e044c00ac195011e05bc39680150e3e07dc00e955d004606cc21d85288047032c082810b025e0304063816f0cc6023c011824b04de1cf46c481d2804700540b786630d0e036c06581050216032402a808f04fe008c06240db82de198c00a808f0d0e0072065c16f0cc61cb402b961d0196036c16e82910bd5) (ReplayFast.packedGroup 6 0x1a60928068812700cc00f8a40809b007c01982c123de0054af28441003e00cc160805305ae012c21b804d01261ed4283814b00e2441c18a8529045e01a2049c0bf0ece161c117404d9b2a142c0964033802a10dc22080190066013446185b50b0e4bbc0f6820c80670064019897b29020382019c019003e024a00ac441002a09c2018c16d03d5005613c8011086e110400a81d30062045c42a820d0b0e07b2018d0fb002b00c402880310f6a110421b801104f2007c15d841f0a0e01c400a81a716aa07f2018c445088210dc008827304f200cc00f82bb058200a413c8011003e10dc222800d00621314794875d063617b44d09471018500ce00f82c1057602d43da80cd001a2da42f680c901ee3ac47668ec30a9e00cc533815d19be1702064c13d0192057403840cd816a1ed400f80fd01f2391424c8e4d1c92161c320851b191502d666480b4819338ec73c8e6d119a39ea061cf9902423be2021c185008502f618081b1068d00fe00f9461007e0e3205ccaaf08e502de80a8d851f0502b6036812f063a0c2473040a3ad5e1b3caf7409186ee3bd2047d67d02a25a02042c3230439019623f8090805b0a340254023804600b42e28955010a00b401185c500ca023a042c0230882021400880b6810b019402c402d803e00b43a687b30e0a0194112404b80960af2016c01f005a09cc31f802d0e9a01941bc85cd040e021437e86b713ca21c2042d239010a07ca016c74d0146019491e802d04562aba051c74d143201943a680a306b6021437e840f039e2e440118065088206d2051d1f70d361a24032cc290f2630a40ad80ad00c6598c0ca944b2c51008e3a6923d0ba249a438b9503227215ac10280230df21a243308f0900c9008e934923d02a6540c2b587170ba2011400f81d10052018c02c80a30012008c05c89a300c9008e014802306de236205cc0e9074e15ac72980f7030a55ac9718126811f48f43a680eb0059019602c800903a2050401480630752150464f808f18620192044cad701720d940448b2081731ff457d4097ac26025a059c2c303c9024ea458092816305ac21681b2814f3b2c76a8ec71c76071c76140a38b2e050a03ec017194501ce99e8029002e328c031800900ae3284114837500e631e4727894680e712744e5934f1259016e13d807d05e209e43b382af054609bc053807329ba00c430d80a307ae016c1938f271ca63a9c04f8f16814f133c16891f080b70c041a3902f1d8e400402d81448147019c1938f271d4e1ee478b409fa2ea200c43588090ef61ffc89485ed2396333c9d493b1190e03cc99a407d806209e405e4073803e0032018c03120ae01cc5748f9e80e709ec742803100fa09e41378767207a05f413d8e851fda017403982b1001901ce74282cd20ad00c603e84451d0a00c404f827904de00643b3903d1fda3b54151817d00ba402c22080e900e6043a04fc4450baa3b5c7cf801f014e1104074809f01ce3b5204fc01f1f3e2f54742807d01ee3cec54380b90f56001c09f876f1075024e00b822c80970ae400cc2af013e0064159804b0b7609dc34186b303ed012e04f82e903de0abc02582a5013e00a400b8093014602c478b8f2b075e471c3df80690eca119c62840b1802e058a051c01702c6087204fc029054a012c15780a301620364066892b200a027c0fc954705c102c60f782af0032028c058804b018602cc90a871f03b64412059c2af01460a942fc8199033e4ac40fb40b1a37224ac2fc8599046e4c42051c2b301460abc0f7827904f609bc88c8396814700a422080e901460acc0068445055e07bc00480b101661b540ac40b38052002422281ef01664eec5d040b3805207bc22280a3088203a400482b3001a0abc05881590da208840f140b191a20872051c441055e46e4014844500320a9402581ef269e033404f80a307464ac435d81f6814706fc4ab814c812b035c1ab40198052025405980170146012c344865f003216840584019802e006406640b38d1a0252058c05903de02c2051c05903de028c058d1ef0395028e0f782af012a4eec8dc82792c02595c082826f0d121cb43308ed0812b01648f781ef016d017e064810c802b0c540958214801b00340228e82801b003400a843b00be416a00ac00d014600540f781fa802b003482a80e901463b4c00a903b04f200447ce9075012a1dcc19590091fd6412c1638174802b088c0069055006a0054267841510121dc40c28080802b003482a805909d641d4008801520750036051921f088203a421b9071001a06dc07181fc801b110421b80a30f6a03a42de905b0146014483684d10a3602c40d3800d191102c666195bd185d028e05182791f3a029e79880a300220cbc83a40a3808a3cc4741903b02fa002202fd055006a017c83a85f3082e20243b89427207609e40fd405f80be00d4008903b030a509c2f387690ee2174c2fb875710124e847ce84ad0a363cc40ab906c8127028c066401380260552048c0a7043d01b6022830080cb1d2449a40639892018c1088c4080c700242ed8065116a450c253931d0842272c61e806d03a2018c023815b1886312c2a88845104e5224623406d801231240488065116a4c7421d934e80cb22d44b1896700c600a45f080b1172a034403681af247a04ec625822702c2272c61e81d505de18d46248aaf0d26))) (q (ReplayFast.packedGroup 6 0x674124805d0876060c3ff8755283e174407488330006065c07b80b103924e7c35580a101521b2c052851d000208ca002c0070022004c0028058800f0044033801b0792133c00880130a260074009801f0022249400d83bd227624bca1a819d10121dec3ae80af01ea047c003941e8037011401b801b04f2014200dc0370036007c009827903c2005c008837904e600fc9fc8029001a028c039816a803700dc0078279003e09cc04d887528e60de401880ab02d20f4401181d305760a0400d403b80f601843d8804c806f09e401b801100cd00de13c801f007a045c0098011124a0f0c139803b06f227944388037045d00f600f8279007a522c0258013002209cc002885506f2016428989df2b1e0324055403d8026007c0088279124a09cc002803b06f200f402c851327a6563c06580aa807b004c00f892500760014a1a93f9007a08bc539817f004601040df403d802600f44929435125e10644048771010201fc07e8093087609c201dc03d00de018401d804d101201740bf941a80cf00a42ea4047808e02cc1a3404780ce04fc173804680cf2ab409f82328067016c00c82a314ae2404033402d805a00ca04bc0970065019616180648083010401940cb8586040a002c00501a90316062803281930b0c08e40c785860492061c2c302210306002834c80430b0c01040bf858609a205eca37006502d600285b2815f001468640ab985a00ca052c8590065024e0028c06812322ac019408d800a3592045c0051f61021e0028fb6810b00146b54083800a3eba03dc0051f2101c60028fb880df001477c406b800a3e6a034c0051f1501860028e5e80b700147c64057800a0cda029c0051f3d01360028f74809300147cc4043809a0d1a01bc1370b3208dc28b84f702f2482a00dc36106f24fe40b88ab325a25062002c01b04a6014c009803701c2230c00f80430092015c6c284cf0406001202bc05706223a6a02bc01b20fe0c7483c4037806e014c00f81e90087004c02d830b15d201146be801b00863a248468ed91e76015c3d5405b808a094c23640578ef21dbc83c8ed9030a03d403d40438036407c185902e806f014c01b80430011014e00980110052006c12996b0806f00dc00d804506020c8c72a403786160c5c1a3401b8026006c008801b003e016c129803702520294202403784a62494022803d04aa015c121812f043a44ac3d5401b84a6016c00f8037008a09fc132826300c21edcb2080530035018609a85b4806f00dc00f805b04a60184267806902520764160406984a600442678fd50baa0ddc1074061806e007c02d825300c204a405282c080c300dc02d80111b0a015a01bc06100b6011412991dd04fe007c01b812900c71c1c160406180b6094c030809d0052249a030c25300b6011400f827f00c61984920826d272a04d401bc053006e0182031c25300b6007c2da948b02660b0202dc06b00b601a498f806303ba032a035c06b00d2007c129811701b501ae02d8069071e011412982cb03ae016c034804504a6533c13f406980b6018c0f0825300d200fe0088129007e5a440aa406980b6018c0eb8253008a09b400f827f272a0d4c0a382fb0401018e04d805a80c3011403081131e4e0c8c817405b853a016a030d0e90602060472d405b8216094c0149384807700ec9c28bc30831015e1298a2c80a70c74042405183a60d0a012c3b301a218cc1ed873b00f200943e487eb113a0004167910f050900963ca80a102ee0092023c0570106021c443808a806715f4023932d0065011e0238062809b05fc03640478052011c0e88bb3015e15f411b804d008e00241b78bb12cda1fe441487850fea1f5c11483d500a219dc029808d17524d3c2cc848f0342187c5d38d05246a45ec07689f9066d014e00480ef0a822ea2028c57d00462ed2026c57d00460edc5da4047ad1a2ebc5d9802300120dbc5d8853b008e03045e389cb28962ee2023c0090a764a3c2a08ba91756011c5d6403380122e1c019968d009a2f5c5e880c1044e4cf458c91e9031a0ddc5c182f3030e034c2e8849d17710136b468b870046007c5e7872307962df400b804b05e62c4c140876b075e4da46e2403380661b14026968d00a25792026c04d03a101461bb8b8c809b2e1c019804d175e54ac24b80ae809b5a345e64033970e01345e98739006501365d9873b170e00ce99e91e906ee221c0638b05044e4a3c49d853b16f62ea40238b78802b004c02d8ed6802711041388445088210dc00a80330026332caf283bd0ba2007c0b7838306ce046415d826f009a02f410b8091220901362e8816f0f6a157c88240138f2600cc00a801f088a0c040298015002600cc21b8441088a02f40b9805105461ed445f826f009a4c740309104809b039450681c3009a40e481b84d101710136055802303cd004e0198015003e11140268aaf0602004c02980bd02e6014415181fe80a70abc1548009008608040e24013802a11140268aaf006610dc22089a51c16004c1548c032bf201bc30a4013817a225c285801300d5013609882188067024c267804d003e00cc160826f00a6012c00a84370882111405a87b5103e141c0388705042a01a4a1f87930416225c0e04069a3d244fc4c68068816b0054222801f00660b041378437088202f43c991e907f20fdc89f871f0e42081c104852d0916) (q (ReplayFast.packedGroup 5 0x1a1ca04865f000609bc04b80090016012c4c68021018e473c88c400b800a00040038ccb000609bc04b80092812066c12b86872bca47a41de800b28e606ec882400b808e4462001c0070002001466586870cbe196c32e868d013a57948f4800d001e1424a3988750016053c0c4815f166a05c40088013015a03f4001857f030a020a009c0070002001466586870cba0034af2800f029e2cd443a94730cb6002c32f818923d2004c10b808906e6000a009c001000e00148f48ccb2bca1a34006850928e61a1c32d800f10ea002c32f815f002206240b8816b074e2acc09c84cf0cde004c00f806d010a01c40458173010e015c07880fb0c3e18742008afd033a0aa454480b70fb21ffc0bd80790379004602d884300d500360008010800f001400080152bca003c00383f9004a51cca35814f0e3e09bc05d812b0312031c04b4007802a00140078001199647a4af281390026007c1de8007003209bca1f91cf0546025c2ae947302a604ac33580090ad6003406380b30186069421685430876252444b81cc801b0034053801d1fa203740f887fc800f0054002800123d257941f28013003e249413f815310ea026c2678077011e0d040ce88090fa2001c0b882eb229602fa003c0f503d2041a002c0450f26008c000800521ae009c1378019003e00a40368013001a40bc7638fe1206e17bc4f1818b01d21ffc21d87570f4240c2002c79300520004011806d004e09bc00c801f000a012c1408013001a029c8178fe1205a001c81e80bb005e17bca8786d109d650fc00d807300fa188c00b854325a23192013c023001e0014000801f2916009413f8027155e099c4ad800b0d12227c3434027800200a402d4025801e000400f88c313fa04a4031827e80471e4c00080430011005600080290029006e000801f018a00b498f4007801a40bc7f085ef0f61001601480070002004c00f801b009e09bc151802521ae33bc14e802b000a1b14011801700be51cc0a980950d062abc05c809100ca084a012c00700360a8c00f800d04de013c00c81390002004c05e80a70f260076036902f207a00e47f09001005e10042f784eb0ffe0174a8791cb0c061ee404f945f02921ec404c80f3115a0e04012401b80021e4c02d4011816a0022003c029000206e2002c0010026007c03a80328003011413c80050002001c0138342800f0014000839f003500060028051099e0e9c00d83bd07920f2c00283f300aa033c0088013001e053c335856b00520002001cad7130e2aaa000c005001e006c0a7812b0236026c13983770026007c0088925011a0184006807b00a601a402680c10076012401a817b0802) (ReplayFast.packedGroup 0 0x2280050002007c0038ccb2bca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35755 : (runProg 6 (evenMask 217) (s35755,get4 s35755 0) p35755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h76 h84 h86 h88 h90 h100 h102 h108 h116 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7399 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z739 15),(R Z4766 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5647 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6546,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3832,Z7581,(R (R Z166 u20 20) u36 36)⟩,⟨Z1023,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1023,Z1023⟩,⟨Z2019,(R (R (R Z5799 u38 38) u102 102) u120 120),Z2019,Z2019⟩,⟨Z2986,(R Z6802 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z378,(R (R Z4112 u76 76) u120 120),Z378,Z378⟩,⟨(R Z1283 u90 90),(R (R Z5055 u76 76) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2171,Z5982,Z2171,Z2171⟩,⟨Z3226,Z7043,Z3226,Z3226⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4598 u38 38) u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1465,(R Z5441 u124 124),Z1465,Z1465⟩,⟨(R Z2369 u38 38),Z6226,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3394,Z7189,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R Z7492 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4834,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R (R (R Z5677 u38 38) u102 102) u120 120),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z6623,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,Z7635,(R u65 Z226 65)⟩,⟨Z1075,(R (R Z4963 u76 76) u120 120),Z1075,Z1075⟩,⟨Z2065,(R (R (R Z5815 u38 38) u102 102) u120 120),Z2065,Z2065⟩,⟨(R u44 Z3074 44),Z6868,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4184 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1301 26),(R Z5125 u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u44 Z2198 44),(R Z6046 u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3250 127),(R Z7082 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4636,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R Z5461 u120 120),Z1496,Z1496⟩,⟨(R Z2396 u102 102),Z6346,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3465,Z7215,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R Z7513 u88 88),(R u1 Z45 1)⟩,⟨Z811,(R Z4856 u120 120),Z811,Z811⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5719 u38 38) u102 102),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2875,Z6720,Z2875,Z2875⟩⟩,⟨⟨(R u86 Z276 86),Z4006,Z7669,(R u86 Z276 86)⟩,⟨(R (R u86 Z1128 86) u88 88),(R Z5007 u76 76),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2122,(R Z5836 u120 120),Z2122,Z2122⟩,⟨(R u127 Z3166 127),Z6916,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z472,Z4454,Z472,Z472⟩,⟨Z1361,(R (R Z5159 u38 38) u102 102),Z1361,Z1361⟩,⟨(R u44 Z2258 44),(R Z6115 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3269 63),Z7107,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,(R Z4710 u120 120),Z693,Z693⟩,⟨Z1530,Z5495,Z1530,Z1530⟩,⟨Z2478,Z6403,Z2478,Z2478⟩,⟨Z3525,Z7244,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R Z7545 u88 88),(R u1 Z102 1)⟩,⟨(R Z941 u20 20),(R Z4887 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1920 u102 102),(R Z5747 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),Z6751,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4064 u76 76),Z7758,(R u79 Z341 79)⟩,⟨Z1181,(R Z5035 u76 76),Z1181,Z1181⟩,⟨Z2145,(R Z5862 u124 124),Z2145,Z2145⟩,⟨Z3208,Z6972,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z518 15),Z4512,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨Z2342,Z6166,Z2342,Z2342⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩,⟨⟨Z716,(R Z4744 u76 76),Z716,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5599 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6487,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,(R Z7308 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z7409 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),(R (R Z4804 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5652 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6563,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3860,Z7590,(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1046 u22 22),(R Z4916 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2027,(R (R Z5803 u38 38) u102 102),Z2027,Z2027⟩,⟨(R (R (R Z3015 u90 90) u114 114) u124 124),Z6808,(R (R (R Z3015 u90 90) u114 114) u124 124),(R (R (R Z3015 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z392,(R Z4120 u76 76),Z392,Z392⟩,⟨(R u26 Z1289 26),Z5091,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2181,Z5995,Z2181,Z2181⟩,⟨(R u63 Z3232 63),Z7049,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,(R (R Z4606 u38 38) u102 102),Z618,Z618⟩,⟨Z1470,Z5447,Z1470,Z1470⟩,⟨(R Z2374 u38 38),Z6246,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3418,Z7201,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R Z7499 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4838,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),Z5689,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2788 86),Z6658,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,Z7641,(R u65 Z237 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2104,(R Z5820 u120 120),Z2104,Z2104⟩,⟨(R u63 Z3125 63),Z6889,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4334 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1305 26),(R Z5135 u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2237 u108 108),Z6059,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7086 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4648,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1501 26),(R (R Z5474 u38 38) u102 102),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2401,(R Z6358 u88 88),Z2401,Z2401⟩,⟨Z3491,Z7220,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R Z7518 u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4869 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R (R Z5723 u38 38) u102 102) u124 124),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2883,Z6725,Z2883,Z2883⟩⟩,⟨⟨(R u86 Z287 86),Z4018,Z7677,(R u86 Z287 86)⟩,⟨Z1141,(R Z5011 u76 76),Z1141,Z1141⟩,⟨Z2133,Z5842,Z2133,Z2133⟩,⟨Z3187,(R Z6948 u88 88),Z3187,Z3187⟩⟩,⟨⟨Z481,(R Z4464 u124 124),Z481,Z481⟩,⟨Z1366,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1366,Z1366⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨(R u63 Z3273 63),Z7112,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z697,Z4720,Z697,Z697⟩,⟨(R u86 Z1540 86),Z5499,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2501 u108 108),Z6415,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3542,Z7251,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R Z7551 u88 88),(R u65 Z117 65)⟩,⟨(R Z969 u115 115),(R Z4892 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1978,(R Z5751 u120 120),Z1978,Z1978⟩,⟨(R u113 Z2956 113),Z6757,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,(R Z4076 u76 76),Z7832,Z349⟩,⟨Z1202,(R (R Z5040 u76 76) u124 124),Z1202,Z1202⟩,⟨(R u44 Z2149 44),(R Z5871 u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3212,Z6994,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4520 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,Z5189,Z1400,Z1400⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨Z3351,Z7154,Z3351,Z3351⟩⟩,⟨⟨Z720,(R (R Z4749 u76 76) u124 124),Z720,Z720⟩,⟨Z1627,(R Z5606 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2538 113),Z6499,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3593,(R Z7313 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7422,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z4809,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z5659,Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6575,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z194,Z3864,Z7604,Z194⟩,⟨(R u86 Z1053 86),(R Z4920 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2038,(R (R Z5807 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u63 Z3024 63),Z6819,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z401,Z4146,Z401,Z401⟩,⟨(R u26 Z1293 26),Z5097,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2185 u108 108),Z6015,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3237 63),Z7057,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4613 u38 38) u102 102) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1480,(R Z5452 u124 124),Z1480,Z1480⟩,⟨Z2380,Z6302,Z2380,Z2380⟩,⟨Z3452,(R Z7205 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R Z7503 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4845,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1800 100),(R Z5700 u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2814 63),Z6695,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3959,Z7646,Z247⟩,⟨(R u86 Z1120 86),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2109,Z5824,Z2109,Z2109⟩,⟨(R u127 Z3151 127),(R Z6903 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4360 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1309 26),Z5141,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u44 Z2243 44),Z6075,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3260 127),(R Z7093 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,(R Z4668 u124 124),Z676,Z676⟩,⟨(R u26 Z1507 26),(R (R (R Z5478 u38 38) u102 102) u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6370 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3500,Z7228,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R Z7525 u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4873 u38 38) u102 102) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),Z5734,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),Z6731,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4034,Z7696,(R u15 Z308 15)⟩,⟨Z1167,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1167,Z1167⟩,⟨(R u44 Z2137 44),Z5849,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3195,(R Z6955 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4480 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1377,Z5168,Z1377,Z1377⟩,⟨Z2318,Z6139,Z2318,Z2318⟩,⟨(R u127 Z3300 127),Z7118,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z706,(R Z4732 u124 124),Z706,Z706⟩,⟨(R Z1549 u90 90),Z5505,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2505 u108 108),Z6451,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3551,Z7264,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7562 u88 88),(R u65 Z129 65)⟩,⟨(R u84 Z1004 84),(R Z4898 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2004,(R (R Z5791 u38 38) u102 102),Z2004,Z2004⟩,⟨Z2966,(R Z6793 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z359,(R Z4092 u76 76),Z359,Z359⟩,⟨Z1235,(R (R Z5045 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2153,Z5955,Z2153,Z2153⟩,⟨Z3217,Z7021,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z556 79),(R Z4544 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1407 26),Z5431,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2352,Z6190,Z2352,Z2352⟩,⟨Z3359,Z7169,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),Z4756,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1631,(R (R Z5620 u38 38) u102 102),Z1631,Z1631⟩,⟨(R u49 Z2548 49),Z6526,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3614,Z7331,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,Z7433,(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4827,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1736 u36 36),(R (R Z5673 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2750,Z6599,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z211 1),Z3874,Z7629,(R u1 Z211 1)⟩,⟨Z1063,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1063,Z1063⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5811 u38 38) u102 102) u120 120),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),Z6832,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4164,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1297 26),Z5101,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨(R u63 Z3244 63),Z7069,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4618 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,Z5457,Z1490,Z1490⟩,⟨Z2387,Z6315,Z2387,Z2387⟩,⟨Z3460,(R Z7209 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R Z7508 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),(R (R Z4850 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1848 100),(R Z5706 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2847 127),Z6714,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3990,Z7659,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R (R Z5003 u38 38) u76 76) u102 102),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2115,Z5828,Z2115,Z2115⟩,⟨(R u127 Z3162 127),Z6909,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R (R Z4436 u38 38) u102 102),Z459,Z459⟩,⟨Z1341,(R Z5146 u124 124),Z1341,Z1341⟩,⟨(R u44 Z2249 44),Z6098,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3265 63),Z7097,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,(R Z4686 u124 124),Z689,Z689⟩,⟨Z1516,Z5487,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6394 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3517,Z7236,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R Z7532 u88 88),(R u1 Z89 1)⟩,⟨Z917,Z4882,Z917,Z917⟩,⟨Z1912,Z5739,Z1912,Z1912⟩,⟨(R u49 Z2932 49),Z6737,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4042 u124 124),Z7740,(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2141,(R Z5857 u120 120),Z2141,Z2141⟩,⟨Z3199,Z6961,Z3199,Z3199⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4500,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1389,(R Z5175 u120 120),Z1389,Z1389⟩,⟨Z2328,Z6154,Z2328,Z2328⟩,⟨Z3319,Z7124,Z3319,Z3319⟩⟩,⟨⟨Z711,(R Z4739 u76 76),Z711,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5587,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z6466,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3569,Z7288,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z146,Z3828,Z7568,Z146⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4902 u120 120),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2010,(R (R Z5795 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u26 Z2980 26),(R Z6797 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z369,(R Z4104 u76 76),Z369,Z369⟩,⟨Z1274,(R (R Z5051 u76 76) u120 120),Z1274,Z1274⟩,⟨Z2167,Z5967,Z2167,Z2167⟩,⟨Z3222,(R Z7039 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4593 u38 38) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5437,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2360,Z6199,Z2360,Z2360⟩,⟨Z3378,Z7179,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z732 15),Z4761,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),(R (R Z5624 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2608 49),Z6535,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3618,Z7343,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7400 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z4767,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5648 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6547,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3842,Z7584,(R (R Z167 u20 20) u36 36)⟩,⟨Z1037,(R Z4913 u76 76),Z1037,Z1037⟩,⟨Z2022,(R (R (R Z5800 u38 38) u102 102) u124 124),Z2022,Z2022⟩,⟨Z2997,(R Z6804 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z380,(R (R Z4114 u76 76) u124 124),Z380,Z380⟩,⟨(R Z1285 u90 90),(R (R Z5056 u76 76) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2172,Z5983,Z2172,Z2172⟩,⟨Z3227,Z7044,Z3227,Z3227⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4600 u38 38) u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1467,Z5442,Z1467,Z1467⟩,⟨(R Z2370 u38 38),Z6227,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3395,Z7190,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7493 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4835 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z5678 u38 38) u102 102) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6631,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7636,(R u65 Z227 65)⟩,⟨(R u86 Z1107 86),(R (R Z4964 u76 76) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u100 Z2074 100),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u44 Z3087 44),Z6879,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4188,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1302 26),Z5127,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2229,(R Z6047 u88 88),Z2229,Z2229⟩,⟨(R u127 Z3251 127),(R Z7083 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4638 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R Z5462 u124 124),Z1497,Z1497⟩,⟨(R Z2398 u102 102),Z6347,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3467,Z7216,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7514 u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4857 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1857 100),(R (R Z5720 u38 38) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2880 u52 52),Z6721,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u86 Z281 86),Z4008,Z7671,(R u86 Z281 86)⟩,⟨Z1129,(R Z5008 u76 76),Z1129,Z1129⟩,⟨Z2125,Z5839,Z2125,Z2125⟩,⟨Z3175,(R Z6918 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u26 Z475 26),Z4456,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1362,(R (R Z5160 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u44 Z2261 44),Z6118,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3270 63),Z7108,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z694,(R Z4712 u120 120),Z694,Z694⟩,⟨(R u86 Z1534 86),(R Z5496 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2494,Z6406,Z2494,Z2494⟩,⟨Z3536,Z7247,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R Z7546 u88 88),(R u1 Z104 1)⟩,⟨(R u84 Z948 84),Z4888,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1922 u102 102),(R Z5748 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),Z6752,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4070 u76 76),Z7764,(R u79 Z343 79)⟩,⟨Z1190,(R Z5036 u76 76),Z1190,Z1190⟩,⟨Z2146,(R Z5863 u120 120),Z2146,Z2146⟩,⟨Z3209,Z6975,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4517 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1395 26),Z5183,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2343,Z6174,Z2343,Z2343⟩,⟨Z3325,Z7136,Z3325,Z3325⟩⟩,⟨⟨Z717,(R Z4745 u76 76),Z717,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5601,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6490,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3579,(R Z7309 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z7410 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z745 79),Z4806,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5654 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z6566,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3861,Z7593,(R u84 Z179 84)⟩,⟨(R Z1048 u22 22),(R Z4917 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2028,(R (R (R Z5804 u38 38) u102 102) u120 120),Z2028,Z2028⟩,⟨(R (R Z3016 u90 90) u114 114),Z6811,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z394,Z4140,Z394,Z394⟩,⟨(R u26 Z1290 26),(R (R Z5093 u38 38) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2182,Z5999,Z2182,Z2182⟩,⟨(R u63 Z3233 63),Z7052,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4608 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,Z5449,Z1471,Z1471⟩,⟨Z2375,Z6255,Z2375,Z2375⟩,⟨Z3432,(R Z7202 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R Z7500 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R (R Z4840 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1791,(R Z5690 u120 120),Z1791,Z1791⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6659,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,Z7642,(R u65 Z238 65)⟩,⟨(R u86 Z1111 86),(R Z4987 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2105,(R Z5821 u124 124),Z2105,Z2105⟩,⟨(R u63 Z3127 63),Z6894,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4336 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1306 26),(R Z5136 u124 124),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2238 u108 108),Z6062,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7087 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4652,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5475 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6359 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3495,Z7223,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R Z7520 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4870 u38 38) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,(R (R Z5724 u38 38) u102 102),Z1871,Z1871⟩,⟨(R Z2884 u52 52),Z6727,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u86 Z290 86),Z4022,Z7684,(R u86 Z290 86)⟩,⟨Z1142,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1142,Z1142⟩,⟨Z2134,Z5843,Z2134,Z2134⟩,⟨Z3188,(R Z6949 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z492,Z4468,Z492,Z492⟩,⟨Z1369,(R (R Z5164 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2300,Z6130,Z2300,Z2300⟩,⟨(R u63 Z3274 63),Z7114,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z702,(R (R Z4722 u120 120) u124 124),Z702,Z702⟩,⟨(R u86 Z1541 86),(R Z5500 u120 120),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2502 u108 108),Z6423,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3545,Z7253,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7553 u88 88),(R u65 Z126 65)⟩,⟨(R u84 Z998 84),Z4894,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1993,(R Z5752 u124 124),Z1993,Z1993⟩,⟨(R u113 Z2958 113),Z6763,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,(R Z4078 u76 76),Z7839,Z353⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5041 u76 76),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u44 Z2150 44),(R (R Z5872 u120 120) u124 124),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3214,Z7000,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4522,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,(R (R Z5190 u120 120) u124 124),Z1401,Z1401⟩,⟨Z2348,Z6185,Z2348,Z2348⟩,⟨Z3352,Z7157,Z3352,Z3352⟩⟩,⟨⟨Z721,(R Z4750 u76 76),Z721,Z721⟩,⟨Z1628,Z5607,Z1628,Z1628⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6507,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3595,(R Z7318 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7423,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z4810 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5660 u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z6579,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3866,Z7611,(R u1 Z199 1)⟩,⟨(R u86 Z1057 86),(R Z4953 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2039,(R (R (R Z5808 u38 38) u102 102) u120 120),Z2039,Z2039⟩,⟨(R u63 Z3025 63),Z6822,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4154 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1294 26),Z5098,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2186 u108 108),Z6023,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3238 63),Z7058,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1481,Z5453,Z1481,Z1481⟩,⟨Z2381,Z6306,Z2381,Z2381⟩,⟨Z3454,(R Z7206 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R Z7504 u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z786 79),(R Z4846 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1817 u115 115),(R Z5702 u120 120),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u63 Z2815 63),Z6710,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,(R Z3974 u76 76),Z7648,Z249⟩,⟨(R u86 Z1121 86),(R Z4996 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2110,(R Z5825 u120 120),Z2110,Z2110⟩,⟨(R u127 Z3152 127),Z6904,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4364 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1310 26),Z5142,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u44 Z2245 44),Z6079,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3261 127),(R Z7094 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z680,Z4672,Z680,Z680⟩,⟨Z1510,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6375 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3501,Z7229,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7527 u88 88),(R u65 Z71 65)⟩,⟨Z864,(R (R (R Z4874 u38 38) u102 102) u124 124),Z864,Z864⟩,⟨(R Z1896 u38 38),(R Z5735 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6734 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4036,Z7705,(R u15 Z309 15)⟩,⟨Z1168,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1168,Z1168⟩,⟨(R u44 Z2138 44),(R (R Z5850 u120 120) u124 124),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3196,(R Z6957 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4482,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1381,(R Z5169 u120 120),Z1381,Z1381⟩,⟨Z2319,Z6143,Z2319,Z2319⟩,⟨(R (R Z3316 u120 120) u124 124),Z7119,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z707,(R Z4733 u76 76),Z707,Z707⟩,⟨Z1553,(R (R Z5506 u120 120) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2509 49),Z6454,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3563,Z7274,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7563 u88 88),(R u65 Z130 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4899 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2006,(R (R Z5792 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u26 Z2972 26),(R Z6794 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z364,(R Z4096 u76 76),Z364,Z364⟩,⟨(R u26 Z1236 26),(R Z5046 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2154,Z5958,Z2154,Z2154⟩,⟨Z3218,Z7033,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z557 79),(R Z4546 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1410 26),Z5432,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2354,Z6194,Z2354,Z2354⟩,⟨Z3372,Z7172,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),Z4757,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1644,(R (R Z5621 u38 38) u102 102),Z1644,Z1644⟩,⟨(R u49 Z2549 49),Z6527,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3615,Z7332,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7489 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R (R Z4829 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1737 u38 38),(R (R Z5674 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,Z6603,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3875,Z7632,(R u1 Z213 1)⟩,⟨Z1064,(R Z4959 u76 76),Z1064,Z1064⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5812 u38 38) u102 102) u124 124),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3057 127),Z6847,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨(R u26 Z1298 26),(R (R Z5118 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2191 44),Z6031,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3247 63),Z7070,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4620 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,Z5458,Z1492,Z1492⟩,⟨Z2390,Z6323,Z2390,Z2390⟩,⟨Z3462,(R Z7211 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R Z7510 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z4852,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5707 u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u127 Z2852 127),(R Z6717 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3992,Z7660,(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5004 u76 76),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2116,(R Z5833 u124 124),Z2116,Z2116⟩,⟨(R u127 Z3163 127),Z6910,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z460,Z4438,Z460,Z460⟩,⟨Z1343,Z5147,Z1343,Z1343⟩,⟨(R u44 Z2252 44),Z6099,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3266 63),Z7098,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,(R Z4688 u124 124),Z690,Z690⟩,⟨(R u26 Z1519 26),Z5490,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2454,(R Z6398 u88 88),Z2454,Z2454⟩,⟨Z3519,Z7237,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R Z7537 u88 88),(R u1 Z90 1)⟩,⟨Z934,Z4883,Z934,Z934⟩,⟨Z1917,(R Z5740 u120 120),Z1917,Z1917⟩,⟨(R u113 Z2940 113),Z6738,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4044 u124 124),Z7752,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R Z5030 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,(R Z5858 u124 124),Z2142,Z2142⟩,⟨Z3200,Z6967,Z3200,Z3200⟩⟩,⟨⟨Z512,(R Z4502 u120 120),Z512,Z512⟩,⟨Z1390,(R Z5176 u124 124),Z1390,Z1390⟩,⟨Z2329,Z6155,Z2329,Z2329⟩,⟨Z3320,Z7126,Z3320,Z3320⟩⟩,⟨⟨Z712,(R Z4740 u76 76),Z712,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5589 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z6467,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3572,Z7289,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,Z7571,(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4903 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2013,(R (R Z5796 u38 38) u102 102),Z2013,Z2013⟩,⟨(R u26 Z2981 26),(R Z6798 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z370,(R Z4106 u76 76),Z370,Z370⟩,⟨Z1277,(R (R Z5052 u76 76) u124 124),Z1277,Z1277⟩,⟨Z2168,(R Z5974 u88 88),Z2168,Z2168⟩,⟨Z3223,Z7040,Z3223,Z3223⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4594 u38 38) u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1447,Z5438,Z1447,Z1447⟩,⟨Z2361,Z6207,Z2361,Z2361⟩,⟨Z3380,Z7181,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z734 15),Z4763,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1655,Z5634,Z1655,Z1655⟩,⟨(R u49 Z2609 49),Z6538,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3619,Z7363,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z7401 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z4800,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5649,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6555,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3854,Z7587,(R u84 Z173 84)⟩,⟨Z1038,(R Z4914 u76 76),Z1038,Z1038⟩,⟨Z2024,(R (R Z5801 u38 38) u102 102),Z2024,Z2024⟩,⟨(R (R Z3012 u114 114) u124 124),(R Z6805 u88 88),(R (R Z3012 u114 114) u124 124),(R (R Z3012 u114 114) u124 124)⟩⟩,⟨⟨Z383,(R (R Z4116 u76 76) u124 124),Z383,Z383⟩,⟨(R Z1286 u90 90),Z5089,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2179,Z5990,Z2179,Z2179⟩,⟨Z3228,Z7046,Z3228,Z3228⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4602 u38 38) u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1468,Z5443,Z1468,Z1468⟩,⟨Z2371,Z6230,Z2371,Z2371⟩,⟨Z3397,Z7194,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R Z7494 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4836 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R (R Z5679 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6639,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,Z7637,(R u65 Z232 65)⟩,⟨(R u86 Z1108 86),(R Z4965 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5818,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z3093 u52 52),Z6884,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4326,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1303 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨(R u127 Z3252 127),(R Z7084 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4644 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,Z5463,Z1499,Z1499⟩,⟨(R Z2399 u102 102),(R Z6350 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3488,Z7217,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R Z7515 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4858,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5721 u38 38) u102 102),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2881 u52 52),Z6722,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z284,(R (R Z4014 u38 38) u102 102),Z7672,Z284⟩,⟨Z1130,(R (R Z5009 u76 76) u120 120),Z1130,Z1130⟩,⟨Z2130,(R Z5840 u120 120),Z2130,Z2130⟩,⟨Z3177,(R Z6946 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u26 Z476 26),(R Z4458 u120 120),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1363,(R (R Z5161 u38 38) u102 102),Z1363,Z1363⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6122,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3271 63),Z7110,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,(R Z4714 u124 124),Z695,Z695⟩,⟨(R u86 Z1535 86),(R Z5497 u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2495,Z6410,Z2495,Z2495⟩,⟨Z3538,Z7248,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R Z7548 u88 88),(R u65 Z115 65)⟩,⟨(R u84 Z949 84),Z4890,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1923,Z5749,Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z6754,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4072 u76 76),Z7765,(R u79 Z344 79)⟩,⟨Z1191,(R Z5038 u76 76),Z1191,Z1191⟩,⟨(R u44 Z2147 44),(R (R Z5869 u120 120) u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3210,Z6981,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4518 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1397 26),(R Z5187 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2344,(R Z6177 u88 88),Z2344,Z2344⟩,⟨Z3326,Z7144,Z3326,Z3326⟩⟩,⟨⟨Z718,(R Z4747 u76 76),Z718,Z718⟩,⟨Z1606,Z5604,Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6494,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3589,(R Z7310 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7412,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4807,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5655,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z6567,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3862,Z7595,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u86 Z1051 86),(R (R Z4918 u76 76) u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2029,Z2029⟩,⟨(R (R (R Z3017 u90 90) u114 114) u124 124),Z6817,(R (R (R Z3017 u90 90) u114 114) u124 124),(R (R (R Z3017 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z397,Z4142,Z397,Z397⟩,⟨(R u26 Z1291 26),Z5094,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2183 u108 108),Z6003,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3234 63),(R Z7054 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4610 u38 38) u102 102) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,Z5450,Z1478,Z1478⟩,⟨Z2377,(R Z6294 u88 88),Z2377,Z2377⟩,⟨Z3434,(R Z7203 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R Z7501 u88 88),Z35⟩,⟨(R u15 Z766 15),Z4842,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1796 100),Z5692,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2806,Z6667,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3886,Z7643,(R u65 Z239 65)⟩,⟨(R u86 Z1112 86),(R (R Z4988 u76 76) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2107,Z5822,Z2107,Z2107⟩,⟨(R u63 Z3128 63),Z6900,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1307 26),Z5137,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2240 u108 108),Z6063,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3257 127),(R Z7088 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,Z4658,Z669,Z669⟩,⟨Z1504,(R (R Z5476 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6362 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3496,Z7226,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R Z7521 u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4871 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1892 u38 38),Z5726,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2885 u52 52),Z6729,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R Z295 u102 102),Z4026,Z7687,(R Z295 u102 102)⟩,⟨Z1153,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1153,Z1153⟩,⟨Z2135,(R Z5847 u120 120),Z2135,Z2135⟩,⟨Z3191,(R Z6950 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z503,Z4470,Z503,Z503⟩,⟨Z1370,Z5165,Z1370,Z1370⟩,⟨Z2303,Z6131,Z2303,Z2303⟩,⟨(R u127 Z3293 127),Z7116,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z703,(R (R Z4724 u120 120) u124 124),Z703,Z703⟩,⟨Z1542,(R Z5503 u120 120),Z1542,Z1542⟩,⟨(R Z2503 u108 108),Z6434,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3546,Z7255,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R Z7555 u88 88),(R u65 Z127 65)⟩,⟨(R u84 Z999 84),(R Z4895 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2001,(R (R Z5789 u38 38) u102 102),Z2001,Z2001⟩,⟨Z2961,(R Z6765 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z354,(R (R (R Z4086 u38 38) u76 76) u102 102),Z7851,Z354⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5043 u76 76),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u44 Z2151 44),(R Z5899 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3215,Z7018,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),Z4538,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1404,(R Z5191 u120 120),Z1404,Z1404⟩,⟨Z2349,Z6186,Z2349,Z2349⟩,⟨Z3353,Z7159,Z3353,Z3353⟩⟩,⟨⟨Z722,Z4753,Z722,Z722⟩,⟨Z1629,(R (R Z5618 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2546 49),Z6518,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3596,(R Z7319 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7424,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R Z4811 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5661 u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),Z6587,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,Z7617,(R u1 Z200 1)⟩,⟨(R u86 Z1058 86),(R Z4954 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2040,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2040,Z2040⟩,⟨(R u63 Z3036 63),Z6828,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4156 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1295 26),(R Z5099 u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2187,Z6026,Z2187,Z2187⟩,⟨(R u63 Z3239 63),Z7067,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4615 u38 38) u102 102) u124 124),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1482,(R (R Z5455 u38 38) u102 102),Z1482,Z1482⟩,⟨Z2384,Z6310,Z2384,Z2384⟩,⟨Z3456,(R Z7207 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R Z7505 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),(R Z4847 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1845 100),Z5704,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2826 63),Z6711,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,(R Z3976 u76 76),Z7650,Z258⟩,⟨(R u86 Z1122 86),(R Z4998 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2112,(R Z5826 u124 124),Z2112,Z2112⟩,⟨(R u127 Z3153 127),Z6905,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4424,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1311 26),Z5144,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u44 Z2246 44),Z6087,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3263 127),Z7095,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z682,Z4678,Z682,Z682⟩,⟨(R u26 Z1512 26),(R (R Z5480 u38 38) u102 102),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6386 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3505,Z7231,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3759,(R Z7529 u88 88),Z87⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4875 u38 38) u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1897,(R Z5736 u124 124),Z1897,Z1897⟩,⟨(R u49 Z2926 49),Z6735,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4038 u120 120),Z7717,(R u15 Z320 15)⟩,⟨Z1171,(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),Z1171,Z1171⟩,⟨(R u44 Z2139 44),(R Z5851 u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3197,(R Z6958 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4488,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1382,(R Z5170 u124 124),Z1382,Z1382⟩,⟨Z2326,Z6146,Z2326,Z2326⟩,⟨Z3317,Z7121,Z3317,Z3317⟩⟩,⟨⟨Z708,(R Z4736 u76 76),Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5507 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),Z6455,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3564,Z7277,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R Z7566 u88 88),Z139⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4900,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2007,(R (R (R Z5793 u38 38) u102 102) u120 120),Z2007,Z2007⟩,⟨Z2977,(R Z6795 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z365,(R Z4098 u76 76),Z365,Z365⟩,⟨(R u26 Z1241 26),(R Z5047 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2155,Z5959,Z2155,Z2155⟩,⟨Z3220,Z7037,Z3220,Z3220⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4590 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1413,(R (R Z5434 u38 38) u102 102),Z1413,Z1413⟩,⟨Z2355,Z6195,Z2355,Z2355⟩,⟨Z3373,(R Z7174 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4759 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1645,(R (R (R Z5622 u38 38) u102 102) u120 120),Z1645,Z1645⟩,⟨(R u49 Z2550 49),Z6530,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3616,Z7336,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R Z7490 u88 88),(R u65 Z26 65)⟩,⟨Z758,Z4831,Z758,Z758⟩,⟨(R u100 Z1753 100),(R (R Z5675 u38 38) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2755,Z6607,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z3878,Z7633,(R u65 Z221 65)⟩,⟨Z1065,(R Z4960 u76 76),Z1065,Z1065⟩,⟨(R u100 Z2061 100),(R (R Z5813 u38 38) u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3063 127),Z6865,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4174,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1299 26),Z5123,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2192 44),Z6034,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3248 127),Z7071,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4630,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,Z5459,Z1494,Z1494⟩,⟨Z2393,Z6327,Z2393,Z2393⟩,⟨Z3463,(R Z7213 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,(R Z7511 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z4853,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1851 100),(R (R Z5717 u38 38) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2855 u115 115) u120 120),Z6718,(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3998,Z7666,(R (R Z273 u22 22) u38 38)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5005 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2119,Z5834,Z2119,Z2119⟩,⟨(R u127 Z3164 127),Z6911,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4444,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1355,(R (R Z5157 u38 38) u102 102),Z1355,Z1355⟩,⟨(R u44 Z2254 44),Z6102,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3267 63),Z7100,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,(R Z4704 u124 124),Z691,Z691⟩,⟨(R u86 Z1528 86),(R Z5491 u120 120),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u44 Z2465 44),(R Z6399 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3521,Z7238,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7538 u88 88),(R u1 Z91 1)⟩,⟨(R Z938 u20 20),Z4885,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1918 u102 102),(R Z5741 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),Z6747,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4046,Z7753,(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R Z5032 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,Z5859,Z2143,Z2143⟩,⟨Z3201,Z6970,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z513 15),(R Z4506 u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1392,Z5177,Z1392,Z1392⟩,⟨Z2338,Z6162,Z2338,Z2338⟩,⟨Z3321,Z7127,Z3321,Z3321⟩⟩,⟨⟨Z714,(R (R (R Z4742 u38 38) u76 76) u102 102),Z714,Z714⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5596 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),Z6478,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3574,Z7292,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3830,Z7577,(R (R Z164 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4906 u76 76),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2015,(R (R Z5797 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2982,(R Z6799 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z372,(R Z4108 u76 76),Z372,Z372⟩,⟨Z1280,(R Z5053 u76 76),Z1280,Z1280⟩,⟨Z2169,(R Z5975 u88 88),Z2169,Z2169⟩,⟨Z3224,Z7041,Z3224,Z3224⟩⟩,⟨⟨Z579,(R (R Z4595 u38 38) u102 102),Z579,Z579⟩,⟨Z1452,Z5439,Z1452,Z1452⟩,⟨Z2364,Z6218,Z2364,Z2364⟩,⟨Z3392,Z7184,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),Z4764,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),(R Z5636 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),Z6539,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,Z7379,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7404 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z743 79),Z4801,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5650 u120 120) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6562,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3858,Z7588,(R u100 Z174 100)⟩,⟨(R Z1045 u22 22),(R Z4915 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2025,(R (R Z5802 u38 38) u102 102),Z2025,Z2025⟩,⟨(R (R (R Z3013 u90 90) u114 114) u124 124),Z6806,(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z3013 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z386,(R Z4118 u76 76),Z386,Z386⟩,⟨Z1287,Z5090,Z1287,Z1287⟩,⟨Z2180,Z5991,Z2180,Z2180⟩,⟨Z3229,Z7047,Z3229,Z3229⟩⟩,⟨⟨Z586,(R (R Z4604 u38 38) u102 102),Z586,Z586⟩,⟨Z1469,(R (R Z5445 u38 38) u102 102),Z1469,Z1469⟩,⟨(R Z2373 u38 38),Z6231,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3399,Z7198,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7497 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4837,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),Z5683,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6647,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,Z7639,(R u65 Z233 65)⟩,⟨(R u86 Z1109 86),(R Z4980 u76 76),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2083,Z5819,Z2083,Z2083⟩,⟨Z3124,(R Z6887 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4328,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1304 26),Z5134,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2236 u108 108),Z6054,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7085 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4646,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R (R Z5473 u38 38) u102 102),Z1500,Z1500⟩,⟨(R Z2400 u102 102),(R Z6354 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3489,Z7218,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R Z7516 u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4868 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R Z5722 u38 38) u102 102) u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2882 u52 52),Z6724,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4016 u38 38) u102 102),Z7674,(R u86 Z285 86)⟩,⟨Z1135,(R (R Z5010 u76 76) u124 124),Z1135,Z1135⟩,⟨Z2131,(R Z5841 u124 124),Z2131,Z2131⟩,⟨Z3185,(R Z6947 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u26 Z478 26),(R Z4460 u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1364,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1364,Z1364⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6123,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3272 63),Z7111,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z696,(R Z4716 u124 124),Z696,Z696⟩,⟨Z1536,Z5498,Z1536,Z1536⟩,⟨Z2500,Z6411,Z2500,Z2500⟩,⟨Z3539,Z7250,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R Z7550 u88 88),(R u65 Z116 65)⟩,⟨(R u84 Z951 84),(R Z4891 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1977,(R (R Z5750 u120 120) u124 124),Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z6756,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4074 u76 76),Z7768,(R u79 Z346 79)⟩,⟨Z1192,(R (R Z5039 u76 76) u120 120),Z1192,Z1192⟩,⟨(R u44 Z2148 44),(R Z5870 u120 120),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3211,Z6985,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4519 u38 38) u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1398 26),(R Z5188 u124 124),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2345,(R Z6178 u88 88),Z2345,Z2345⟩,⟨Z3328,Z7151,Z3328,Z3328⟩⟩,⟨⟨Z719,(R (R Z4748 u76 76) u120 120),Z719,Z719⟩,⟨Z1617,(R Z5605 u120 120),Z1617,Z1617⟩,⟨(R u113 Z2537 113),Z6495,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3591,(R Z7311 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7416,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4808,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5656,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6571,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3863,Z7596,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u86 Z1052 86),(R (R Z4919 u76 76) u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2030,(R (R Z5806 u38 38) u102 102),Z2030,Z2030⟩,⟨Z3018,Z6818,Z3018,Z3018⟩⟩,⟨⟨(R Z400 u88 88),Z4144,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1292 26),Z5095,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2184 u108 108),Z6007,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3235 63),Z7056,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4612 u38 38) u102 102) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,(R Z5451 u120 120),Z1479,Z1479⟩,⟨Z2378,Z6298,Z2378,Z2378⟩,⟨Z3451,(R Z7204 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R Z7502 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4844,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1798 100),(R Z5699 u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2811 63),Z6670,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3943,Z7645,Z244⟩,⟨(R u86 Z1119 86),(R (R Z4989 u76 76) u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2108,Z5823,Z2108,Z2108⟩,⟨(R u63 Z3140 63),Z6901,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4358 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1308 26),(R (R Z5139 u38 38) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2241,Z6067,Z2241,Z2241⟩,⟨(R u127 Z3259 127),(R Z7091 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4660,Z671,Z671⟩,⟨(R u26 Z1506 26),(R (R Z5477 u38 38) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3498,Z7227,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3749,(R Z7524 u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4872 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u38 38),Z5732,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,Z6730,Z2912,Z2912⟩⟩,⟨⟨Z300,Z4030,Z7690,Z300⟩,⟨Z1154,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1154,Z1154⟩,⟨Z2136,(R Z5848 u124 124),Z2136,Z2136⟩,⟨Z3194,(R Z6952 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4478 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1371,Z5167,Z1371,Z1371⟩,⟨Z2304,Z6135,Z2304,Z2304⟩,⟨(R u127 Z3294 127),Z7117,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z705,(R Z4728 u120 120),Z705,Z705⟩,⟨(R u86 Z1546 86),(R Z5504 u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2504,Z6450,Z2504,Z2504⟩,⟨Z3547,Z7256,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R Z7556 u88 88),(R u65 Z128 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4897,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2002,(R (R Z5790 u38 38) u102 102),Z2002,Z2002⟩,⟨Z2965,(R Z6779 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z356,(R (R (R Z4088 u38 38) u76 76) u102 102),Z356,Z356⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5044 u76 76) u120 120),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u44 Z2152 44),Z5954,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3216,Z7020,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z555 79),(R Z4542 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1406 26),(R Z5192 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2351,Z6187,Z2351,Z2351⟩,⟨Z3357,Z7162,Z3357,Z3357⟩⟩,⟨⟨Z723,Z4755,Z723,Z723⟩,⟨Z1630,(R (R Z5619 u38 38) u102 102),Z1630,Z1630⟩,⟨(R u49 Z2547 49),Z6519,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,Z7321,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z7427,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),Z4812,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5662,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),Z6595,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,Z7622,(R u1 Z201 1)⟩,⟨(R u86 Z1059 86),(R Z4955 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2050,(R (R Z5810 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u63 Z3037 63),Z6829,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4158,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1296 26),(R Z5100 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2188 u108 108),Z6027,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3242 63),(R Z7068 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1483,Z5456,Z1483,Z1483⟩,⟨Z2386,Z6311,Z2386,Z2386⟩,⟨Z3458,(R Z7208 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7506 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4848,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5705 u120 120) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 Z2846 127),Z6713,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3978,Z7651,(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R Z4999 u76 76) u120 120),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2113,Z5827,Z2113,Z2113⟩,⟨(R u127 Z3154 127),Z6908,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,(R (R Z4434 u38 38) u102 102),Z455,Z455⟩,⟨(R u26 Z1314 26),(R Z5145 u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u44 Z2248 44),Z6095,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3264,Z7096,Z3264,Z3264⟩⟩,⟨⟨Z688,Z4680,Z688,Z688⟩,⟨(R u26 Z1513 26),(R Z5486 u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6387 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3506,Z7234,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7530 u88 88),Z88⟩,⟨(R u86 (R u84 Z902 84) 86),(R Z4881 u124 124),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1911,Z5737,Z1911,Z1911⟩,⟨(R u49 Z2927 49),Z6736,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4040 u120 120),Z7729,(R u79 Z328 79)⟩,⟨Z1174,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z1174,Z1174⟩,⟨(R u44 Z2140 44),Z5853,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3198,Z6959,Z3198,Z3198⟩⟩,⟨⟨(R Z510 u90 90),Z4498,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1388,Z5172,Z1388,Z1388⟩,⟨Z2327,Z6147,Z2327,Z2327⟩,⟨Z3318,Z7122,Z3318,Z3318⟩⟩,⟨⟨Z709,(R Z4738 u76 76),Z709,Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5508 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z6458,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3566,Z7279,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z7567,Z141⟩,⟨(R u84 Z1010 84),(R (R Z4901 u120 120) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2009,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2009,Z2009⟩,⟨(R u26 Z2978 26),(R Z6796 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z366,(R Z4100 u76 76),Z366,Z366⟩,⟨Z1273,(R Z5050 u76 76),Z1273,Z1273⟩,⟨Z2156,Z5962,Z2156,Z2156⟩,⟨Z3221,Z7038,Z3221,Z3221⟩⟩,⟨⟨Z567,(R (R Z4592 u38 38) u102 102),Z567,Z567⟩,⟨(R u84 Z1425 84),Z5436,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2358,Z6198,Z2358,Z2358⟩,⟨Z3375,Z7178,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z731 15),Z4760,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),(R (R (R Z5623 u38 38) u102 102) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2551 49),Z6534,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3617,Z7342,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R Z7491 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4833,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5676 u38 38) u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2764,Z6615,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3879,Z7634,(R u65 Z225 65)⟩,⟨Z1069,(R Z4962 u76 76),Z1069,Z1069⟩,⟨(R u100 Z2063 100),(R (R (R (R Z5814 u38 38) u102 102) u120 120) u124 124),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R (R Z3068 u115 115) u124 124),Z6867,(R (R Z3068 u115 115) u124 124),(R (R Z3068 u115 115) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4176,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1300 26),(R Z5124 u120 120),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u44 Z2197 44),Z6035,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3249 127),Z7081,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4634,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,Z5460,Z1495,Z1495⟩,⟨(R Z2395 u102 102),Z6343,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3464,(R Z7214 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R Z7512 u88 88),(R u1 Z44 1)⟩,⟨(R Z810 u76 76),Z4855,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5718 u38 38) u102 102),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2863,Z6719,Z2863,Z2863⟩⟩,⟨⟨Z275,Z4002,Z7667,Z275⟩,⟨(R u86 Z1127 86),(R Z5006 u76 76),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2121,(R (R Z5835 u120 120) u124 124),Z2121,Z2121⟩,⟨(R u127 Z3165 127),Z6913,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4446,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1356,(R (R Z5158 u38 38) u102 102),Z1356,Z1356⟩,⟨(R u44 Z2255 44),(R Z6114 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3268 63),Z7106,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z692,Z4708,Z692,Z692⟩,⟨Z1529,(R Z5492 u124 124),Z1529,Z1529⟩,⟨(R u44 Z2472 44),Z6402,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3524,Z7241,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7539 u88 88),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),(R Z4886 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u102 102),(R Z5744 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6750 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4052 u76 76),Z7755,(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R (R Z5033 u76 76) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,(R (R Z5860 u120 120) u124 124),Z2144,Z2144⟩,⟨Z3203,Z6971,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z517 15),(R Z4508 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1393,Z5178,Z1393,Z1393⟩,⟨Z2339,Z6163,Z2339,Z2339⟩,⟨Z3323,Z7131,Z3323,Z3323⟩⟩,⟨⟨Z715,(R Z4743 u76 76),Z715,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5597,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),Z6486,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,(R Z7307 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3831,Z7578,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4910 u76 76),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2016,(R (R Z5798 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u26 Z2984 26),(R Z6800 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z377,(R (R Z4110 u76 76) u120 120),Z377,Z377⟩,⟨(R Z1282 u90 90),(R (R (R Z5054 u76 76) u120 120) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2170,Z5978,Z2170,Z2170⟩,⟨Z3225,Z7042,Z3225,Z3225⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4596 u38 38) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1464,(R Z5440 u120 120),Z1464,Z1464⟩,⟨Z2367,Z6219,Z2367,Z2367⟩,⟨Z3393,(R Z7188 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z737 15),(R Z4765 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1657 u88 88),Z5643,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6543,Z2700,Z2700⟩,⟨Z3632,Z7393,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35755 ok35755)
