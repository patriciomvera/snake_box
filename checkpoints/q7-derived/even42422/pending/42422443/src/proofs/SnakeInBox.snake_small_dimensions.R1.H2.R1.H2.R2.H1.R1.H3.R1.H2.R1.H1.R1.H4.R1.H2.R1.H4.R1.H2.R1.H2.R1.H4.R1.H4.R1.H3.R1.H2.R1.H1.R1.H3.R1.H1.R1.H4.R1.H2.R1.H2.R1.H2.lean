import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 1004423676336767044) (lf 57349)) (node (lf 11544100996) (lf 85767007469584) (lf 7231952432688632627242) (lf 11544100996)) (node (lf 57729796874249) (lf 8264925065921484406828) (lf 57729796874249) (lf 57729796874249)) (node (lf 133056612319426) (lf 963883578277150798) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 11342520455) (lf 3359067) (lf 6789068426640514777096) (lf 11342520455)) (node (lf 12684992683) (lf 8322023440) (lf 7674728343549600366652) (lf 12684992683)) (node (lf 53331750412305) (lf 954858784151896110) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 909801897895477256) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 116561319460880) (lf 8560280116893024223240) (lf 10403094675)) (node (lf 1387172460663029780) (lf 9150359765465805717532) (lf 8560280157574954451026) (lf 1387172460663029780)) (node (lf 14832804037) (lf 1080966172667019322) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 1004413777510744084) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 1008913531397734458) (lf 6789167512429386874900) (lf 51131384569869)) (node (lf 103916332482716) (lf 783718698971414568) (lf 103916332482716) (lf 103916332482716)) (node (lf 68725718605909) (lf 116553870311496) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 1004411580500721714) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3506497) (lf 1044943972181205062) (lf 1204363)) (node (lf 819750800968704134) (lf 92367298560016) (lf 7231970451485188653106) (lf 819750800968704134)) (node (lf 1053962173196812426) (lf 94563100852268) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911015) (lf 8855446079352376918102) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3162467) (lf 8560036922513145774088) (lf 1155085)) (node (lf 1071961176664227982) (lf 136347495530512) (lf 9002956967253887303740) (lf 1071961176664227982)) (node (lf 132506252353743) (lf 927837189072076846) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952529) (lf 1004393985764278284) (lf 17248952529) (lf 17248952529))) (node (node (lf 14295474325) (lf 981891931620196380) (lf 7305676342096147333132) (lf 14295474325)) (node (lf 1515577) (lf 8855274910680699322396) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248573974) (lf 9150539925943575281722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283625) (lf 860288695038050342) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730837) (lf 113262784528456) (lf 8560117993903508357140) (lf 121508719730837)) (node (lf 1597507) (lf 8264979106917989695528) (lf 1597507) (lf 1597507)) (node (lf 105180088500219139439820828) (lf 116556554731592) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8657969249) (lf 891813887665029176) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1155205) (lf 3457353) (lf 945870277333106768) (lf 1155205)) (node (lf 12416524455) (lf 95662343831568) (lf 9003056040948131495986) (lf 12416524455)) (node (lf 1695823) (lf 9150512896649229615148) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 105015306608690) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 85771370446980) (lf 3375481) (lf 7674674271766769500168) (lf 85771370446980)) (node (lf 7583834157) (lf 1080981565829988368) (lf 8117504248913009967172) (lf 7583834157)) (node (lf 102158438020456222074355730) (lf 1116988373421981742) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 1004411577950584844) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416376981) (lf 107213659013160) (lf 8560136003903971360780) (lf 12416376981)) (node (lf 1531963) (lf 1116978477548503068) (lf 1531963) (lf 1531963)) (node (lf 2040021) (lf 113254932774976) (lf 2040021) (lf 2040021)) (node (lf 16846315739) (lf 1044957720237375526) (lf 16846315739) (lf 16846315739))) (node (node (lf 778255) (lf 963883583041880142) (lf 7748524305053594992660) (lf 778255)) (node (lf 97926681115943859833552900) (lf 963862685005971496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 981897974504865868) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 882810542942093372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 1098999263142838335) (lf 11208351879)) (node (lf 102815948431499) (lf 102258876825616) (lf 8117459206319666413624) (lf 102815948431499)) (node (lf 131405532717199) (lf 819750798014988334) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250187) (lf 860278797419986952) (lf 16846250187) (lf 16846250187))) (node (node (lf 9346855575561) (lf 3383707) (lf 8117450172732132589576) (lf 9346855575561)) (node (lf 102266796662930) (lf 7600815248872875294748) (lf 9003002008747719229510) (lf 102266796662930)) (node (lf 64327135158341) (lf 1080963973643862070) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 860278798225293332) (lf 2023543) (lf 2023543))) (node (node (lf 6107127827) (lf 107214598111286) (lf 8560199054298754662412) (lf 6107127827)) (node (lf 1548349) (lf 8265123215508996046876) (lf 1548349) (lf 1548349)) (node (lf 121510733373595) (lf 116556554731584) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056887) (lf 936842187357421610) (lf 1056887) (lf 1056887))) (node (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 6936777503711955402790) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 8855392010868080934952) (lf 118211393151111) (lf 118211393151111)) (node (lf 17248821457) (lf 1008926169741606988) (lf 17248821457) (lf 17248821457)) (node (lf 3490077) (lf 1044938474623066172) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 1098986074036666436) (lf 90119)) (node (lf 30239724199943) (lf 85770228695056) (lf 8560136020396645777450) (lf 30239724199943)) (node (lf 58829979623499) (lf 819749695013699628) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 9150593980134220103758) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3178845) (lf 7674512142180183867400) (lf 2885787659)) (node (lf 1417357) (lf 117653516124176) (lf 9002893916859104002108) (lf 1417357)) (node (lf 44535388905489) (lf 1116988373153153070) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911055) (lf 945830694914506760) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 131954482479120) (lf 6789068428839538032652) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 783712102170083356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295802005) (lf 954865381221662778) (lf 14295802005) (lf 14295802005)) (node (lf 66528306077753) (lf 1004418175557320724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736230924) (lf 4832362531) (lf 6789203541226405904404) (lf 85837127663781805736230924)) (node (lf 12684984476) (lf 8855220874082240544808) (lf 12684984476) (lf 12684984476)) (node (lf 68725718605853) (lf 131948912148552) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 1004418177570586674) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1089541) (lf 3195205) (lf 936859785985917002) (lf 1089541)) (node (lf 1035927981531652230) (lf 94562832187408) (lf 7305793456577180106802) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 1080958476085690412) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 1080981566635507798) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3211625) (lf 7305676339897124077576) (lf 24740957921293)) (node (lf 3154485265) (lf 1008919572671741968) (lf 7453376426261984362564) (lf 3154485265)) (node (lf 131956429430990) (lf 9150539919346505515054) (lf 131956429430990) (lf 131956429430990)) (node (lf 7986913395) (lf 801717705861644300) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 878301994170105896) (lf 7231952416195958210572) (lf 1237015)) (node (lf 35737953558569) (lf 954848888547180572) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577650887) (lf 9150548933142830039098) (lf 16577650887) (lf 16577650887)) (node (lf 16712114361) (lf 882810541465698342) (lf 16712114361) (lf 16712114361))) (node (node (lf 8117414157133615939732) (lf 131954482479176) (lf 7453331363877431509012) (lf 8117414157133615939732)) (node (lf 680003) (lf 92364077531176) (lf 680003) (lf 680003)) (node (lf 123709890928797) (lf 1117010363385823304) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249018081) (lf 1004413779926663224) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1613957) (lf 3260747) (lf 1044957723055947856) (lf 1613957)) (node (lf 128104447402121) (lf 1008901980485435408) (lf 8117414170323392626744) (lf 128104447402121)) (node (lf 100948774286038799349235726) (lf 8265105209906579554348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136355549880488) (lf 107764958093380) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 94568470126724) (lf 3473785) (lf 9002839845076273135624) (lf 94568470126724)) (node (lf 7583637521) (lf 119855089664016) (lf 9002956971651933814852) (lf 7583637521)) (node (lf 133605361377491) (lf 100060658925622) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131123) (lf 1004417075508805644) (lf 8121131123) (lf 8121131123))) (node (node (lf 10805747849) (lf 878304193596047406) (lf 7674728317161321299980) (lf 10805747849)) (node (lf 94905178124558541550600218) (lf 981870486714155036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 123151745384512) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 860285396771553322) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 1117005970372755534) (lf 7674755343157132083220) (lf 1319055)) (node (lf 116561454579844) (lf 1116985074618269736) (lf 116561454579844) (lf 116561454579844)) (node (lf 1843297) (lf 113258019799116) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 891816086688284732) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3162451) (lf 1099005860212703327) (lf 13356032135)) (node (lf 1053944579064430763) (lf 1008908577555300368) (lf 8117477220718175928376) (lf 1053944579064430763)) (node (lf 8781650092566125297806) (lf 9150422825756193669166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1966314) (lf 860285394489851912) (lf 1966314) (lf 1966314))) (node (node (lf 5435957261) (lf 3539327) (lf 7748524298456525225992) (lf 5435957261)) (node (lf 1089973376620322962) (lf 756690507627036700) (lf 8560226109981379395658) (lf 1089973376620322962)) (node (lf 51132995510293) (lf 9150539923744552026166) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 1004400583371014164) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 963877534855512118) (lf 8560226075896518934540) (lf 12550643867)) (node (lf 4094124077) (lf 1116978477817331740) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 1117010363385823296) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 1044928579018416170) (lf 1007727) (lf 1007727))) (node (node (lf 4362346513) (lf 1080987068958376032) (lf 7674674288259443916838) (lf 4362346513)) (node (lf 1035941177349128326) (lf 8265123222106065813544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 876645) (lf 123153624596556) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 1099000917242314812) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1004413780866187334) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 837761893560287248) (lf 8560172049193664806954) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 837764097012875308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 8265123246295321624660) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3318163) (lf 6272640657369000624136) (lf 10403029131)) (node (lf 7449468971) (lf 136347495497744) (lf 7674755365147364638780) (lf 7449468971)) (node (lf 62128917192777) (lf 963865983540887598) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1044940126038065160) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748299120674179547148) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 783712105391308828) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206549) (lf 102262903472186) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872496543863466164280) (lf 1044916484390510612) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 103914386186381) (lf 116561319460928) (lf 9002812830075578630164) (lf 103914386186381)) (node (lf 516143) (lf 819747495990444072) (lf 516143) (lf 516143)) (node (lf 68725987057741) (lf 963883575726948424) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445859000902036996286) (lf 1098976173398679602) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1004418179181199434) (lf 1409392645)) (node (lf 7046766631) (lf 963864884028997648) (lf 7453376416366379712562) (lf 7046766631)) (node (lf 51132727140421) (lf 1008900880974053420) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500509225) (lf 1117024657305698416) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 7231925392399170682888) (lf 80999653353768227677749252)) (node (lf 7583686697) (lf 963886874261880848) (lf 8560181070686570725444) (lf 7583686697)) (node (lf 50033618231379) (lf 9150548926545760272430) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 1004403881369075724) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237127) (lf 107213658587176) (lf 8117396131735627300876) (lf 1237127)) (node (lf 8120705081) (lf 1080949679992602652) (lf 8120705081) (lf 8120705081)) (node (lf 15101255893) (lf 113254932742208) (lf 15101255893) (lf 15101255893)) (node (lf 16712016057) (lf 1004413778718703654) (lf 16712016057) (lf 16712016057))) (node (node (lf 270363) (lf 116553870311459) (lf 9002857866071852417044) (lf 270363)) (node (lf 1728707) (lf 981877083783823400) (lf 1728707) (lf 1728707)) (node (lf 123160135155868) (lf 1080987063388209224) (lf 123160135155868) (lf 123160135155868)) (node (lf 3187075) (lf 1004418177973239864) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 990907373118521426) (lf 2617319431)) (node (lf 1044936279962468488) (lf 100059853537296) (lf 7453367412465659838520) (lf 1044936279962468488)) (node (lf 114912858300615) (lf 6863008546213539004462) (lf 114912858300615) (lf 114912858300615)) (node (lf 7181262891) (lf 120959097626716) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723147) (lf 3219847) (lf 7674692286165279014920) (lf 5301723147)) (node (lf 11216124835160998084624) (lf 1117024657037197328) (lf 8117477228414757322822) (lf 11216124835160998084624)) (node (lf 8043744303020015894674) (lf 1080963973643763766) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 990868890211549196) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319049) (lf 954870335063883822) (lf 9002893890470824935436) (lf 1319049)) (node (lf 103916399583387) (lf 7896134290838605381660) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694859) (lf 1008919572671742016) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329235005) (lf 860290894329774122) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 1008922877850550356) (lf 8117504222524730900500) (lf 1269903)) (node (lf 56630687948871) (lf 1008898681950797864) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944728738600452128) (lf 1080980466318344268) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326221) (lf 936853738470637628) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133315338245) (lf 3342675) (lf 6789032397843495747592) (lf 40133315338245)) (node (lf 1417261) (lf 5100797968) (lf 9002947957855609290808) (lf 1417261)) (node (lf 44535523156041) (lf 927837185984954414) (lf 44535523156041) (lf 44535523156041)) (node (lf 1966252) (lf 860290892048072712) (lf 1966252) (lf 1966252))) (node (node (lf 1812111379) (lf 107213658325008) (lf 7674755336560062316552) (lf 1812111379)) (node (lf 4094058517) (lf 774704902110019612) (lf 9002956974950468698186) (lf 4094058517)) (node (lf 14832804051) (lf 1116992771468492854) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 846758100181942292) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 1116999922186387510) (lf 8560280119092047478796) (lf 12550627467)) (node (lf 4362575917) (lf 774711499716657192) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956933029609626) (lf 119855089664064) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 1004403883919212594) (lf 909407) (lf 909407))) (node (node (lf 15100813469) (lf 131954482577520) (lf 7674728331454972461094) (lf 15100813469)) (node (lf 57729259987013) (lf 9150666016837537234984) (lf 57729259987013) (lf 57729259987013)) (node (lf 876579) (lf 7896161339924160348238) (lf 876579) (lf 876579)) (node (lf 3227943) (lf 909834883244310596) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1004418178912763974) (lf 1597573)) (node (lf 127005875314855) (lf 954855485616750608) (lf 6936804531906789441586) (lf 127005875314855)) (node (lf 120410416439435) (lf 1008900880973955116) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577798375) (lf 1117009264142909524) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3473761) (lf 7453232278088559411208) (lf 13624270987)) (node (lf 131403384971407) (lf 117653516156944) (lf 8560226102284798001212) (lf 131403384971407)) (node (lf 101553901350691461298487368) (lf 95665833738286) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194321) (lf 666609717040283660) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537312403) (lf 927848736091652124) (lf 6789149493632830849036) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 837755296893321244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 1116994970222952506) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 1099000914557960212) (lf 16712130805) (lf 16712130805))) (node (node (lf 121506840682645) (lf 131954482479168) (lf 7453313349478921994260) (lf 121506840682645)) (node (lf 4362575929) (lf 9150404808059149271080) (lf 4362575929) (lf 4362575929)) (node (lf 51132995575837) (lf 981901273039798344) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067521) (lf 882810542673657912) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 1044946171204460618) (lf 10000343173)) (node (lf 3825541129) (lf 94566321848336) (lf 9002920932959310135346) (lf 3825541129)) (node (lf 12249052440094493458500) (lf 7822347323339725979692) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 108807751456828358694338600) (lf 122605479125012) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017453136196747268) (lf 3506545) (lf 6936804508817045258248) (lf 81000834017453136196747268)) (node (lf 4362444841) (lf 1117009263874179088) (lf 8117477227315245695044) (lf 4362444841)) (node (lf 102158438020456222141603906) (lf 9150593962542034059310) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 882810539720867852) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 963877533915988008) (lf 7305757406889440149516) (lf 14429642899)) (node (lf 136901614297257) (lf 954848888547246108) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843415) (lf 123151745351744) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 990896932522786854) (lf 8389615707) (lf 8389615707))) (node (node (lf 221207) (lf 123158389325900) (lf 8117450179329202356244) (lf 221207)) (node (lf 97926681115943860034904130) (lf 92367298756648) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 794719) (lf 131949717749832) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1044936275599810616) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 1098993765584724050) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 963870381587218448) (lf 8560172056890246201400) (lf 90068884532266470469812234)) (node (lf 114912858267791) (lf 7896026214343152943150) (lf 114912858267791) (lf 114912858267791)) (node (lf 1925323) (lf 630578720997998600) (lf 1925323) (lf 1925323))) (node (node (lf 11745222791) (lf 3441021) (lf 9002857859474782650376) (lf 11745222791)) (node (lf 102816619585683) (lf 6715371533333206204444) (lf 8117513257211776352326) (lf 102816619585683)) (node (lf 1744981) (lf 1008906378532159542) (lf 1744981) (lf 1744981)) (node (lf 16645005554) (lf 1044957718492545036) (lf 16645005554) (lf 16645005554))) (node (node (lf 1269787) (lf 1080971124630487086) (lf 9002902897670079692812) (lf 1269787)) (node (lf 9224227824150620029098) (lf 9150539909450900865052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 981901273039798336) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227422780) (lf 1004410480452206634) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1564823) (lf 981902379597906006) (lf 9002956945263654748180) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 7822347321140702724136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305041) (lf 1008923970718318668) (lf 15101305041) (lf 15101305041)) (node (lf 3326229) (lf 990896933999181884) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 7674476113383164837896) (lf 79791760605864921497911300)) (node (lf 12684992683) (lf 119852807749648) (lf 9003002001051137835064) (lf 12684992683)) (node (lf 53331750412361) (lf 1080959575597252654) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960527) (lf 882780300131205128) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422773267) (lf 13086752784) (lf 9002947931467330224136) (lf 3422773267)) (node (lf 7852236857) (lf 7895981168451274506268) (lf 9002956978249003581520) (lf 7852236857)) (node (lf 134705007206611) (lf 954865381221597242) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 1004410478975811604) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129505521677) (lf 107214866579514) (lf 6936723450620822208532) (lf 51129505521677)) (node (lf 4094009373) (lf 9150359772062875484200) (lf 4094009373) (lf 4094009373)) (node (lf 53332555817037) (lf 1117024657037197376) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 882810542271004722) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 783712100156669968) (lf 8560280133385698639910) (lf 417827)) (node (lf 57729259986953) (lf 783720897457799212) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 9150539936938691559502) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 945863680263340100) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 1044942878508122180) (lf 90117)) (node (lf 1376388) (lf 954848888546885648) (lf 7231970447087142141994) (lf 1376388)) (node (lf 12101532530700077023240) (lf 8855220876281263800364) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7852597349) (lf 8265123242996786741326) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520453) (lf 3391835) (lf 6936642379230459625480) (lf 11342520453)) (node (lf 11611234445) (lf 5100863504) (lf 7748515319844572790844) (lf 11611234445)) (node (lf 62127843434513) (lf 963865983540854830) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 1004413776705437704) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 117660831105040) (lf 9003001974662858768392) (lf 12013707411)) (node (lf 1499191) (lf 774704906136551452) (lf 9003002015344788996178) (lf 1499191)) (node (lf 16443482325) (lf 1116994970222854202) (lf 16443482325) (lf 16443482325)) (node (lf 66528440393833) (lf 936830092729516052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280084) (lf 1080971125435793466) (lf 6936741465019331723284) (lf 85837127663781805736280084)) (node (lf 12685099180) (lf 783718699239850024) (lf 12685099180) (lf 12685099180)) (node (lf 51133398294557) (lf 117653516157000) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 909824987639660594) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597579) (lf 3522881) (lf 1044957722384859206) (lf 1597579)) (node (lf 1035927981531660455) (lf 783720896249823248) (lf 7674692309255023198258) (lf 1035927981531660455)) (node (lf 8634058124478159274122) (lf 954857684640268332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 9150593984532266614870) (lf 16577781959) (lf 16577781959))) (node (node (lf 42332338626571) (lf 3309923) (lf 9002758780282980319240) (lf 42332338626571)) (node (lf 8781505959233624260750) (lf 8322121744) (lf 8560280145480326545468) (lf 8781505959233624260750)) (node (lf 131956429430990) (lf 7896161322331974303790) (lf 131956429430990) (lf 131956429430990)) (node (lf 141303419314385) (lf 860280996711710732) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408773) (lf 1008913529384468508) (lf 8560054939110678544396) (lf 14295408773)) (node (lf 4362543159) (lf 837755300919853084) (lf 4362543159) (lf 4362543159)) (node (lf 14430134471) (lf 954865383906115642) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 1004403883113906214) (lf 17249018101) (lf 17249018101))) (node (node (lf 121508719730829) (lf 117660831105096) (lf 9002839851673342902292) (lf 121508719730829)) (node (lf 565315) (lf 9150422822457658785832) (lf 565315) (lf 565315)) (node (lf 123709890978005) (lf 981902372551442504) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657969217) (lf 1004411580903374904) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 990906273606893648) (lf 13221601413)) (node (lf 11342766217) (lf 95662612267024) (lf 7231970454783723536440) (lf 11342766217)) (node (lf 44535523139655) (lf 927836089560449068) (lf 44535523139655) (lf 44535523139655)) (node (lf 136355549880550) (lf 105015709261880) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 94567463469188) (lf 3408249) (lf 7748461248061741924360) (lf 94567463469188)) (node (lf 7583670289) (lf 1117010363385823248) (lf 8560226106682844512324) (lf 7583670289)) (node (lf 120410953392339) (lf 837769590544482358) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 909804096918732812) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237141) (lf 107213926957100) (lf 9002857861673805905932) (lf 1237141)) (node (lf 33539064487979) (lf 85770229055516) (lf 33539064487979) (lf 33539064487979)) (node (lf 2040033) (lf 116553870311488) (lf 2040033) (lf 2040033)) (node (lf 16846315707) (lf 1098983323579875366) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572614215221262) (lf 981897981551394894) (lf 8117459186528457113620) (lf 86441664369572614215221262)) (node (lf 14228693186) (lf 981877083783888936) (lf 14228693186) (lf 14228693186)) (node (lf 1827035) (lf 1008919572671742028) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 882808887433527356) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 1098999268176199772) (lf 13355835527)) (node (lf 129205167038635) (lf 102259413696528) (lf 8560181064089500958776) (lf 129205167038635)) (node (lf 131405532684431) (lf 837765192497971246) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 1004393985495842824) (lf 16846250155) (lf 16846250155))) (node (node (lf 18143082815497) (lf 3408255) (lf 8560172030501967134728) (lf 18143082815497)) (node (lf 133053390700723) (lf 7822176177757792567324) (lf 9003056051943247773766) (lf 133053390700723)) (node (lf 46734814781461) (lf 1116992771199696950) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 1004393986301149204) (lf 8121147507) (lf 8121147507))) (node (node (lf 6107389979) (lf 107214598144054) (lf 9002920912068589207564) (lf 6107389979)) (node (lf 4362575931) (lf 981870488995971100) (lf 4362575931) (lf 4362575931)) (node (lf 138003542139035) (lf 981902372551442496) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056879) (lf 945849386612178986) (lf 1056879) (lf 1056879))) (node (node (lf 2214830097) (lf 1080983770423492698) (lf 9002812839971183280166) (lf 2214830097)) (node (lf 127007486173319) (lf 9150539916047970631720) (lf 127007486173319) (lf 127007486173319)) (node (lf 15101206689) (lf 119855089664076) (lf 15101206689) (lf 15101206689)) (node (lf 3522845) (lf 1044957721713770556) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 1098986069003329604) (lf 155655)) (node (lf 56628540203047) (lf 774711497837576208) (lf 9002857878166480322602) (lf 56628540203047)) (node (lf 58829979639883) (lf 819749695282135084) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449944167) (lf 1008919574550937678) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033271307) (lf 3244381) (lf 7748299118475156291592) (lf 5033271307)) (node (lf 12684992653) (lf 119852807815184) (lf 7674737350748855124028) (lf 12684992653)) (node (lf 62128917192781) (lf 95665833705518) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 1004418174752014344) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 136352529055760) (lf 6936642381429482881036) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 8264925057125391384604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416725) (lf 1008908577555415098) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515496) (lf 990873288258060308) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86322065875085) (lf 13086818368) (lf 6936777493816350752788) (lf 86322065875085)) (node (lf 532543) (lf 9150368779262130241576) (lf 532543) (lf 532543)) (node (lf 53332555767885) (lf 136347495530568) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023615) (lf 1044940128856637490) (lf 2023615) (lf 2023615)))) (node (node (node (lf 872488965) (lf 3227973) (lf 936859779543466058) (lf 872488965)) (node (lf 1384489) (lf 94563100622864) (lf 7674728338052042227762) (lf 1384489)) (node (lf 51132458688581) (lf 1116987273641525292) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908841) (lf 8855446081551400173658) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3309929) (lf 7674611221371986198536) (lf 42333143965709)) (node (lf 7583686701) (lf 1080977167783411728) (lf 7674737355146901635140) (lf 7583686701)) (node (lf 131956429430990) (lf 954858786836348974) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679251) (lf 1004400582834143244) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838659603) (lf 878304193193394216) (lf 7305739392490930634764) (lf 5838659603)) (node (lf 66524816023607) (lf 963856087936139292) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430036119) (lf 981886981670387770) (lf 14430036119) (lf 14430036119)) (node (lf 17249018089) (lf 882796792805621798) (lf 17249018089) (lf 17249018089))) (node (node (lf 8117414157133615939724) (lf 136352529055816) (lf 7674692292762348781588) (lf 8117414157133615939724)) (node (lf 1614019) (lf 927833887450071080) (lf 1614019) (lf 1614019)) (node (lf 123160135155924) (lf 117656066375752) (lf 123160135155924) (lf 123160135155924)) (node (lf 17248952545) (lf 936853738202202168) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3293515) (lf 1098992666072973375) (lf 1105927)) (node (lf 12416524425) (lf 1080959575597105168) (lf 8560136028093227171896) (lf 12416524425)) (node (lf 100949364644900102929465358) (lf 8265123224305089069100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 122608834625599) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3506553) (lf 7231970428395444469768) (lf 1171471)) (node (lf 7583834129) (lf 1080987063388209168) (lf 8560280149878373056580) (lf 7583834129)) (node (lf 120410953375891) (lf 954863182198341686) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329415253) (lf 945860934504169484) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1319061) (lf 107214061174830) (lf 7748515293456293724172) (lf 1319061)) (node (lf 103916399648939) (lf 1008892084881031196) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626206978131) (lf 131948912148544) (lf 67626206978131) (lf 67626206978131)) (node (lf 1130536563082215610) (lf 1004400584847409194) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1564833) (lf 113262784905294) (lf 7748542319452104507412) (lf 1564833)) (node (lf 1630279) (lf 92367298822184) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 963886874261880908) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 1004411581171810364) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3195219) (lf 1099005867393450088) (lf 7305658333200028598407)) (node (lf 1053937981860438154) (lf 1080966172666970128) (lf 7748569360841078079544) (lf 1053937981860438154)) (node (lf 8781650092566125265038) (lf 837765196524503086) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16108044460) (lf 1004400582565707784) (lf 16108044460) (lf 16108044460))) (node (node (lf 5435957257) (lf 13086752803) (lf 8117459179931387346952) (lf 5435957257)) (node (lf 4094107699) (lf 6420241642551826022428) (lf 9002947967751213940810) (lf 4094107699)) (node (lf 64327672045589) (lf 8043744286519220420662) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 860288693830090772) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 981891933365026870) (lf 9002947933666353479692) (lf 14698127515)) (node (lf 4094124061) (lf 6420241649148895789096) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 117656066375744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 1098971775352168490) (lf 1007711) (lf 1007711))) (node (node (lf 6509830161) (lf 1117015865977405536) (lf 8560118003799113007142) (lf 6509830161)) (node (lf 1035945575395639430) (lf 981877086065737768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 876647) (lf 1117024657037197388) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 891820491177246788) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 936857580520210502) (lf 1106053)) (node (lf 96218610196615) (lf 92363272028176) (lf 8560181056392919564330) (lf 96218610196615)) (node (lf 99740291233316286277107722) (lf 94562832351276) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927751) (lf 8855446078252865290324) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3375457) (lf 6789149491433807593480) (lf 11476770955)) (node (lf 7449468967) (lf 8322088976) (lf 8117477222917199183932) (lf 7449468967)) (node (lf 53331750363153) (lf 1008901980485681198) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584161873) (lf 1098953083654496264) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220629) (lf 107212853215260) (lf 8117234002149041668108) (lf 1220629)) (node (lf 101717107859607) (lf 819740898383806492) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 963872580610654266) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259417144) (lf 1044957719029415956) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506572230797) (lf 117660831105088) (lf 6936804515414115024916) (lf 121506572230797)) (node (lf 1564859) (lf 819747496258879528) (lf 1564859) (lf 1564859)) (node (lf 53332555702301) (lf 1008919572671742024) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105473) (lf 1099000916571226162) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 990902975072010314) (lf 4630618117)) (node (lf 31338833174537) (lf 1008900880973791248) (lf 7674737345251296985138) (lf 31338833174537)) (node (lf 44535388872717) (lf 1080958476085723180) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820872) (lf 122604673818632) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 7305712368694143107080) (lf 81000833945388945089052676)) (node (lf 4362461201) (lf 981901273039798288) (lf 9002902928456405270596) (lf 4362461201)) (node (lf 47834460741651) (lf 963865986091106350) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577896691) (lf 860290892316508172) (lf 16577896691) (lf 16577896691))) (node (node (lf 1499287) (lf 927848736896958504) (lf 8560117989505461846028) (lf 1499287)) (node (lf 8120639529) (lf 1116978477548437532) (lf 8120639529) (lf 8120639529)) (node (lf 16711868629) (lf 116553870278720) (lf 16711868629) (lf 16711868629)) (node (lf 9445854497302812360888) (lf 936853736994242598) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270359) (lf 116561319460940) (lf 7305793440084505690132) (lf 270359)) (node (lf 1613893) (lf 1008898681950699560) (lf 1613893) (lf 1613893)) (node (lf 121510666338460) (lf 1117015860944044104) (lf 121510666338460) (lf 121510666338460)) (node (lf 3195139) (lf 990893079467360312) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 1004423677276291154) (lf 4764803079)) (node (lf 1400875) (lf 100060390408208) (lf 7674728341350577111096) (lf 1400875)) (node (lf 131405666967755) (lf 819750793988456494) (lf 131405666967755) (lf 131405666967755)) (node (lf 13355992209000575352874) (lf 127556167467103) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5301985295) (lf 3375485) (lf 7748479262460251439112) (lf 5301985295)) (node (lf 1466419) (lf 131949717749776) (lf 9002920943954426413126) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1116992771199598646) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566549) (lf 1004423672578670604) (lf 8389566549) (lf 8389566549))) (node (node (lf 1515681) (lf 963877534318641198) (lf 7453376395475658784780) (lf 1515681)) (node (lf 138001394393259) (lf 8043708243428550230044) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961290) (lf 1117005965339246656) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020102025499227619420) (lf 1004406082405629994) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1564827) (lf 1080980471888609364) (lf 8560226080294565445652) (lf 1564827)) (node (lf 47834057990151) (lf 1080956277062467624) (lf 47834057990151) (lf 47834057990151)) (node (lf 12987084341976450695200) (lf 1117009263874179148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 936852082962071612) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 6936606350433440595976) (lf 40134926016521)) (node (lf 4094009387) (lf 113254932676624) (lf 8560235107285029503032) (lf 4094009387)) (node (lf 53331750412365) (lf 954858784151830574) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 846751503112175624) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 107214061027344) (lf 8560199052099731406856) (lf 3422724115)) (node (lf 7852236851) (lf 774704902646890524) (lf 8560280153176907939914) (lf 7852236851)) (node (lf 14295916741) (lf 102259413745722) (lf 14295916741) (lf 14295916741)) (node (lf 16712130743) (lf 1004406080929234964) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 107214598537270) (lf 9003001976861882023948) (lf 14698111115)) (node (lf 4362575901) (lf 774711499985092648) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956382669815962) (lf 1080987063388209216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 860290894866645042) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1843361) (lf 136352529088632) (lf 8117450189224807006246) (lf 1843361)) (node (lf 40136939708425) (lf 1080956277868068904) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 8043735292514105196622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 1004413780731969604) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 990900776048754758) (lf 1138823)) (node (lf 100617059360903) (lf 1008898681950502928) (lf 7231952437086679138354) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 1080958476085624876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257863) (lf 8265123247394833252438) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3490145) (lf 7674593206973476683784) (lf 11476885643)) (node (lf 855780147877691534) (lf 119852807847952) (lf 9002947960054632546364) (lf 855780147877691534)) (node (lf 101553310987325458780586000) (lf 7822347324439237607470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074449) (lf 1004384090159480844) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295408787) (lf 954870333855924252) (lf 8560036924712169029644) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 837755297698627612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 102262903504954) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 860280998456541222) (lf 16712130793) (lf 16712130793))) (node (node (lf 103914654638221) (lf 136352529055808) (lf 7674674278363839266836) (lf 103914654638221)) (node (lf 4362543137) (lf 837761893963087912) (lf 4362543137) (lf 4362543137)) (node (lf 68725718556701) (lf 1008922871206674504) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 882806688410271800) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122437) (lf 3293511) (lf 1044957722653294666) (lf 1122437)) (node (lf 7046897705) (lf 819750793317302288) (lf 8560226096787239862322) (lf 7046897705)) (node (lf 100344237589254090412032012) (lf 7896134299634698403884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803303) (lf 105013293342740) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017453136398098436) (lf 3178869) (lf 7231952413996934955016) (lf 81000834017453136398098436)) (node (lf 3020234769) (lf 116556554731536) (lf 8560199085085080240196) (lf 3020234769)) (node (lf 102157552558725185994768402) (lf 1008901982364893230) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 882782499154460684) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 981891932425502760) (lf 7453331359479384997900) (lf 12282159239)) (node (lf 16711622839) (lf 981870486714122268) (lf 16711622839) (lf 16711622839)) (node (lf 2040023) (lf 131948912115776) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 990883183862710310) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 136352529055820) (lf 8560172037099036901396) (lf 221199)) (node (lf 97926090784102505085681668) (lf 92364077596712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778331) (lf 136347764326472) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 1098983324787834936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 1099000918718709842) (lf 10134560903)) (node (lf 102816082665643) (lf 1008906378532012048) (lf 9002893914660080746552) (lf 102816082665643)) (node (lf 131405666967695) (lf 8264961095818015064110) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925291) (lf 1004379691844468744) (lf 1925291) (lf 1925291))) (node (node (lf 13892706439) (lf 3506557) (lf 7305793433487435923464) (lf 13892706439)) (node (lf 133603213631667) (lf 756690503600504860) (lf 8560235114981610897478) (lf 133603213631667)) (node (lf 51132995625029) (lf 1080963973643829302) (lf 51132995625029) (lf 51132995625029)) (node (lf 136355885498580) (lf 1098983321835044876) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1946378251) (lf 1116999921649516590) (lf 7674755338759085572108) (lf 1946378251)) (node (lf 9224227824150620029082) (lf 954848891231698972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139091) (lf 1008922871206674496) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020088513050675216444) (lf 891817740988891178) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1826967) (lf 1008923977362178134) (lf 8560280123490093989908) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 9150512894450206359592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248821469) (lf 1080981565829988428) (lf 17248821469) (lf 17248821469)) (node (lf 3375389) (lf 990895278490615868) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205152082650513412) (lf 3473751) (lf 8559919828922833928200) (lf 9740205152082650513412)) (node (lf 11611234445) (lf 123151745286160) (lf 9003056044246666379320) (lf 11611234445)) (node (lf 62127843434569) (lf 1116988373153087534) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 1004410478170505224) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570256915) (lf 13086818320) (lf 8117513223126915891208) (lf 5570256915)) (node (lf 7852204053) (lf 8043555121041219354652) (lf 8560280156475442823248) (lf 7852204053)) (node (lf 134704470319301) (lf 963872580610555962) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 891794096455729172) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 927848738104918074) (lf 7674593213570546450452) (lf 33537050976269)) (node (lf 8389107757) (lf 774711503206318120) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057755) (lf 131949717749824) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 882803389875388466) (lf 2105567) (lf 2105567))) (node (node (lf 11611218053) (lf 837755296490422288) (lf 9003056034351061729318) (lf 11611218053)) (node (lf 57729796874309) (lf 783720897994670124) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 8043744299713359953998) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 1004418178778546244) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 1044942872669577284) (lf 155653)) (node (lf 1409156) (lf 1008892084880637968) (lf 7305757423382114566186) (lf 1409156)) (node (lf 1663051) (lf 9150368781461153497132) (lf 1663051) (lf 1663051)) (node (lf 7047258181) (lf 9150566958536455831630) (lf 7047258181) (lf 7047258181))) (node (node (lf 92368171745412) (lf 3473755) (lf 7231790284410349322248) (lf 92368171745412)) (node (lf 12684992653) (lf 113254932742160) (lf 8117450201319434911804) (lf 12684992653)) (node (lf 53331750395977) (lf 1008901980485648430) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943823) (lf 936823495659749384) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 119859854393360) (lf 9003056017858387312648) (lf 14161191059)) (node (lf 31339772796967) (lf 6862972507520915324956) (lf 9003056064037875679324) (lf 31339772796967)) (node (lf 14832803989) (lf 102262903406650) (lf 14832803989) (lf 14832803989)) (node (lf 66528440295481) (lf 1004417076045676564) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127663781805736280076) (lf 1116999922454822970) (lf 7674611227969055965204) (lf 85837127663781805736280076)) (node (lf 12685099164) (lf 7822203205952626606120) (lf 12685099164) (lf 12685099164)) (node (lf 68725718605901) (lf 119852807848008) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056383) (lf 1004413779524010034) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1098987168514957382) (lf 1597587)) (node (lf 1035923583082487942) (lf 819749693805658128) (lf 8560136024794692288562) (lf 1035923583082487942)) (node (lf 44535388921925) (lf 963864884029227052) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 1008923972597448790) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 3342691) (lf 6936741458422261956616) (lf 42333143932939)) (node (lf 3154485289) (lf 954876376337989648) (lf 9003002003250161090620) (lf 3154485289)) (node (lf 15034097870) (lf 8265096203806836424750) (lf 15034097870) (lf 15034097870)) (node (lf 1153054011731804368) (lf 765688908842614796) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117108525670533) (lf 1116999920441557020) (lf 9002812825677532119052) (lf 117108525670533)) (node (lf 3825655849) (lf 85766739329052) (lf 3825655849) (lf 3825655849)) (node (lf 16577650899) (lf 8043744288718243676218) (lf 16577650899) (lf 16577650899)) (node (lf 16712114409) (lf 860290894061338662) (lf 16712114409) (lf 16712114409))) (node (node (lf 6936696433977169445004) (lf 119859854393416) (lf 7231970434992514236436) (lf 6936696433977169445004)) (node (lf 581699) (lf 837761897989619752) (lf 581699) (lf 581699)) (node (lf 123709890977949) (lf 1008923970718318664) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657838145) (lf 909832140437930040) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1220741) (lf 3195211) (lf 1004423677142073424) (lf 1220741)) (node (lf 15637749927) (lf 954858784151683088) (lf 7305757431078695960632) (lf 15637749927)) (node (lf 61028197556295) (lf 8265096202707324796972) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957033582760) (lf 105015977697340) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 94568470126730) (lf 3424633) (lf 8117396129536604045320) (lf 94568470126730)) (node (lf 4362412049) (lf 117656066375696) (lf 9002947964452679057476) (lf 4362412049)) (node (lf 133605361361107) (lf 837769591349788726) (lf 133605361361107) (lf 133605361361107)) (node (lf 9224480056519836713138) (lf 1004413776973873164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237129) (lf 1116999921515298860) (lf 7305793435686459179020) (lf 1237129)) (node (lf 94905178124558541550665770) (lf 954848888547278876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136354475983060) (lf 117653516156992) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846250203) (lf 1098969576328912934) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 8560181044298291658772) (lf 1319067)) (node (lf 13222035588) (lf 1008898681950765096) (lf 13222035588) (lf 13222035588)) (node (lf 1827031) (lf 1080977167783411788) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 1004410481660166204) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 1098999263142862940) (lf 11208417415)) (node (lf 102816082649227) (lf 102259682131984) (lf 9002902921859335503928) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 7822257252446690033710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 860280996443275272) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957193) (lf 3441023) (lf 9002893888271801679880) (lf 1140957193)) (node (lf 133053122240658) (lf 8264898035527627112476) (lf 7748569370736682729546) (lf 133053122240658)) (node (lf 64327135158293) (lf 100063880249398) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 1004396185324437524) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361555) (lf 927848737836482614) (lf 7748569336651822268428) (lf 10537361555)) (node (lf 35738222026781) (lf 1008892086760243228) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855819) (lf 1008923970718318656) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 1004423674591936554) (lf 1056863) (lf 1056863))) (node (node (lf 4362346525) (lf 1117012567442522202) (lf 6936804525309719674918) (lf 4362346525)) (node (lf 1035945575865442498) (lf 954855488301465640) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9445746397716005126304) (lf 1080987063388209228) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359007) (lf 1098983325056270396) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 1099000917779185732) (lf 155659)) (node (lf 88859811084653856798556166) (lf 783718697226534928) (lf 7305793452179133595690) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918146) (lf 9150404810258172526636) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986815079) (lf 8265105231896812109908) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033517067) (lf 3277149) (lf 8559955857719852957704) (lf 5033517067)) (node (lf 1433647) (lf 123151745351696) (lf 8117459208518689669180) (lf 1433647)) (node (lf 53331750395921) (lf 927837185985052718) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040714415) (lf 990866691188293640) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 13087244304) (lf 7231790286609372577804) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 8855220867485170778140) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 1080966172667084858) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943288) (lf 1004423673115541524) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186389) (lf 13086851136) (lf 7231925398996240449556) (lf 103914386186389)) (node (lf 516155) (lf 783718702461075496) (lf 516155) (lf 516155)) (node (lf 68725987057749) (lf 8322121800) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958111) (lf 1044932977064927282) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1004417079669555274) (lf 1409359877)) (node (lf 3825541159) (lf 927836086473162768) (lf 8560172053591711318066) (lf 3825541159)) (node (lf 42336231399437) (lf 94566322077740) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500754985) (lf 9150593986731289870426) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42334217707533) (lf 3342697) (lf 8560054936911655288840) (lf 42334217707533)) (node (lf 4362461225) (lf 1117005965339246608) (lf 7748524331441874059332) (lf 4362461225)) (node (lf 16107962577) (lf 8265105211006091182126) (lf 16107962577) (lf 16107962577)) (node (lf 7852679219) (lf 860288693293219852) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 92363272028195) (lf 7453313345080875483148) (lf 5838921751)) (node (lf 66524279136297) (lf 981870486714056732) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164807) (lf 1008908579434659898) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 1004410480183771174) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117414155484147122316) (lf 13087244360) (lf 8117414150532183326740) (lf 8117414155484147122316)) (node (lf 1630403) (lf 954855485616947240) (lf 1630403) (lf 1630403)) (node (lf 1008927827197329564) (lf 1008926169741606984) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141303889133792) (lf 936849883938816056) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 1098992671106433104) (lf 1006706695)) (node (lf 15637881001) (lf 1116988373152940048) (lf 9002857885863061717048) (lf 15637881001)) (node (lf 100949364644900102929432590) (lf 981879285088993324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960523) (lf 122609103093823) (lf 7449960523) (lf 7449960523))) (node (node (lf 3154255887) (lf 3539321) (lf 7305757404690416893960) (lf 3154255887)) (node (lf 11215908652483279650832) (lf 1117015860944044048) (lf 9003002007648207601732) (lf 11215908652483279650832)) (node (lf 133605361344659) (lf 963870381587300406) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867093) (lf 945832893937762316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220745) (lf 107214061240366) (lf 8117450174931155845132) (lf 1220745)) (node (lf 103916399648923) (lf 1116978477548535836) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278171) (lf 136347495530560) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084829) (lf 860288695306485802) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1826977) (lf 963886881576763476) (lf 9002920916466635718676) (lf 1826977)) (node (lf 47834058006599) (lf 954855485617045544) (lf 47834058006599) (lf 47834058006599)) (node (lf 70925010313249) (lf 981901273039798348) (lf 70925010313249) (lf 70925010313249)) (node (lf 3244301) (lf 909830485197799484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3227987) (lf 6124949611188743929864) (lf 1122313)) (node (lf 1053944578930204810) (lf 102262903357456) (lf 8117504242315940200504) (lf 1053944578930204810)) (node (lf 8781650092016033906830) (lf 95662343979054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16108044460) (lf 860288693024784392) (lf 16108044460) (lf 16108044460))) (node (node (lf 82209907356971112272592904) (lf 117660831105059) (lf 8560181037701221892104) (lf 82209907356971112272592904)) (node (lf 3825623061) (lf 6715389547731715719196) (lf 8117513259410799607882) (lf 3825623061)) (node (lf 64327135043605) (lf 8265105215404137693238) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 1004403881905946644) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 8117513225325939146764) (lf 12550627475)) (node (lf 8389107771) (lf 6715389554328785485864) (lf 8389107771) (lf 8389107771)) (node (lf 8191345281055680184474) (lf 1008926169741606976) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 1099000916034355242) (lf 974959) (lf 974959))) (node (node (lf 6510092321) (lf 123158389555296) (lf 8560136018197622521894) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 9150593959243499175976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 942183) (lf 131949717749836) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 891820484734795844) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1004417079401119814) (lf 1138821)) (node (lf 127005338443943) (lf 92363808899088) (lf 8560226092389193351210) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 94563100786732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 6912794663) (lf 1008922873085821012) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3408225) (lf 6936723444023752441864) (lf 13624254603)) (node (lf 96218744414351) (lf 113254932774928) (lf 9002920938456868274236) (lf 96218744414351)) (node (lf 62127843385361) (lf 1080959575597350958) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577380161132323209296) (lf 1099000913752653832) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5704491029) (lf 107212853280796) (lf 9002677717688710758412) (lf 5704491029)) (node (lf 135801968418983) (lf 819740899189112860) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 981886979388571706) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710125199416) (lf 1098983322371915796) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121508719730843) (lf 119859854393408) (lf 7231952420594004721684) (lf 121508719730843)) (node (lf 1564855) (lf 7822239234749645635624) (lf 1564855) (lf 1564855)) (node (lf 68725987057693) (lf 1080977167783411784) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 860290895269298232) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 1004423676739420234) (lf 4630683653)) (node (lf 57728185999399) (lf 1080958476085461008) (lf 8560181060790966075442) (lf 57728185999399)) (node (lf 51132727140365) (lf 1116987273641558060) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205487820840) (lf 105012488036360) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 8560090965708674318344) (lf 81000834017446539126980612)) (node (lf 7583834159) (lf 1008922871206674448) (lf 7674755369545411149892) (lf 7583834159)) (node (lf 63228026216531) (lf 8265123225404600696878) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 846753702135431180) (lf 16846332147) (lf 16846332147))) (node (node (lf 1761431) (lf 954855485616750627) (lf 9002839847275296391180) (lf 1761431)) (node (lf 66524816023593) (lf 85770228989980) (lf 66524816023593) (lf 66524816023593)) (node (lf 1761493) (lf 117653516124224) (lf 1761493) (lf 1761493)) (node (lf 2056315) (lf 1004417077253636134) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 117660831105100) (lf 7674728321559367811092) (lf 270351)) (node (lf 46734412161093) (lf 1080956277062369320) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160135106716) (lf 123153624596552) (lf 123160135106716) (lf 123160135106716)) (node (lf 3219847) (lf 1004423675531460664) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 1044950569250971730) (lf 4764917767)) (node (lf 90067113590792198824411146) (lf 100060658843664) (lf 7748515317645549535288) (lf 90067113590792198824411146)) (node (lf 114912858300559) (lf 819750794793762862) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958123) (lf 134153237332063) (lf 1958123) (lf 1958123))) (node (node (lf 11745222795) (lf 3391869) (lf 8117414143935113560072) (lf 11745222795)) (node (lf 3959873587) (lf 136347764326416) (lf 8560226107782356140102) (lf 3959873587)) (node (lf 8929206032956583854226) (lf 100063880151094) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389332) (lf 1044940126306500620) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1515657) (lf 981891932828155950) (lf 8117459182130410602508) (lf 1515657)) (node (lf 138001260109995) (lf 8043735265026314502172) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 113258019799104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619388) (lf 882810541734133802) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1826971) (lf 1117009268907638868) (lf 9002947938064399990804) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 1116985074618302504) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106390194929471084095471648) (lf 116556554731596) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 945859282216828988) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740061023700435124228) (lf 3359063) (lf 7231754255613330292744) (lf 9740061023700435124228)) (node (lf 3020251149) (lf 116553870213136) (lf 9002956965054864048184) (lf 3020251149)) (node (lf 62127843434573) (lf 963865983540789294) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 1004406080123928584) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 107214597963792) (lf 8117504215927661133832) (lf 5570207763)) (node (lf 7852154901) (lf 774704902915325980) (lf 9003002010946742485066) (lf 7852154901)) (node (lf 16443416787) (lf 102259682181178) (lf 16443416787) (lf 16443416787)) (node (lf 16577880279) (lf 882810540257738772) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 107214866481210) (lf 9003056020057410568204) (lf 14698373275)) (node (lf 8389140541) (lf 7822194198753371848744) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 1117015860944044096) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 846774592856358962) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 756690501989793808) (lf 8560172046994641551398) (lf 319523)) (node (lf 57729796874311) (lf 1116985074887098408) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 8265096221399022469198) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 936856481008582724) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1004423676470984774) (lf 1204359)) (node (lf 127005875364007) (lf 1080956277062172688) (lf 7674674294856513683506) (lf 127005875364007)) (node (lf 981897982089117834) (lf 1116987273641459756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257831) (lf 9150566962934502342742) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624369291) (lf 3514795) (lf 7748380183268449107976) (lf 13624369291)) (node (lf 1071961176664260774) (lf 123151745384464) (lf 8117513251714218213436) (lf 1071961176664260774)) (node (lf 101553901350691461298487312) (lf 8265069182209072152622) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17248952553) (lf 860278797688422412) (lf 17248952553) (lf 17248952553))) (node (node (lf 117108525670547) (lf 963877533110681628) (lf 6789167508031340363788) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 8043618171436002656284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672326) (lf 7896134307331279798330) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775456441) (lf 860285396503117862) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719763613) (lf 13087244352) (lf 7748461254658811691028) (lf 121508719763613)) (node (lf 8657575993) (lf 837761894499958824) (lf 8657575993) (lf 8657575993)) (node (lf 68725718491165) (lf 1080980466318344264) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034785) (lf 1004410481391730744) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 1098989367538212938) (lf 13221568645)) (node (lf 7046766601) (lf 837765192095219728) (lf 9002947954557074407474) (lf 7046766601)) (node (lf 12249052440094493458444) (lf 8043708252224643252268) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789404841) (lf 122606687084582) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95118293049483) (lf 3277173) (lf 7305739390291907379208) (lf 95118293049483)) (node (lf 7583670313) (lf 981902372551442448) (lf 9002920942854914785348) (lf 7583670313)) (node (lf 102158438002440724053245970) (lf 9150666020136072118318) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 1004410478438940684) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 1008913530189774888) (lf 7674692288364302270476) (lf 14429642887)) (node (lf 16711622825) (lf 1008892084880998428) (lf 16711622825) (lf 16711622825)) (node (lf 16711950549) (lf 136347495497792) (lf 16711950549) (lf 16711950549)) (node (lf 8255266907) (lf 1004423674323501094) (lf 8255266907) (lf 8255266907))) (node (node (lf 778267) (lf 13087244364) (lf 9002893894868871446548) (lf 778267)) (node (lf 97926681079912863791333380) (lf 927833887450136616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778327) (lf 954876376337989708) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 1098979471933562936) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 1044956066809110620) (lf 11208302727)) (node (lf 96218878664843) (lf 1080963973643681808) (lf 7674737348549831868472) (lf 96218878664843)) (node (lf 131405532717255) (lf 8855256906177794457646) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 666607518017028104) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 3539325) (lf 7674728314962298044424) (lf 13892968591)) (node (lf 133602945163411) (lf 756690504137375772) (lf 9002956972751445442630) (lf 133602945163411)) (node (lf 64327672045651) (lf 1116992771199664182) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443654356) (lf 1098955282677751820) (lf 16443654356) (lf 16443654356))) (node (node (lf 3959660571) (lf 107214061666350) (lf 7748542315054057996300) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 8043744272225569259548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439131) (lf 1080980466318344256) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025498824769596) (lf 909820589593149482) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1564815) (lf 1080981571400237142) (lf 9003001981259928535060) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 7896161319033439420456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101304993) (lf 1117010363385823308) (lf 15101304993) (lf 15101304993)) (node (lf 3391773) (lf 1004423675799896124) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205152083120300038) (lf 3490135) (lf 6124985639985762959368) (lf 9740205152083120300038)) (node (lf 1417387) (lf 131948912050192) (lf 7305793462074738245692) (lf 1417387)) (node (lf 44535523123217) (lf 95665833639982) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194347) (lf 891817738707189768) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 13086851088) (lf 8560235080896750436360) (lf 5570453523)) (node (lf 7852236821) (lf 8264916049926136627228) (lf 9003002014245277368400) (lf 7852236821)) (node (lf 117112149942421) (lf 981886979388473402) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 1004411578487455764) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 954870335869190202) (lf 8560036929110215540756) (lf 51129237020685)) (node (lf 8389107741) (lf 6715398561528040243240) (lf 8389107741) (lf 8389107741)) (node (lf 53332555816989) (lf 136347764326464) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 1004410480989077554) (lf 2105535) (lf 2105535))) (node (node (lf 11544100996) (lf 85766202163216) (lf 9002812842170206535722) (lf 11544100996)) (node (lf 44535120437257) (lf 783720898263105580) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 8265105228598277226574) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 990899676335603775) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 1044957722250641476) (lf 548869)) (node (lf 1368103) (lf 1080949679992307728) (lf 7674692304856976687146) (lf 1368103)) (node (lf 50033081294923) (lf 819749694476828716) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852564549) (lf 981897976786665550) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3490139) (lf 7305577260705321746440) (lf 1138699)) (node (lf 1548461) (lf 116553870278672) (lf 8560172059089269456956) (lf 1548461)) (node (lf 62127843418185) (lf 1080959575597318190) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943791) (lf 1004417075240370184) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 123158389325840) (lf 6272559594774731063308) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 783712101364776988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416773) (lf 102259682246714) (lf 16443416773) (lf 16443416773)) (node (lf 70926621122665) (lf 945837291984273428) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663780156267462668) (lf 107214866972730) (lf 9002776801278559600660) (lf 85837127663780156267462668)) (node (lf 103916332482716) (lf 8264925063722461151272) (lf 103916332482716) (lf 103916332482716)) (node (lf 51133398229021) (lf 123151745384520) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 936846585403932722) (lf 2023663) (lf 2023663)))) (node (node (node (lf 873778601320824964) (lf 3178821) (lf 1099000917913403462) (lf 873778601320824964)) (node (lf 1035927981128999046) (lf 94562295316496) (lf 9002857882564526833714) (lf 1035927981128999046)) (node (lf 51132727140427) (lf 1008900880974020652) (lf 51132727140427) (lf 51132727140427)) (node (lf 15503777959) (lf 9150666042126304673878) (lf 15503777959) (lf 15503777959))) (node (node (lf 42332338626565) (lf 3178857) (lf 7231889363602151653384) (lf 42332338626565)) (node (lf 4362461229) (lf 963883575726948368) (lf 9003056046445689634876) (lf 4362461229)) (node (lf 16107839694) (lf 8855392014166615818286) (lf 16107839694) (lf 16107839694)) (node (lf 1990771) (lf 860285394758287372) (lf 1990771) (lf 1990771))) (node (node (lf 954848892909928580) (lf 107212853706780) (lf 6936804511016068513804) (lf 954848892909928580)) (node (lf 8120639543) (lf 85767007764508) (lf 8120639543) (lf 8120639543)) (node (lf 14430134423) (lf 8265105217603160948794) (lf 14430134423) (lf 14430134423)) (node (lf 136905641238713) (lf 1004406082137194534) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117288054694580748428) (lf 123158389325896) (lf 7305757411287486660628) (lf 8117288054694580748428)) (node (lf 614467) (lf 92363809095720) (lf 614467) (lf 614467)) (node (lf 121510733455517) (lf 1080981565829988424) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018097) (lf 909828286174543928) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 1044949469739343952) (lf 13221666949)) (node (lf 128105521160359) (lf 963865983540641808) (lf 7674692312553558081592) (lf 128105521160359)) (node (lf 43435743043599) (lf 9150539918246993887276) (lf 43435743043599) (lf 43435743043599)) (node (lf 136355080093864) (lf 122608700391487) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 774704907278172292) (lf 3449251) (lf 8560117987306438590472) (lf 774704907278172292)) (node (lf 7583834153) (lf 1008926169741606928) (lf 8117513256112264724548) (lf 7583834153)) (node (lf 120410819158163) (lf 100060390490166) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 936825694683004940) (lf 2007157) (lf 2007157))) (node (node (lf 1515671) (lf 878301994572759086) (lf 7453367388276404027404) (lf 1515671)) (node (lf 94905178124558541550665754) (lf 963856087936237596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 119852807848000) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 1099000915765919782) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 1080977173353726030) (lf 9002902902068126203924) (lf 1319063)) (node (lf 116561454579844) (lf 1080956277062434856) (lf 116561454579844) (lf 116561454579844)) (node (lf 1827023) (lf 1117005965339246668) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 891817742196850748) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3342673) (lf 1099000919389798492) (lf 13355901063)) (node (lf 837765199746654346) (lf 954865381221548048) (lf 7674755362948341383224) (lf 837765199746654346)) (node (lf 8191291231262545068174) (lf 8264979110216524578862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175161517) (lf 1004396184519131144) (lf 16175161517) (lf 16175161517))) (node (node (lf 44531361882121) (lf 3506559) (lf 7674737322161552801800) (lf 44531361882121)) (node (lf 133053390676114) (lf 9150341751067296202780) (lf 8117504252211544850506) (lf 133053390676114)) (node (lf 64327672045637) (lf 8265096208204882935862) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 860285395295158292) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 954870335600754742) (lf 8117504218126684389388) (lf 10537361547)) (node (lf 68723839311931) (lf 1080949680798302236) (lf 68723839311931) (lf 68723839311931)) (node (lf 120410684874907) (lf 1080981565829988416) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 1044940128319766570) (lf 1007735) (lf 1007735))) (node (node (lf 6509830173) (lf 119859854671962) (lf 7231952430489609371686) (lf 6509830173)) (node (lf 963883583311200390) (lf 8265105207707556298792) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 843877) (lf 1117015860944044108) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 1098981670956818492) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 909835982755938374) (lf 286739)) (node (lf 88859811120682653817520134) (lf 819747494782369808) (lf 7674728333653995716650) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 837764092986343468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274567) (lf 8855401042256591503444) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3342685) (lf 9002677715489687502856) (lf 9597722763)) (node (lf 3154468903) (lf 131948912115728) (lf 8560181066288524214332) (lf 3154468903)) (node (lf 62127843418129) (lf 954858784151928878) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855513644349823500462) (lf 1004423672310235144) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 878297595318222876) (lf 7674512144379207122956) (lf 14161436819)) (node (lf 101717107957927) (lf 9150368772665060474908) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 1116994970222919738) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515448) (lf 1044940126843371540) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506572230805) (lf 113262784528448) (lf 8560090972305744085012) (lf 121506572230805)) (node (lf 516151) (lf 819747495453573160) (lf 516151) (lf 516151)) (node (lf 53332555767837) (lf 954876376337989704) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958079) (lf 1044957721042681906) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 945866978798223434) (lf 4630585349)) (node (lf 2751782921) (lf 954857684640038928) (lf 9002893911361545863218) (lf 2751782921)) (node (lf 51132458688525) (lf 981879282807177260) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528037642313) (lf 1008926171620704346) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217805837) (lf 3391851) (lf 6936777487219280986120) (lf 42334217805837)) (node (lf 3154452497) (lf 113258019799056) (lf 8117459212916736180292) (lf 3154452497)) (node (lf 1728595) (lf 8855401021365870575662) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 828739303625916428) (lf 8255332435) (lf 8255332435))) (node (node (lf 1237139) (lf 107213658521640) (lf 7674674273965792755724) (lf 1237139)) (node (lf 4362543145) (lf 1008892084880932892) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 5100863552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 1004411579695415334) (lf 17249018041) (lf 17249018041))) (node (node (lf 8117414157133615890572) (lf 113262784528460) (lf 8560136008302017871892) (lf 8117414157133615890572)) (node (lf 1663171) (lf 963862685005905960) (lf 1663171) (lf 1663171)) (node (lf 1008927827197329564) (lf 1080983764853276744) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162371) (lf 945860937456959544) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 1098992666073096272) (lf 1543577607)) (node (lf 15637749897) (lf 95665833492496) (lf 7305793459875714990136) (lf 15637749897)) (node (lf 100949364644899552838074382) (lf 1008900882853265452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255266891) (lf 115461539487826) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301739535) (lf 3187075) (lf 7453331357280361742344) (lf 5301739535)) (node (lf 11216124825265393434640) (lf 123153624596496) (lf 9003056050843736145988) (lf 11216124825265393434640)) (node (lf 8929206034056162730178) (lf 1008906378532094006) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389599349) (lf 1004418175020449804) (lf 8389599349) (lf 8389599349))) (node (node (lf 1515669) (lf 107214061273134) (lf 8560172032700990390284) (lf 1515669)) (node (lf 138001394393267) (lf 85770229088284) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978123) (lf 8322121792) (lf 67626206978123) (lf 67626206978123)) (node (lf 70926889558109) (lf 1004403883382341674) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269911) (lf 981901280086278228) (lf 7748569341049868779540) (lf 1269911)) (node (lf 43435608825863) (lf 981877083783921704) (lf 43435608825863) (lf 43435608825863)) (node (lf 12987084341976450695248) (lf 1008922871206674508) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3260685) (lf 1004413780195098684) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40133315338247) (lf 3277139) (lf 6272523563778688778248) (lf 40133315338247)) (node (lf 1053944579064422538) (lf 4832362512) (lf 8560226100085774745656) (lf 1053944579064422538)) (node (lf 1712209) (lf 95662612414510) (lf 1712209) (lf 1712209)) (node (lf 1917100) (lf 1004403881100640264) (lf 1917100) (lf 1917100))) (node (node (lf 1204243) (lf 107212852920336) (lf 9002902895471056437256) (lf 1204243)) (node (lf 7852204083) (lf 6862963500321660567580) (lf 8560235117180634153034) (lf 7852204083)) (node (lf 12544308438262509879364) (lf 8265123229802647207990) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130791) (lf 860290892853379092) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 1080971125167358006) (lf 9002956940865608237068) (lf 14698111123)) (node (lf 68723570860061) (lf 774711499179786280) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675162) (lf 1117012562409111616) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 860288695843356722) (lf 974943) (lf 974943))) (node (node (lf 1319069) (lf 1117024662070427760) (lf 9002857875967457067046) (lf 1319069)) (node (lf 44535120453701) (lf 1008898683830009896) (lf 44535120453701) (lf 44535120453701)) (node (lf 942187) (lf 136347764326476) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 1004411581708681284) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 945864779774967878) (lf 1204357)) (node (lf 100616656707719) (lf 92364077334544) (lf 9003001993354556440618) (lf 100616656707719)) (node (lf 129207314800843) (lf 954857684640202796) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040927463) (lf 1080980467123880020) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3440993) (lf 7231871349203642138632) (lf 11476787339)) (node (lf 131403384971431) (lf 116553870311440) (lf 8117504244514963456060) (lf 131403384971431)) (node (lf 62128917192721) (lf 1116988373153185838) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194345) (lf 860268902083624972) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981046450943836164) (lf 107212853313564) (lf 6272640659568023879692) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 9150404801462079504412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1008908577555447866) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1098959680724262932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88521223348365) (lf 123158389325888) (lf 7305739396888977145876) (lf 88521223348365)) (node (lf 1564847) (lf 8264961092519480180776) (lf 1564847) (lf 1564847)) (node (lf 68725718556749) (lf 963886874261880904) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067553) (lf 1004406083345154104) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 1044946177043005514) (lf 9463472261)) (node (lf 57727112241161) (lf 1116987273641295888) (lf 9002902918560800620594) (lf 57727112241161)) (node (lf 51132458639373) (lf 94566322110508) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807456308923179341512744) (lf 105012756471820) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017453136398098442) (lf 3482023) (lf 9002812823478508863496) (lf 81000834017453136398098442)) (node (lf 7583686673) (lf 1080980466318344208) (lf 7748542345840383574084) (lf 7583686673)) (node (lf 50033618214931) (lf 8855446057362144362542) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 1004406080392364044) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 954870334661230632) (lf 7231970430594467725324) (lf 12282159251)) (node (lf 12416639145) (lf 85767007830044) (lf 12416639145) (lf 12416639145)) (node (lf 16711950551) (lf 119852807815232) (lf 16711950551) (lf 16711950551)) (node (lf 8389615723) (lf 1004418176765280294) (lf 8389615723) (lf 8389615723))) (node (node (lf 778273) (lf 119859854393420) (lf 7748515297854340235284) (lf 778273)) (node (lf 55531042086981) (lf 1116985074618204200) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 1117024657037197384) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 1044940129259290680) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 1044957723190165586) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 954863182198259728) (lf 8117450199120411656248) (lf 90068884478223274941366282)) (node (lf 131405666967751) (lf 7822239238048180518958) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056427) (lf 860264503768612872) (lf 2056427) (lf 2056427))) (node (node (lf 13892706443) (lf 3416479) (lf 8560136001704948105224) (lf 13892706443)) (node (lf 63225878437907) (lf 6346436651858344083484) (lf 9002947965552190685254) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 100060658991158) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355885498580) (lf 1044912086343999500) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 828750302433935496) (lf 1008913530592428078) (lf 8560181039900245147660) (lf 828750302433935496)) (node (lf 7010609527555859234970) (lf 8265096193911231774748) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357895706) (lf 963886874261880896) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 882798991828877354) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 116561319788628) (lf 8117513229723985657876) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 92367298854952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12987084341976450596896) (lf 981902372551442508) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178773) (lf 1004418178241675324) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205138888510980100) (lf 3408215) (lf 7305541231908302716936) (lf 9740205138888510980100)) (node (lf 4094009357) (lf 117653516058640) (lf 8560280143281303289912) (lf 4094009357)) (node (lf 44535523155985) (lf 1008901980485582894) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 882810539452432392) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570224147) (lf 107214866432016) (lf 8560226073697495678984) (lf 5570224147)) (node (lf 4094107669) (lf 7822194192156302082076) (lf 8117513262709334491216) (lf 4094107669)) (node (lf 14295916693) (lf 927843783054721082) (lf 14295916693) (lf 14295916693)) (node (lf 16577880247) (lf 882786897200971796) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 107214866546746) (lf 6789149498030877360148) (lf 1286173)) (node (lf 68723839311901) (lf 8855211866882985787432) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555817045) (lf 123153624596544) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 1004406082942500914) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 774704900767711248) (lf 8560235097389424853030) (lf 352291)) (node (lf 44535120453641) (lf 6862972516317008347180) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 8855392031758801862734) (lf 1990887) (lf 1990887)) (node (lf 3195179) (lf 1004417079266902084) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1044943978019749958) (lf 1597575)) (node (lf 127005338427527) (lf 1116985074618007568) (lf 9002839868166017318962) (lf 127005338427527)) (node (lf 1053955576127045770) (lf 94566322012204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911047) (lf 981902374833176662) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3539297) (lf 8117315064743311228936) (lf 13624500363)) (node (lf 1071961176664260750) (lf 131948912148496) (lf 8560235109484052758588) (lf 1071961176664260750)) (node (lf 101553901350691461298454544) (lf 9150512897748741242926) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175145169) (lf 747674510333100044) (lf 16175145169) (lf 16175145169))) (node (node (lf 10537312389) (lf 981870486713819164) (lf 7231889365801174908940) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 8265096210403906191418) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130745) (lf 1004400584578973734) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506572181645) (lf 13086851144) (lf 8117396136133673811988) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 837761894768394280) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 105181121531399715726983244) (lf 1117009263874179144) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658034753) (lf 891817741928415288) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 1099000918181838922) (lf 10000375941)) (node (lf 57728185999369) (lf 95661806960656) (lf 9003001997752602951730) (lf 57728185999369)) (node (lf 12249052440094493409292) (lf 8265069181109560524844) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835915945) (lf 105014769737770) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95118293049477) (lf 3252619) (lf 7453313342881852227592) (lf 95118293049477)) (node (lf 4362444817) (lf 1008923970718318608) (lf 7748569367438147846212) (lf 4362444817)) (node (lf 102158438020455122562727954) (lf 1080959576402952238) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 891789698409218060) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 1116999921246863400) (lf 8117414146134136815628) (lf 14429905047)) (node (lf 136351858475176) (lf 1080949679992668188) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843413) (lf 8322089024) (lf 1843413) (lf 1843413)) (node (lf 8255135803) (lf 1044940128051331110) (lf 8255135803) (lf 8255135803))) (node (node (lf 778263) (lf 954876383787122766) (lf 7674737328758622568468) (lf 778263)) (node (lf 97926681115941660810297348) (lf 954855485617012776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 963883575726948428) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 1099000916973879352) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 1044957723861254236) (lf 13355786375)) (node (lf 129204361732267) (lf 1116992771199516688) (lf 7748524324844804292664) (lf 129204361732267)) (node (lf 113813078204559) (lf 9150404811357684154414) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 1004384089891045384) (lf 16040943787) (lf 16040943787))) (node (node (lf 927837190347636870) (lf 3359103) (lf 7748515291257270468616) (lf 927837190347636870)) (node (lf 133603213598867) (lf 756690504405811228) (lf 8560280150977884684358) (lf 133603213598867)) (node (lf 51132995624981) (lf 1008906378532192310) (lf 51132995624981) (lf 51132995624981)) (node (lf 16645005524) (lf 1099000914021089292) (lf 16645005524) (lf 16645005524))) (node (node (lf 6107144219) (lf 107214598045750) (lf 8117477196528920117260) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 8265105201110486532124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139083) (lf 1117009263874179136) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 1004413778987139114) (lf 1056891) (lf 1056891))) (node (node (lf 1826959) (lf 117660831416406) (lf 9003056024455457079316) (lf 1826959)) (node (lf 127008023109831) (lf 8265096200508301541416) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345474257) (lf 117656066375756) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473693) (lf 1044940129527726140) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205152083120300036) (lf 3539287) (lf 6567707497755597504520) (lf 9740205152083120300036)) (node (lf 103915460059277) (lf 136347495432208) (lf 7453367414664683094076) (lf 103915460059277)) (node (lf 62128917192783) (lf 95662612480046) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 1004411577682149384) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 113262784528400) (lf 9002956938666584981512) (lf 10134659219)) (node (lf 1387172460931514418) (lf 8855211860285916020764) (lf 9003056057440805912656) (lf 1387172460931514418)) (node (lf 134704470319253) (lf 1008908577555349562) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 909808494965243924) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569877) (lf 981891933633462330) (lf 9002758786880050085908) (lf 51131384569877)) (node (lf 103916399599773) (lf 783718698434543656) (lf 103916399599773) (lf 103916399599773)) (node (lf 51133398294605) (lf 113254932774984) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056439) (lf 891817741525762098) (lf 2056439) (lf 2056439))) (node (node (lf 1409192) (lf 85766739034128) (lf 6936804527508742930474) (lf 1409192)) (node (lf 57729259970569) (lf 7822203208151649861676) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 9150548944137946316878) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 990899676537126980) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p34932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147e2de851e8a4316f429044498b7e1122227c5bf089d11362df844c881f0e9c2074413874e104a206c3a7081912fe1d484bea82316e42e945cf8b72173a2e8c5b90ba14fc60f693f0878f0eac1e343c987560f229b4c62726d14dee0f5937aa72319449c85365875e4d929b7c6c326dd4d7e1d7935ea6930e8c9a4535b871a4d6a9b1c3af26c54d4e1d29352a68b0e5c9a24101872604020fec04503f94cce0239332853b0e5c14e42a3872e0a8a236c5c708d915ae2e1856a87870eac1e14423875e108a20ec3af0839106e1d7841a88cf171c23344658b8e1192235c5c708d50c661ca8318863b0e5418e431f872a0c7a267c3b1099d0d7e1c9835e86b30e4c1ac435787260d5a26bc3b109ad13461d884d087d70eb41f5452f8b8a14ba18bc395062d0c6e1ca831a87db0eb41f643e9875a0fa21f2c3ad07c90f9e1d683e6883f0ebc20f4421875e108226ac3b109a915ce2e185728adf170c2b7456d8b8615b22b8c5c30ae1488e1d792228bcb17042f253f9875a4fe29f9c33b27e54f0e1d893c2a6970e549a5540f80860f12a06c0470a25502e34186a4a81301841125407831a0782a02c035077d500e2fb86d890fb227443e4809918e2022a00c25b06ad4ffe0b481a4a7fb08849fdc01304051896312861d0e654fe6034862707d94fde06c80d5004d0efe1d183bea7eb17e400f8224a7e70e54379813306354fc62dc87a50ba50af615d82bd14f9134e1d884d2a7df00ec10053ed89ca4b1a9f5c79d0b7a4fa425888811106238446b889310ee174c0d9851e8fc720943f153e982c61cfc25885548baf16e42eb43c7807a0f1a9f3c5c50b8215129f2c61d0c8d4f8e33f867d0c014f861ca8133062d4f7e44b88c5918e23129eed0d720f605ec84653dba3ba4b34271930289a71b0c26953d982ce02f40d253d79e32416c271900ca7ab46c495084e32511134e08784d2a7a70ebc3328600a7a30104144820086b70e4c1ad53cf838a073c0ab47fb90321fea9e6d09520fa05ec83653cb839a076c0ab53c9a77a4f1e0f781cf03514f1602e8226a787170c2e284cea78318943108790a77f096c1ac53bd83de055a9ddc2b718f54ee61d8810509a54a76271929ca76f0ec426953b58c1e014c31c807b276722ac3e2c8910f894ec6099831ca75f0eb430d83e8a2b345648b1844322d54eb695992bd08864b129d5c61d04450d761c9835ca75305a40d553a78cca027c13653a58f2a1b3c3ab42a1872e0a829d1c6050c7109560fb808904a94e8614e868b8d161a1c30043bb87460eea12cc1f70112096259bca83166e02a4610539f87fe18141df539d886a10cc21492b8a737322469e82b315214e6607480eb20e14e5e11e822f22354e561c986b50d720d7a9c9c3930d6a1ae41ac539183ee023412c538f850a4e2a417c891105d4e360248202a717010410253898a061b7a9c3c8310fb320643ec5385809208029c1d0fb2206138487053818bea17dc3a553298c4e4ca29bfc11503054df63cc839ea6f716e43d084970ba94c3605e930d00c2009a9bcc43301ce2a729bbc3ad0b8e17141f6472d8e3a1cb43c85375811a095a9b9c25d04be10829b8c04504050ac615882c7147d4dbe08784d686130e3c184536d8f8220a29b5c02f07794da61879328a6cf009c09b82dd06354d9604a841c8fbb2254064c8d70fb90316062801501914d8e04a841ea6c3057c2ab44698b8e0374234535f812a10829aec8211137227444d535b8e7e058c1a3535987261d1c33e8790a6af170c1c987490f214d56361810f05c906be35986010dde1b6a0d6c1ad038a06ba9a9c61500ae0f6a3e0c8d10f814d46029807aa69f1ec4413534d86a207829a5c6fd027e0c6a421c843119e209a9a4c607006a13b41e053478d3a1a5c3c847218d821d2417347178e2e1c843c853458d060a829a1c80511c223029a0c643267f1c6c395879091530ebc332809f083d04063a3835881ff040407f81e083fb09040fe47ed91521fb2234c68d08d10a7e1cb829ea67b171c346846ca61b062c0cb80bd03c203fc06080270316065c986533b8b8e11a299cc7f31077224441d4833919e210a3d8c7b110654cde41988a9919e229a429c8b710a5144e1d585128feb233c3fa486f826a07823dbc7b710dd001e00380010c1e0f623dac7b5115120d63da88349097211c45f886c8ff31eec3fc47ef91a21fba289c513078d0a6e1cb829a8f771eec42553358fde23443fb53338a124cc61d583c6a65f233c3f643c587560f12996c8990fa722dc3e94139827204f40134137827604dc013532b826204bc013532980d2089a993c10305c92e66993833106460cbc5cc5327a64e334c1928bb6a64f0c9c1998b8ea64b040c991c6b905c94c860e381cf035549a69909257085a49a2990c42f086e4942911c16702d6108290ed223264248741799270a6430be4175923ca447488c92382ef25354c7e0e481d103554c762fb82db04514c663be877502d20d6a988c959133223e415b894a92b34c444ac82b312114c5e15a82cb14794c4e98b931326324c6e6c3849715054c66248847b1b854c5e98b8de5153e124c6c45317a62a36c66d8848d151d4c56242848908e22aa2989c487091611d46c95311856a0b2c479530f80c24c3603281e0a6170ad41658a4c8793010c1e45309807e049a983c1ed073d) (ReplayFast.packedGroup 6 0x54de028802f00f64db41dd54e382ea1d242b7415b8f2e538a052c0a502b60612a9ac73b068d54ce3cb857b0ba954c62bc840708e64b9aa97c7a52a5b07ac24985d686171bac096830a90272024409552b8b3a2372a94d3b50eb923761b788dcaa4f1ceca1f55258af6165457d5523827e14baa90c739287d547e373870eaa3b05940d24109821a04240f0551b898e16c25b1c5910b2615e45b155198b22164c2c58b5aaa2f545c56684731559545e24684771c1154561c9816903c1544e2d285e4aa2305a41ae550f8a7e4cc2a86c7430e8e1802a85c68d01ba11aaa69c12d29a55426408881caa0f024ca82c65b04d5540e239848d090a2a12a80c32314bd53fe35c86daa6ff057c2c1937e91231a34a0980dd05422244109821507d611b2405c12d0dd6070c40583088247036410d82a08237046c0918026841f014410754fd851650c2a7dc121035153e625394d78d1a535aa7bd413094d53d6331826ca9e70a0ca0954f18e721d62a77c7391add53b622594eb90b62262a74c37f2751539e16a935aa9bf04b4a6f54e582060b82a71d41129c34ed43ab54df8b7a0e3437582d5061220343b954dd819e033464f543f8f2e50faa6dd3f7054153661d883af0ad9535e06e82a0a9ab1ae436c54d38dd60c22a68c469274e504aa2ed45d10b1217e3f3885ea99f05bc0f054cd8eea1de42b894cb83a24ceaa64c7e30309531e3f0881491bb057439d88dd030953163f18756a987097414f54c1871a203c3de834702520b4c18d54bf83a215c2a5dc211053a0a6c3c394baa97b084415094bb83ae0c72a5cc25b28270374a0954b7816a52d63e88830a9671ed441454b18d060a0c14f54af83e251baa56c74704c60d72a42c3932909016e01c805b004d52ae9da9410a95305ac2d281aaa94f00ec10254a590f2225aa51c1ef035552864418894a93f06143f08820a93b07bc0d2549b8f02511aa4cd45110ea224c2eb5497826a14baa38c15d28e152560b28167004d51c61b79470a927220c42b54918e760d9c3ac548f848a4dc2a46c6f50f21522e09081a4a913101ca43c67b089552163a1835b29071af43c85481808a0812a3fd22308d951f63a3835ca77f078ca3b836f277d51ee44985d0a8f301140ab54778b2a1e5c2ea547584b61dd43bc835d03a2511aa39c78106b951c639d8348a8df1eac2f2546d8cb609a2a35c3b5256951a60f687a50bad21be2e2886ea8cf22f440e484190822262a32c24902ad518e08f8119004d5186108831d03ae4d12a2fc8a328bb21e4290468785360a84343826ca8b7075c0ab54598e7e101c2ab4137826e0c72a2bc0d3089951560f985e4a8a71d242b95451879a513e375812d0a414efe39d85950f2e4efaa26c1330635512e01f80c0a8931d0c0b682df06bd511e12d829ea88b05d42b848dd8eb21f8e3f188dca887058c39f8348a8831e5c2c8943fa77e17529d8d3b1103950f630e8224a87705ac2b8543989ca4afaa1bc62707d550d639c8556a867206446d543183de04840d3542f82ea1d242b8542d8692094c14f542b9042226c2eb5429a6ba1752a13c095018d50960c287dd0ba9508e33a83cd089950863d78826a83f00ec101541d8e761d62a0dc3cd0805506602d8084a82f057c39c84b10aa95056341829ea8271a3414f54018f6e20b29f5c7390aa94fa645e88aea77f1d649dac8bd11294ec645e8758a743005c9db539f905e1fa29bec7fb0fd54dd6450889280b7016402d81e0a6e71ee43f4536b8d0211aa443c739110d4d9e341829ca6c3205c44f530d821e1b0c17353078026007409348e9917a1d72473c03f261923961ca936691c71b9c9f548e1872a4ec246fc3972741235e1fc93b48ba71e742e948d58726500215ec2b9057923462dd93e8919f00bc9cf48c7872e4efa158c2c9056122fe1c5937c916f0e8c9b5489d8ca24dd2448c3af26e5221e2dd936084af07dc12b4415874e10522eac5b90ba90f561d283d487b70e941ed430b871e0c2a107c1f5041d08360fa820c88230e9c208430d871e0c32183c38f060d0d161c68344904b0e2c983439f87160e7a1dec3a307790ee61d183b887830e8c1e044bd875212f21ebc3a507ad0f661d283d887bb0e941ee44b9875212e2260c3a9098112ee1d484ba8aaf16ec2ab444b8b7e112a2a9c5bb0aa51f9e41287e6904720944114817904a205a406c8251019070e44e81c28fc322743f0485d913a217240cc89d110d1f5644e87d4802320640084801903220023e8c8190fa11f1e40c87c68f7322443dc48b5916e22d242dc8b710b5210645b884090e7231c4394803918e200a43cc8c710f1194e46b8652917b235c46a488391ae220a428c8d710a1204646b88109143238445047bd91c21ef2440c8e1110121d6470887490ab238442a480f91c2203a402c8e1100922c645888bc911b22c4446488b917e222a432c8bf10c9211e45f88468fff22fc3ff47cd917e1f32431c8d110c517ce46785f28f5f233c3d74869919e21a23b9c8e90ee522be4718772914b239c3b948a391ca1dca450c8df0ee5194e45786528be722842f947eb914a17ca3f4c8a30be5070e3f481c28fcf1fac0e147e58fce070a3dec7e5038500463de80108f731ee400847b38f6600423d7c7af0021143e023850f26610d1e1c6834686930e341a445558b76155228ec5bd0a39)) (q (ReplayFast.packedGroup 6 0x3a8e2a484be9d3b1144aa14e97845a413272bcf331db656bc1d190631d3a021cada8f1b1d963a8c2708e971d5a554c115824b049a395c76a8051119e18441478827265e083274bc2fb1d2d3b6e78d8edaaa9f006c0614f3387260e54799539180a201d2831c393072a5392826c28f07320b3280fc017004203027f5c393072e196cac54fc78a92104a7ddc079276618da7d7c2a9057e31e27d2c60f0c6d096635b93b6810f09641ca8397010e09149d54f9f8e4a190a7bfd35126da0efa73ec19f018139a601783bf26da01e23e2c5d90d3e12b227fc69f1cc1088634f8642810f540c12c956d072a0e5caa795b1203e088413887c52b7208ac1208f991cda3e7cac783a31cfa183c0298f6f03f23f1c3d883db0a2e021c32585f50bf617cc11486ad0d6200747dd8faf05af13d49db4087aada3e7c73680530f620f6c28b81f91f3200bc1d18395072e3dfc7dd82d7010e006c3d7822901fa17dc7d784ff01e63baa16bcf9f0f620f6422087f503f20e4c1cb826f1cd2107c7a685f31f4a02349c882d70f5d3dfeab68f9f1cda014c3d883db03f23e6401783a30d5a3dfc77585f31cd2145c0fc8e6d2ada3e7c0298f99005e0e8c1ca8397010e006c01082290bee1ebc07e8faf09ee4eda7e3c02f0f7e0a24ad94f7f8d5a07e41d180f309da0efc41387b10be61ebc0438e6987260e5c1378f9f1e9a0f643288441083e3e9241dc83b0fd11f161ca83970f8a4ff246bc23f005e560a3e2d54f0442563c3e28e69050e0bac73847c58442563cab687c51efe0a1c1758fc68f8b1f14ad8954f203e08ac1108289005e55b473e9063077e3fac46b904ca0c700bcac348d789b2564401788d6a09b3b6c38488d69fd7014c307802f2ada39f47f593a30c6e1c04384869100f61efc3e387b110620f641df83bd0882136423a84370dbe4134ad490629fd700bcac088aa8f8b088480f954f2ada3fac73b805307f208fcadc958d2b1e22ac7bc87c52b763ae4015959aab770a141758fc0ab730e541cb93fcab1b55b47f5954f1cee0fe430782411f3208acad886390e125632ad9cf9f1d5a014cacd4e7d87e20ffc73e5479a8f2081280fd01f0443553c110556f8bea19ba110c221048208140ec81cb28f108861ca83970442004c100501fab62400cada8f6703ee55b480f954f1d220fcc029802f074609c414382891fbe3b5404480e52ade01e43df87c30f8e1ebc3e6883101de02c41df817702f613647878045024d55be76a954f1d2203947ef83930396074c11582392ade3edc7c5957906863c3c0d2817b13f556c6ad995b0ab6f3d9cadac27d0a2556ce1ca839704824ff2ad8d5b107263edcac78f8b05d63ce47ef55b1872a0e5c302860327fa56361208f992b620814ac6804505da3bd2ad8c2871f820bacac6554f8486553aad7cf1b1d7156b640487e496d72dac1598b6eab5717d433455a98bb212a2ad3c6d72b4b17ec33455a385960adc63955a18d2218daacfc32919d1567632c9362ab37039403c55998cd2565e2fd86d8ab2b03943d787c90161564e35b84ff820a13fc9db55918e021b7aab7c393072a0e5c1108223003a55baac7c393072a0e5c17182e10bee0074114558d87260e548048f331ef1562e049826eab13022405a558180a65602ac3c0532b055616332809f04dd560e41887c700f556063e2807aaaff004c1e2557d8ca21042abdc2cb056e31baabcc24126e155de64782b31a8555d65388a43056a2a7aab9c5f5083d55c62a48b48aadf17dc174550380920f126c9d503262a364c23b8a8caadb0e541cb95558c4e01a4114546d803603027a1c60f07a93ca62918f2580be0faa790c08d0ca2104a78ec50126613b8628683c29d3b0e4c1ca810f0d860ba2730c6590cd1144e1c9839728d909661c983952aaa096478d8e9d005600cc0188e611e523b8412594e51e423c7417785131e85096612c8f24aacf07640e581569e4b0e4c7928f39850e0e0a792cee11e4a0e4c1ca82fd05e23d0c78e8f338d720b8a78dc28927150966022820504b23d0c1ca839329ca3c7414382f31e4918d604480b884b30964022820504e20e541c994e51e3a555413e828705123c6c7928e9d011218d4ab3940d1e723ca428884331e663cfc0bb80b101ca398412582eb1e413cfe2ec85b48c6b011410282891d3a09f478d808904b209c405a80e5029a398212cc045040a09c41ca839329ca3c743e487cb0fea1ed4ab58f2504fa0a2478d8e9d068609642f485eb0c9618d41c98d1b06ea33d231ac045040a0a2474e95550456559c79c85110dbe19a438086910c8218d479f556b808a55a61438204aacf10dca068f28aacb13641e155638d6e1b6aab0c6b70db9557e1fc860f00a60f6aaaec3f10c1e4e8aaadc523277155660908384aaaf141c1e345138072144a01ec03d07895556aa98f1d2aaa3d0c17a82ef1dc2053c7905555aaa63c741ca93711dc20bb47908729067d554e1c9839505c2554600b8202aa9f0e541cb805d044155361ba88beaa970e3439d88a0aa930db41ba8cf2aa8f0d9c09686eb05aa0c8c18488bf100a206aa41c6c12905551619886cf24e1550e2ec84a4a987009c9fb94c2aa8302ac0f18184aa7f0a7c150825f042a1802a9ec6e70e1554ee32d8668a90f034ca43553983d6033ca7685d690f7033c43d887510b6224c22687632a59) (q (ReplayFast.packedGroup 6 0x581c3c185c10b863fec2a495d51bc216346f15525885e022cb0385490b063fec6268605006602e43e88831077a0ffc789c14d1d153136138948096ab581c81890351fe610dc26d8b1d8b82170c6e68dcf0af6375227dd607014207340ea85c31e1a3c040d38f090a9213ec5aa84db1df217a61e38f1289f73c0478696071e12152421787832baa17042e183878b1e3782014c0a1123e07340ea84d90a163c3478081a7085e022c014838709f63be430280332c02209c41887d10172060477982872c7d0e1e78680a1039a07540d38f090a920e1c2e085c31896549462643878f0607542e1828704fa3bcc1ae8181163a0d8c59640298a163c04b2088271e1a02840e681d5034e590c13884d9070e13d478480291dd20d2c13a8ee480531524138958710da211c7e385e9040a00a402496011df15906b20964384ee3bcab20c271014207340ea81a71e023c34b1fc869106613641c384f51e1215247e395870ca23ba41a58ee4ac7b18249bb901cac77040c173563984fa5202b1bc24b283d58d62e185c726c958ce2e185c71b8158c646288a2ac5f17042e185b0abff57fc03c562d80ae18541ec562b80863c72b13c5c10b8e1292ab8c4d1278600742fb9376a0bf4f7c389505790f21f92824c4f72c1d40ee02f9376a047053c39993e6a00f13cc2e185c52c4d3e3e28383c7281a3c4e9e58ed98e524f9a5a9c5c50b8e57c248fc91f1e363b6259dc6a50cd1247eafc903b0b863e3cb0c905f085e55c4803891f2c0e415c2a484db1b99247e48f84f520ad247eb0c95710a16417cafc903b0a9202840ea943109b2401c019808b074e41242e285c30b8e3c4c0be80f5123e2d4c08b8b3b0fae0f343d7902300960f9aab8c5072c3257e481d905f085e02842e281cd03aa170c998940d002e3c4c0d384d102fa55c482b56198a0657d27f1c5c10b8614442d54f8f9f1e3f8c82f5617885a0f027f1d5f52c323f8cb0b5627a662005c2685619abf240ec216900720d714041e14fe38b82170c0bb85b09f1f41acafc903b011610bcb158f8f2c323c4c0be80b90fa220c47f15619ac563e3cafc903b085e41ac0459627200e181c273960110621f4405c81812c3158ae01880331e26589c8034f8f84e241aca408f8eac5317dc1725627abf241ac27e90570a12137481d87832ba913f627e960e9f1f09c47898f8f2c4a401a7c7c4eb02fa57e481d842f05ea4d247c788312c121f6482b80f5022d589602482049fc757e481d842f2692401c17e8fe32c470124ab456218bf6135ab0fcd611c2e0ad4655561d8b86171c04f86650845586e35c82e6ac3355ac7f1561789b2141428084f10a063c4c803905720d600d49a480f5270d58562e185c7083a005499856138ec61752b08c8c50e255836ab58f1b034d582e1a58382ac1317142e195fcac0717142e185c707ca0f9c2fa801b0845580621b83c0a70f4e1c08b50498b82171cb0084a5209158062e085c50b8e580455f8a9908e62a9ab00c5c50b8e5804240848d1b7d58062e085c50b8e37f423b8dd8abff1f343e155f38366175aaf7c1ed0f4a1ce42bd83752a9a519c3ab5591aafe0f9a750c28f041922b676c95f30c0a3a8475b95ff115a3a6c01a9609077e20c441487d90f6a57bc38093e72b22580476f85031da605fc08b560185fa3adaac8c5c50b8603bc07a80f31d9e3aac36184d6915b3b64b0696012c1657fcaf996030f8e22b4ac895eeac035834b078ecf1db257fcaf986051dbe582c2709600ac1f17142e19604ac1b3b64aff95f30c0a1364b059601ac020efab05c02f029a396ab04c4d909da138c76f8ecf2c0f1adc9e15605820a1342affc22b047a507c72d55fd87624dba750cea12bf708acaf6c28703fd3a86afe95f30c0a5814afd95f9104e20c441495ed265e1f1c3da8ed32bde57fc7505605abfa57cc30283bd104e20c4414932f0f8e1ed4af796051d433a6cb038eb1050e07fc12582411cb63a8430880512adb18dcab68078ac0f1c043848edf0db21ae41768eaaac0b57ccafe8605077a580641887c72c053b06b008ec0ac0717142e3814d1cb64d4403d8ec100a258069fc8ea0abff1414afa55fd806a55ac74d55fbabf257b476995f509b214141df80351d3557e62e185c72bef196420d55f58b82170c2d555f38b8a171c1ff83f11cb63b04af8c05f07cd57be30285c50b8e557476093f91d42184431c83ff07ce017c72d55ed885610dc76255eb8f2e1d72af4c74902ea0d72af3c28b018950de03494368ba716e42c686cd0ba657969ef870eabc70cdc18e54b3a96618da16bc10905ad578625086a4abbf015c10655dd8e62191aaedd4e30ade05ac1c24fc7811610bc7e355d990220d1aaebc5ef097d0f6e25e800b07b5575625785750ad615242178dccaba715246e655d18cb60a0433755cf8cb619b2ae6c659083d572e13585f5044957263328420ab8f054c0a381e0ab8b16ac0b585b4ab8716ac2da95c182d615caadfc60f07f2014c1ec55bd8c22083aaddc7ef0f65548e37e9522ab73006c20f55b3841a0b3c3ff87f0ab631e7cad7c39f1db61c3aad4c3930705566e01080c28703068c1c0558f9eaa0a3c043558d8e524e22ac5c7250db50e061c98380ab0f03f435884beab031964337556d856e0832aa9c7290db5413639486de9db7208c466438185160e02765c5fb0dad) (ReplayFast.packedGroup 6 0x18b4068404fa09a22ea026c07f00f6078c027804d20ae148245dc62b0822217e036860a9017183c308880b0b96217c25a88ad8a0e0f0a42fc62b05f61042405c6090bde183c3088f2f04824e323f3c4ed09c612d4b03864c8f7717142e38e4b27f238f2383cfcb27f23c9a381c19f0b59193e7c093f91e3d19362e285c71e6e4fe480c460b82264f2a2f8c243278917be2e285c707c917362e285c71cfe4fe473145cb8b8a171c7d193f91e45153e2e285c71d81146e99787be89fb17ec33744fb812609aa227c7c71079111e26d842b2ba5104e4568ebc88233c6c208440b881610440cf85c10b8616b4282840a8823102c0068e9b115a143c75e440b801a102c78d8e9a8817104c208840a88273c6c456940d1d791046ab584130822170c78d88ad1d7a3adc76f84fd0ea23b3c2a48de288231044209cf1b1da51046205842b1e364ccc75e440babf23c6c76243db89ea581a1e9c4f92c0d003e3688e16801b57e4006800f0a0a3f8c27d41fd89463fda0fccd01056e318a0e1c3c1296a02e20dac3ff116d05e63088051046e0832095c1a10b82170c28885ae81f70ffc46b40f98cb609b207bc3ff07e20fec80a8b531d0d038635c85110db90156a5a83bc801f3c04007962700a902ce2e085c30a1a16aa02ac91f1e0a10a422183f50b8e35fa007cefd00aa003c77c4055801a57d448f8efd00aa3c0421680330c0a171c2e293f91dc6038c26c83c110521ed41188b531cbe01447348b1d01ce3c1202ac5c50b8e0ffc1f3805f1cbd00a60f5943e801b247c2e285c7005200347868f011e32180c0598ef90066139cb0088310f8e015477e93f916a63b8c72f805107fe08dc03d40559e323c3477c84e70c0600ccb008827106610bc04580a1039a07540d380550826193c32685f10bde103c1d385c50b860fc422380f71b460fc427386030066580441383d301c21eba07bcf191e1a3be4273842f0b8612bc28a8dcc81c304ac07184e70c0600ccb0088290f6a20b444688b11c7217142db85c31e120ec49b78ee901f2038437386d527461d4411595ed1de5038628f887f10f21f9c45181790b9a168202ac0e309ce180c0199601105a22c441887d1104e1ec4217808b074e38e42e285b70b8615242a78f0907624dbc77481f90d5a038438187070be6193420588a510fa03dc28e851f07e201541ec40f78b8217142e38dfd0afa2d42071c5c50b8e18443078ee327f23bf2070c6ad0daa1d442c48ef3017209c41c440d1968215f46d940b3885e17142e185c7200e3c242a4800f1dfa375c6e083cd1b09003e2e285c72b210036014800d0a1213ea006c4110052247c824800f074618140198437001a02cc818903f09b61aac1e0882701a217cc0fb96391ebd03462e285c70c22183c79893f9202102ce21b8033123e18141d190490b8a171c068905b0166139c1ff88cf10621f1c11e935120324fe4a9b8f3681a310dc01984db1f8e210c1e040b3a0923c4a006c4110052003c48f9049001a40c482d808b1e264124072843709ce00cc30283c110621f4405981812ad63f5a006c5ef0bd61044014800f086e00cc48f86050b6e136c1e08827106221a43e887bb1c9a40fc0a68e8307fe0344ac384b9097e003400580f701f658cc33c81b51e62070c07183db01c239a405a823f04e207f47d443db90be112a071c437006605e407180b28387039c54141b587fe209c9978437006608dcade820d0c16235c069880a81a30ffc21b80330c0a136c1e088270f6217142e380d12b7e40449fc8f31046e54da068c3ff1c9a10dc2db89b10cf2153439e84370066181426d83c1105a22c441887d1104e21a43d885ef0af61b54381870711422294449885d01a2113c0e1851b07b503460da80d11176175a0e1c85d0386172c22549b18b82361a1edc5ef0bd60f6a45dc437006615f424080b28f7705340148411001e10dc48f85490ca2170c3dd83ff1b091eeeb1c8e66801f247c7f9900d001e1c240a78f9c8e9f17142e386110c1e1d3679693f91fdd182e0bc80e32bfe02ca007d00d20923fec48f860309ba152435583a71c8e16dc45d84b9097e003c09589b11f8e21243dd88b10fd21b54305860d0c1e1d343a7945e93631944b1c8f58917721a445d86d50ea255ac7e244b58b8a171c7a393f9204d10460148411206a247c83384b50a124004216860309b20f0441487b513621c240a78fb4963b17042e386370d2212a24d8c91f200226c41c386030c72053411e8e8e93630ffc4d844b5806614248004411882200cc0159001078e3a3a208d0672c1e414c355891f0c0640d404584b5008e4004270842d0b8a170c2e38dcb1b9a36f41e084b7081610444134047808e4cc227dc77b0f12408a25ac1f72c723d921c3c5c50b8e18443078f3d27f24072014c91f005213eca068b55070e12d480049b1829a3a3a208c833074e313420844b5885a00cc48f86052c0e414c04583a70b8a170c2e38b1d1b9637346de89b1078212d425b840b104e31363d785f300960f4cb1e4b1d885a581c82986c7014207340ea85c3189a378cab58b1c989b17042e28551096237646ef87970ea6236c44d93f11a892c760d58fdd06fa2d221c3cb550f0658fcaea8b1d2c0e00cc302842f011617042e1814d1d160ffc1de88310fa23134a92838701712c762178b1cabab136caea563f885e)))) (q (q (ReplayFast.packedGroup 6 0x22ee32a86009163187c1f448ab80c6078242fd31510be2a7423e8dc290bf124c23c8a949017202c2498491090a2a7a405c80b1596121c54e480b892a12246f24217842e0c723f3cd5108fa34e23ebc0cf090211223a7c2c30596304a3a6c4e709da476a39ec7d70e7a1d3c1fc874c8e7b1f5c39e90dd07ea438a3ebc7e70e9e1f5c3a647e78e7a436a3ebc74f08024aaa3a6c74d25851d3e1fe874e8f771eec1f883ef25fd1eee97183fb25ad1d3e1ff83f325a91d3620083f725611cf639e90f707e2439a39ec3fb07de43b2383c24f283d1abe0ea81d30d5b520c173464f8afa5042326c88b10d918362dc85bd1c45182e34286008be317940e281c90ae21e0499d45ef813a158421045ed812609b22f4c5c3299d17360ac81d1285915360af854c8a9f07ac24095328a9b079c0c2454b8f3a547a28cd03f2c3a3db2279c3f128090c3e14180c281e7231438740e386c20692006c62b0822044c071862b082203cc00684b501a2013c73d83f90c1610442798241008257b475e8113039a07547e281a502f62b72079c00d096a03cc027823d1cf503ce115938c81c7141c2f4400d801a153478d80d107e2181425a804d0c56104402780f3006a03d41df883110521f643e387b526a218e472d87012712038c0be8116801b08ec18795fb001911fe13c829e861f1534315847f082203d40798729001a08ac78d80d107e212d418780350c0a0efc41887d9009e045c28c823d1ce914660bd82f11d5511fe00684b5009e08f4737400d9e3603441f88605096a18ac0068411009e03cc01a8f7f1cb5003625a847f001a013c737400d8c56217c006447f81a20fc402686050c56003401880f3077e20a43da86390c6e1e6c41887d10f8e209c43488330a9a03d40898f1b0d8e12d41d285c1039a07542e3804f048207fc13893511c66152c28c85031d1e069c0be84370a9e2b8457280bb0cea11fca9c45198f3617142db85c717b22f7433a85192c62547a2a5c8690d5e12fc2a5873d1d1e17cc28189348a9b3c6c06883f10c0a0f6c25a862b1d9e003401880f3077e20c43e3854d009e4d4474545cb90ea23022a6c3db009e08f474544f38482080a25ac62b082213cc79b854d1e5a12d42e085c30b563cf422385ca896b03cc068854d1e5a0fc431584b50c0a0efc41487b5009a173479e85031e8e0bf479395ed050e08acad086708b9b03442a68f2d07e213cc79b85cb0b8615242158d848a9f1524aeb8fc68a9b589c2798f370a9a140479e80d11e6a153c2e5d5f91e61153e2e185c7088615242138dc08a9b03cc06885c72c4e3cd41fa96151e62110c6c744f38b8a170c1d8936f1e3e153427a84f28a9b17142e183b126de3c7cb0384f385ea3d1a25ac035082103ceab280f3096a136408985c50b8613cc2a784ed27ae15347a3454f89b217142e18f2d1ff61536120955109a113ce26c811303b617143c485c30a9a3cb42798ffa8a9b136408981db0b8a1e242e184ed27ae3d1c279c3b126de4f0c9e5831b0bee17c225ac0f309b2581c79b84b5009e182a25ac4d9209903ceab284d909c61394796900d009e413430540e39d1e00b49a840d181a2181407980492662034430184b50c0a17b2068c5ef0b9613cc32685010756183425a854d09b2038c2e6862b082200b4089938d01a209049e540d1809203447978f3d0a9e580c3eb8f3110d23a8a306c5cb0a0e17ba2a7c0d1022e05fc0be82050c1a0a142a745cb81e60e8c2f784d901c6173446788310fb218ac20880d1005a045c07185cd0c5610442f780f30746136446788310fb2171c2e285cb27f200b40bb864f2c5e3cf22e5c62b08223cbc35684b505f60bf42e5860d0dab0904af646ad81e60e8c2f784d901c6173446788310fb218ac208802d0a064074327c0d1022e05fc0be860d271e153a2f7c62b082217bc1e187e701e517be1e180f30746038c2e688cf10521ed441887d90bde3cbc315841101a200b408993cb022e090432784b505fa57b4306464f8c56104438382030082153c0be9389203917be315841101c6173436a864d0752193c25a86ad0bde004c024937701e617dc46788290f6a1c1c36d45ef8c56104432784b50d5a1b5432683a901c6173499880f3119e20a43da87070db617dc2f7470781c617341ff804d0e021ca49d1823f0b951ab636a864d09c61ab2327c6d50c9a18ac20884e50daa193407185cd047a193a36ac5c50b8655c2327c5c10b8a0ea432787010a89193e36380e30b9a01343bd87890c564f9c399864f0c7222ac41788cf0d5b0f0c079464f81c617341ff80f3067a4e32316c72929a917b628380f38b8a171c3a640d181ea03cc2f6864d0d860342187c30f067d18362e285c70e0d17b62e285c301de03d426b864c81c72d4c071454d8b8a170c35586ad0c9a4dbc068438789c6585a026c6090c22183c02685cd20761844307804d0b9a038e797804f8486507a026c62b0822183c308804f096a202c3a783ff005e1eec30685e70bda17042db85c309da0bd41df8827106220b443487d90f8e22c406896090c9a03d425e8117097e05dc0af804d0c5a1b542c485b1070d03462e285c70c9d013e308860f009e13d43268503070e17b426c88bb029e038c07a880b0e9e0ffc01785e7077e209c43484bf0a9a12f441887c70fb21ca43dd860d0b8216dc08b8177009a) (ReplayFast.packedGroup 6 0x1e54366870ead1b11f4a2e568b86fa2bc2b44c4c516395a1e096935c8e2b231438a86c72a3d5a16109806aa3f70c8c8fd568387621b0c3004945928a1802063c193018d1c56375812d0f021e1c43c88090e29155639f81630aa91d8623e80cf28b91c5628f94d3095e0b4c36247118e2a1d84388566fad060a9cb37568398da0aa45374c05946e0acc602568197f60acc5144c01980228cab21d643055231dab35c7972cd559fe2c88c14acfb05ac0d3567b86ce1cecb3cc6cd0ead38e608185051c7159de06f81e0aceb079c4fe55e58f3a1b442c595e4ace70dd4464567186c62322a14c59106ea50a445f566f98da0afc520566daa96234ab35c5910b9d59963ce86cf2cc959a639d954b11a64e92b33c58b0b1e2bd2b32c5cf2cc7225c44a88c5117a1c3cb30c7672749597e04b826a9b7736ec3688da0acbb3c24a49d4931e19596e2b981cf0a5d596623880d328bb04b4a2e48c38f2a230a3f1c73902be060e3ab87e30305595e2039290acab1b3c3698ca8ac7b1e54b1e8714aca711cc2428d30aca31cec1a254aba9565072b27c8c5117a57d2b26c5970da61d72afac6cf2be951761e686eb28b9592e1ba9350ac9349bc92e83f124a555461ba95508f771eec96783f525655796af285ce91871b34a9c88c32a3d54e63ca86cd2a71591e1e692d6ac8b16542c6857b13fa29d45a98a78ac8729ecb20c2a7149158fe60a82b317f9300660c82b3180158f6461875caa2f545c55056338d021292b18d631192611dc64e56318902123464640f381e62362579c0ab15e5585e010801d01bd2dae1478344854b2dacb0b963105720a9451f5631944e0ab4511561796d6282c50682a714252dae5b582bb058a0abc5fc4b6b96d60afc1548b7ea42b48541ff920eac2b04fc18f56118ae6583e27885b4abd752acaf556078f3a1b3ca9456038b2602ac8b35601825a147aa94c5951cc60df4a9448b3892222caaafc0532abe57fe2278078abeb1d543b3870eabc722f4af555dfa2d21c248b548b38c5e22caaebd07922d20ffc8a4501189224042aeac7970b1a5042a2ed45d0899574e2bf8407257156f62ca837726a156b619580baab430ed42cc914cab230cf439947c18f764b123d9c0790f821ecaac3c5710ad605bc9db55718f4a50a4412556d879a1b9c29048c3917a230aaadc7a10bad47ee1b988c8946b0b048fd8a34a02318bc80846878d0e0782aa8c479119154fe02992d51f4940463d090110bad54e62cb875c91d323a440e532f8c2a0f7260dc17502da1352601c8a7265e541a51aca3518060acc60d5537827e0c72890d06f22420fe4891552587fe28a2a90c2cb1455544e249879d03d6175c996d32d01d9541e30a95dea99f0b941ad54b5a4a643041f9925c83630ddc45f418982be5324a784187830e06c40c450358a7e1b7a7afc8d30ea91f762ca8e630fba06225bbc2bd206a2ddc7af8a34a953517c034868d11613ebe1938a5085833ebc16082c3055628faa44c065044d47ae8f590c70462424a8f5c23d045e47aaa02d40505820b0c5375049812a030a15ed049057a0b041618a12a7df092c9f7547782ea0d7aa2fc06904491fb630881790fda18daa16c6cf28595166368942dabca175a007c6cf001d508e37485d28d0f0744343829aa82f43bc88283f121c95036033852b07d5501654782bf1a753ebe7d78a7d054e292a824d049057a28729e1d1bb0e9a477a9d9c7950d9e1c3a9b6d36d181a0c8c60e430b861604b4ad653a390ba232a99ad33504194e46404830a908321042eb468786a2026c343536f873e584440f5175a2ea0394882536d864e0cc4603535d879a1482464c1ed262922d645a88c8a6a34fc49ae8824a62b1e94a158824a5ab4ecc03c51fba3f60adc15a8a26a3f72fe41658a22a1db068c06250db8212135a82fd05f0bad419e1088ed28e27114c45440bb8dd21c4a05bc0bb000602da818c02f2061415e0ba8572a0a7017c9d75049857e0aec5da503b8596305281ad035144e0b1c505503585920b2c5b7503180f24db445b5023a7be175a80cd1fb045e4412459c79b0dd21a5438988c51165404644c88b5916a1a52803c7310c913f8e3678331249930467f1837506c630427f1cc0f06da307a7eec09301853f1e08382e48a3700bc1ff805102f2146c03c4fb5806e030a7d1c45326c53dfe02f83e89ecb52cc1de4f5f858a306a7a0c051104e20c4414932f0f8e1ed4ab643db82ca044216bc3db05ad3cf6345953e91cb17fc4724387806a0e1a79bc2332721174e3ca85d29e6b15eca90487b88fa21ea798c4812a713cbe30b88ba8d5f042c357464f83ce193a2a6c57d0a993cb6019961689e718142794f1380665802786c0d329113c260b194589e0b11eca1145838b06505a70bc2491c2d085e09d82169da704ccaf14ec189ee556a751c1f12a25399e0f894a89cc7079ca3b48cf8746233a44ec1f7113920963d28824968300ec5a04e4d8506541a205c113081512d625a8f409c970e0c723c38902d20d7a0dac605036938f62ac84209c7301140d081269c6703fc0934e178e4a4f926e0c6170c321e425a9c5a716a50c263748308989b0dfc12d95e897bb1694a574bd98126023c14f4b558baa53ac2264b5389862c725a0c24f04012c760b5856e95c317e432149b180ce0f9a49ac1cf038e069a46bc65d0845)) (q (ReplayFast.packedGroup 6 0x29824fdc9fb13fa0dbc5304c5dabb2201a51dcc5d147531666508d3e8ec31d84367954d103e231462c4c6986d60db459a4c5f856607a46608c5f18d2551c65857458b4a50ea62cc2b30f3e547c62c870eae870dd41b68d02ae830b54693573f920e255c1598996adfb1e7cb7e573d819e033464e4c5b999e0acc62d4cb999722b32b9dc03701815ce66a4859d1aed5afeb5f8d4eae6f29c42ce89fc93f70d9c1bb89faae6b0b2c15b848f18dd5cce367879503d20cc4aa68edb2a3d5cbe96285d925995986b3093b2ab47568cb978d5cae6323049d9572f8566329ab96ca75156e0ad4522572b8caa19a2b94c32719a95c9e450954b2e4b1ce467e5315891a120464682b31a8135ae6b085351ad52c460f582b316224c52b91cd4f1aaa3c346b8572198fa0db4631542b83da175a536c1ed285607b4536571f94de59cc549569facea1e74b8f8a812d3e27f2536d3152a9a0d8c536571f94124c52b8ec6b92e37140c36d530b8dd207ac3ce930b0bae225c46280bb27665c6c65fd36f056632fab8dc2cb056e18bc636571985065442527ca4f15015c5e3178c749a030db46804cd1917a1d4a62eccd105963172a8bc2890cf950a62e48a7f15aa2a84a8b81ed0f4a50a2b81d7031215371e24684811b8d5c566a68c978566325a587cb3305662c3ab89c3910566228466986eb1ad14cb699685d4998333041598d7c93f30ad44fc56c1821e1352af9ca7f14de28fc5398a7b14ee034c23c879d2d8129365488a4d155a2b3456187a52be55c4696292d707e643e2638cc7118d95c2e24a84891a955406159832318bd3346b858cd09f5f54047d78a7eaa030cc4a80545d9fc62a4a659cd9310be2a0a650ccd518fa3554a2e8d6a8ec331846508c8b0ec232cab87cb312e1b0adc583536f9af60adc63e532f8dd20cac9b74a5d80ae4cba51dca5114762972b85c2b718a52d563cb8b54ae131b3c3688abaacb307acb2c57058dce59663ce849320bd297e5488a4d14be2ab45619659154128261ba837314115c0e4cd968d8566256aa2ec0d32d1931663748c589913537464482b328ba354c23e8d3c9913537462f8c89193e5a346585701929a0acc4c556ff8f3e1e6c53e4c5d8566317251dc2b514755bc61f0806aa617123424b8d67992a0acc6a54a4f949e0ad45694c87ade2321a65bc7e1030d32be0f2970298eb29bc9858a8e958331d4523cac1148d2b2e6578aca98eb31d415b82b31acd32be65b82cb2e0931d663a82cb195d2b2eb808aca958329dc15a8ac0a7772ad429a8abe9ae734f41598c88997332e41598d74996f35cc1598cb6a6170ad45204cbdadfe4c2c6bc82b319794c2e98593baadff5bfc568570794fa5a045035705856e31dab3ac1ed2ce95c0e1b9936eae03292415a8a7aadff4c2c53f56f185960adc63656db8f0e239418d96f127c5321664282b3151951b6009946c990f321c1598d3aadb35b64b6d89a1090a26bab2dc7810f0e596a7d2c3f11f495bf63ca8d76adf70fc48ca56f9885610dc8b056f786d6340aa55c0572b6521062ca94aa8f471e8c1cf44039082100ab7ac79f073d5bce5978cff06de35dab78c02505cd5bb630f83eca6875bb42b943078dd202ec9a1830696432c84680836b16615bbe3ce879f1ae54dbe3cf936eaddb15c426385b4add70df46be56e98c3e0f92926c2f1243d4866926919305ea4862b73c0691161239610b88e4adcb262c4c7847113195b8e4cd86cf13392c8e1b1837306ea2c8a58fc3631a5a0df458f56e186623372b6fc79f0f4636dab6ec6cd25991f760f387dcad472c9469f96a31a715b6e23c8473133d5b664dc89c508e2269ab6bc59d0b1237827f1c3751fc52da61b9837516d1527e0f28373293e5a02b6ac37306c62c12590c37306c62c82b69cb67056a2c42a2ecd3d1ad2354ca2e8cd296230dcc1ba8b1096cf0dcc1ba8b66ada3197420f56cfa59a4c141f892e0ad9b4b7c1f992caad831b9c42c55f383da5ae242cc3cd089a216442a8879112657cc9ae46878122023c0f042978f1e1e3414b82990d0d4d363c7878d2d82597c9a6434d82160d3417056cb80c60fa2063c091018d5b2616a94d2ad8f026c0f0467d8cfa5a42638cc5318e21d8463a56b7864e314ab32c7810ce611e4b5b96652c8a29dab62c2e7063d19f633e866eaca7265cb29898ca0af0ec41d7899520ae25d2b61d6c3149a0afc63d56c385520a9c53f4a598f2a1b3c3ae88d9118a4ecca8f86e914b15a76367879d2d3950962c99424ad83197c13456bf8b12351ab44c5a72d115af676d8824827f1e1c10b934b027e22c4b41852ead7311e41e696b90bad5aee30b8644ad7353aca2b56b781a611e4a2e563fac7e28aab40c1e506e60e7a3e0d68118251eee3dd87c0ad6b132436256b383d612042eb564b8b1a592ab58c1e506ee22fc76d968ea8d711c4a3556af851e2ff29f4c73b27d259eab56d4a704a15aae2fb85fb0d1d5a662df8f090e7e5a62b54c31b063204ec1124c05980a307251cd5bd14715a9e367854a8307166c0c156a38f2a5a8ab52c22904a122d6b4982508e1b1e6c36788b50e195a8e0f3969ead430d9c46453dfa7be1c42b4fc37d0b2a1b3cb4ed66328215a6e4698756ad33220c4575697a4e2176493c5695a33e17648cd56938c2e190ab48c6550cd9182e344860a8e2b175c38a8896ad1f) (q (ReplayFast.packedGroup 6 0x4e2452f83c32e121eec5378a9306ea29620c4c67d1f5e32f4b7f93112a2e19cc52786cf037e29ac9b78cb1102e062466096812e0e1a4cb9b963c837f1cec1b681be8313293c7d78cbd14761ba4b7f8673102e5c1cb8b870c827f195433e878703f219fc3408699027e062419b944d05a65a0c38a81fb0a9e5cfcb7e8cbb2e7a4f8c35c82db11ca1c14b1882b30fcd1c1636795451aa233fc39d836d18c63d7a2a7c67d03f21a5c0c4833703f61c543c38ed30d0204cc32a867f289a5a0c68193f9027e1a64a8b86730f3a4c54a6a88590662577c2a796db18fa1c14367803d0f764b146988d2f085a3cc22a7c34105b6153c3004859a25e039412190c08e2b07e4340818902661e1c76986550cfe0cdca2696831a0604fc339970319722ab4b8a8ad51b8e53749f181eb0b221e5c16d9743287e1d9c39d8d0f10b234a20c4c13f03f2545c33e88a303121c541938c5a8e2b062419897290f2a1a040f59315064e581c6648b130b2229342ea8cc3112a0db4aec41898d0219cc38a973f2dfa32ec62d93e30d9e1ba44748d510b7e06245b58cfe83131a046a88d4908ee1a645268b2f03c65ce41be80ab1aa606248b582811ada05d49ca48e999761a0433982b303d2553464e8c93103616fc459954b1616293463347158d0219cc2dc879d03d64c5447487150d9e581c4578a6d149a335429a8c5e94db2c4c59594230a6a2ca238ac1eb18c226749f1871519a523a61598681262a2324588837506c6293463548a383f204fc3408cb92e2a2b546e381eb0b221e5c2ea889f1046228ca80954c914707e43408aad027e19f4b8a94dd0ce632e46e38ad50f2e16440f585d5112621542258407080a5c0c9f187811ade23a44518a4d02ea511458784c50b6923a609a84c9204522ce1ba88e92d0104fe0fc86990d0219fc32a86730f0e32cc4598a6d066e3b4ca26813f2dce5354af983312a8a49745498ac5079a2aba536c8b30cfa07e43408cb30ce63ebc53696fd159e2aa453d8a49151a2a7452d86cf06ea1ba46e480f32a724eea536c68119661e74b4f971f149a29b451f8a6114a22a04539836d2cc929363c0837f148f09f4a8848b383f21a0433f86550ce6509453f83211f5e04fc52641f98ce622cc5238cbf197a1b3c56581eb0f3a321ca969011112e225468088c5117a57d43aa83310e7607e267bc42d24cd291e4598a47149d22ce98886550f0e22cc19b8ed3289a0b6c10c86008e2b1e7438a48b3947632f44598acb064e4c2a459ca3b1f5e2b2c9888cbd2a2e19f43398c75116629f49b78cb1101647ea666d7151541217637385bf0f2a547c46588c110fa552c67996871985147e1c880cf0b7e1e543c086730dce3724a8f8cc7164a232c460812d03c621f442e88a10f7a147ca43873902b212bc20285731a6d1d8633982b303d20cc43b04c638f0219cc407885526b6112c6aa8d6c8e0b1a043c086730b7207ac3ce8ccd18fa1b3c8ba8cfb0e0a175c44988552a96318c67b8391290e5c9c6aac4051ad131f63ce81eb0d021e043398c7d1aaa175c7988893080a2154b918d6982e615ca666c2b3066233343678cfba192039489a4ccd8662333266ac6cf19aa330c665836d0e76328266ac79d0b72508c5b58cf899a71e740f5868118c23354b9486e928b235aa666d67118d5317e67d8b6b1999228e4518c5f1ad204b4669454f8f0219cc2dc879d2da6264c4c79057133a252c37387390a9e0e449ba56d385662574b9989529db73b6caa65675918a4ecaa77c6e9064e50b63ce942ca9db16442ea50238ce61e1c29785350796357c2c68b54961f31ec65c8ad50f2e16e43408dc70f0219cc58794ed1cc61014449857329de5c4a681c7872dce14ba5b5c36d2ce922be3ce90230a95228e65c8ad52e86183462f87971a0631ec6b48cd3071a1cec16a86eb114622bc404881116d60c32b3ac73b0ee527ee4fd8a80a9db32e46e38cb9161e2b5455694dd29da398ab22c65d08a6106a62eccbf2da60df4b8741bf997a5bfc7d78a3b05aa1dcc0df81bd18ba0c2240bccbd149e1b3cb7f881f118a5d323b9c38d0dd20c9c16a8773101a205ca6fc30903720d1a9b7c7810f1a1e1c0f7816906fe54440d2835b04c2047c08c946326565d3ca8a4cbf997e0b2c9b74a4794d62b2c65e95172cea0db439d9751148e234c9d285750b1a15ec53a8a7902d650c2523ca6b29be1cec1b6879d0b721e043398787101e552c37386e9148e28ec09a944d042e0b4c986935b068e14bc53c8159116211742b954df8e760db43ce85b90f0219cc190833714761ba4a6f954b148e234cb2293a4aea329ac39d836d0d9e0cc40f6954d2e96207cb9688c50a9614d4523574f80c2036c76996ab05c959d665e86cf15961e74b3a8cb10b2a0df4af5574d997a3ebc38786e9147532c66588a06a74707ac9d1574b8d9a32862c6815a94d7328453557498f320d9c784943328395d1e1b68cf4abb322f4a0e542991fe11cc47e5425a85232e29d1c0ab2849243e48982b3121d23a62ce88e89b930f346e4951e9db73b6c9d95317a25e03948604d53815611dc89e4cc19412327e1be8a80955b2ab464f82b31aa52b566608ad49b934e8ca2b4cd5891a12046e44cbb9aee0acc65d4c6199aa0acc6304d0186ea3402889c2b7059631bcb9a80ab0b32443c2ec9112996327e44fe4ca1a62e) (ReplayFast.packedGroup 6 0x51c6a2b8edd008a0a241008b4104565164749545f87fa517aa2bd45728bf05347495457806610cc02285bf0b72515ca2c80e70456126c43387d1040209c413e95891ed55166022802f28ae16fc2dc80eb28b201e400480511e8a517c76e84330936219c43187d1105202d40da827120d20914100545f805e03aca2b945900f201447a285bf0b72509c24d8863105206d4834824527a1509e0228431084a509aa2cc0450b7e16e43e18865093610cc21884251dba509e832903d0512067ca13545787fa4ccc8054a3f86c628faa22c27d2a09095613b8343051e0952a12c02b00f103ee02880fa980f07dc60353f983da55c2659ccb31b26361c2408d7ea7d30e543798790a777199c30053958d0634a29bec65b0cdd4dd604f95c8a6df01a49b7530f8c761802908c0172b3548369878228a14f483490883f9214d2bce0568af2a6df189c1f45361985a1b3c615534386a653d298ac5f50c8d4c2ea4182e29b770574a3894c72a81367e6dd86d30d9e367a971d2e313ae1b444f952e38da61b3c4ea52679152499c20f46bb8d7e1aec3c8529f9baa1b3c6e950ed851643b293ad5cd1152499e06a829e888f458c8b99151088e45ba90ac279240d36f66c08dbd079a372a903c24d03fd475e30e82269057219441551c18d6a1acc3c851bf8db214f436e519d848e4f928bac7270dbd455e39c85810ea5452ea848344a26b1e5c2c686d30e7653842e751138dde1bb430050ab84fa52ea7d5c33b11c12ed637990668f43128434087ab0d4913363d084cc9713106423644cd83d6125c2eb407f9f563ab42198f9880fb13342b9400180fe000403e4a1da1562e2450e82b3176943fead1972ca1bf0f94b7490d38c461e42864cdc10c8534461938a3a990f55246884c75990e31d2855d0ab05960ad450650ab96fe0adc509508ba86e0a8434696e8a0ef047c08c839727ee07840b39462a0af009c9fb805d05412fc65db8a1f05962fc2811c0812d0935a66b48bcaa0230db41ba8cf89f470db41ba8a609a2334fc1b18d109f3f160425893029ebf04cc0ab4f37a5064a7c1ff90d29a07340c8e94f31a3824b6427492ac9cc717dc321474fa80a28a43a78c289b93371c60983751859371e1b8837b1a7d35ce2fb96ca9adf17d43354d6b810a016402f846a9ad32f045e48a152e662e9a6aac3eb00c64cea6a9c6610835354632b866a863f04cc18f400d801a247a694c6411a1f1e9c35246178c2e3e7a681d1b507e246fa680cadb17720dbc5cd4b1f963e5bca451d649114649641f7926299f700b479b48e38aee238a66ec79d2df933563cd96ee99a719eca2b4cc38e825a22660c6fd2a6d32ee313945e996319747d14b6b96d632ec6588d4c99770ca419a8ce299630cb46644b93972632c41968335198d32e631094a8996333741948d3c993b115c4584c958d2e5aea644c3af0d1531f621b8431225d278e4ee89e30962274a638c05f116131ae1f783fb251d319e02e8aac98c7222c4154c618856456a62fc4e522951f2e43187ca98b70cac5ca4c598c42088a603c65126fa22725c9cba717920cac5c84235a0f608d48364b6d96de2de41958b6c96d72f545d4832b17252cbe83883ff22512cae83b83f120f52c461ff83f325c52c3e046957c96170a3c28d4ad5a32a468c270919c955f0cd41968c06955b1884112451b846e146a539ca7309da138c93a4a73a4b6139492a4a6d94da421484584e1211d29b653684ed09c643fa536d0e509ca437a535d4970a89297e93791e9046e430252cd25321820ffc9374a4da3760ff484647618ec2429c85683fb21551d8690a84010ec123a647490d721960fec86848e991d210041ff928091d34a1c1fe929891cb1b0cb6048bb83ca4cba451d64907f60fd4927485d8f1e1e3442cc10909a1205e8eb84e123711f9e1f991568ec30ff49084715a40642941fe92068e1b1c34218842724fd1c36949842525091c1612d816906fe0d72362c5852e91153e08286c48a3f214444a41f99cc64d84a3841bf82de4d0a0c4c615295504fe33e86730f0e04fc0c481bf066e3b4ca26821903f21a0434b86990a7207ec1e283e50a7e53fc28f854f0f765c049f182db0d1e34c469f8d351a6634bc67985bf0f2a5524373966d2c991a3e1598c8b2e66320a2a7c6cf0da235841598caa8a3f1e1ca2694ff15aa147c3dd8d728a3f1b4cb2a82b31abd07e60df87871da6086419b944d0266062409f81f30caa545c33e878f0f1a32f498896930d1e07ec29c8c87286e14fc45d93312d06568c35c82dd11ca035c36881e10f76059c04e81270bb24f6c0fc970f022a16648898d4a83f30b2c1598331192a49a489a41bf831204fc0f987790cfa19ccb95867f0d021a5c34c85390bca0f9429f938919120f0c3b08c7118b21b3c3dd8cc71a6a34c4697832708ee147c526885c831304fc0f987790cfa19cc3c38189066e3b4ca268219037e1a0434b86990a7207ec2f283c507ca14fc2ba94ff03f24f8c16d854f2e121eec5378a8515262a245438a6307161e7c2df86e727d1153e56a8a9115721b4c3dd41f9ae06243447d89010d9a1eea0dfc189066e1e1ca268ed3043204fc33e8cbd26225a4c0fd8c75117614fcaba93310d725cb41da86d124b64b3c198862f14f9062609f81f30ef219cc0c4867f0d021a5c34c85390bca0f947d7853f0aea))))) (q (q (q (ReplayFast.packedGroup 6 0x1b346d44ac5958a1b345614e359b2e12245584e2b820200142de90552042401427083ef1b2d17762de8dcb0da6377a1c0c0070b7616f42dc85dd1bb20e046eb45dd800e16f42dc8e2b070211766d28489157d0e062b0855f0ab2001c08080050b6e168c2ee85db0786395422f845d1ca6503479281e11c920e040178e349ca716dc30d86231ca61e4272ac5b707ca437c30d8e529c57001c2dd85bd1c0b368c03cc4891579001e08085bb0b6e16e42378659000e01e4702841b0842005404c83c5200a3924715846b1c06177471fcdad1c6f37842448ac69c5716ec2db85b90ef21e0434090c90a6e381e6d68de1090e38aa702c00710cb19646c24079800e196403c88651b0b02742104079800e00142dd85b90bba36146d683fd0a6a384427684e100f23a226ccc78708ba14ba6c2c0070bba13c42d54865800e196420d88650a4611bc6c281dd0f1e11aa6c2c8650a4e19642db81e1013238f2432c0070cb200142dd85b710ca14149af841b1b0a13846e684331b3238dc1f78e031d7d36162dd85b71c9e3b347018433202e0fbc6c24e038a56117c0f04865800a001c32c88649be716fc2dd85b91c0614c46f948658b7616e49af8421013221947838ecd09da10cc6f085311b99219630384e109721edc4168865086600cc1e048658c0e16dc74c8e37006a078441b852b07de3afa003c539000d0e063038e4f1c6a0ff441b40078a6a0014080865910ca157c2ac838109c2415472783af0b6e001a1c0c1010cb221941d985b91b9e10cc1c08e051dae347e144866e870316e41c98e371fd6395c71f8e411a3e0e041a18e449c0b0ebc32c855f0b72219c6e785b7268e342670984871b35001e433800690cb398443284d90abe196408083c3200a39241d785b7268e219e30c86f50c01219629c85350b72373c6cd886389122ad2430ce050d9a381a42fc85f19651ac644685a08203540c08044998c161194235809501b6009a1dcc6570cb215aa167c6590c0104067f382cf000a04041dc843308620a2424c449f807e39f224cc6b1093e19643018ed109323b3441b802f006a39640a68e988933156471e80210132027471b85b709e2219426884ed0a4e3a640a581e08773001430185bf0b72219c0178033006a0a24349849910c2218c3d888291e860ee42708edc90cf001430185bf0b723952358c6030b7e16e42128e55084a16fc2dd85b90006103c3588844905700cc78b88430779127e30182891d8610cc019849f10560ef2080c00510ce10cc218842520d25604819866f0cb643b47e685fb0c065004817810109b213b477f819f277214e42da41018c065004817810126920efc41384f10f62134c7a18523201d04061b08f5d1f0604041a184f11a11500641b9349806a520477f519d8c561a92834d5811d853b767668edd1d7e39642fb8f2890cf001430185bf0b7616e433786710c9617ec32c86910932218443187b1106620a47a1840d26920ee48078eff09c23b04817449f8b7e16e434980e9093d1f2e2df85bb011a194420a42cf9fce0b3c78d8eba859f16e41678ef70f9641a44338d86a0d316ec33786570cb23fc42148d852e8a2cda433c4292b023fc23e5c0310b7e16e4138827d050e3d5c7e1869301d202240bd849f0f9602c2167c5bf0b720114ab58fc3290209c413e8f570d2603a424f88671002080c11582cf05a20a3c1cc8f2b2af23e6a7f3c3fb0802540c73c8fe70009416617d8f9a9fcf053477b82fb02aa3e6a7c8c523205d3c5e2df85bb284d3b767668e991d823afa432c5bb1b3120de27083bf280212e62dd85bd0d5612e224dc14d1ded0eee04a802680f305347834007a68e19a2002c005000e402c21980439e363b72003c0050786503c2808edd086a4192002c3bb2016001401e8e92800b010c2df85b91fce00147de804310ce1f1c07582390001001602181551d26126c8348007000a08f45dd40078936001c8344005845600141208f44800b010c43387c7000a3c5c0aa8e93005a0eec805805100f2039ca078edc8937001478b81551d2600b402185bf0b7220dc11582471e8a03ac028849b00f21f1c433483782aa3a4c02185bf0b723e4441b88651fcf03ac24d4f91808616f4398919d0c8e3d1430d935320493d0e2df85bd1e85001e02185b90b7e001a72ac3bd10521ac643180068777001478b8043006a16ec2dc86b120ca13a41dd882d111a16840bb817d02fe3b74af38fe68d63001478b80430d6241642df85b91f2220a443184990d2239542dd85b70b7a16e46c28d871b06156c2ed85252e561e42a13c08b081d3e460028f1700861ac482c80351caa0ef430290690b7616dc2de85b91b0a361c6c1855b0bb614dc292934721911ac601a84e30776500425d40438086402c1fe83fb07de3a4c8349025093b186c792824f0a76191a021c0051e2e00f4749840107ee41a4812861b078a004c02183eb1dba148c0739059093a559425d449d8b7e16e44358863093a1a443218533078519360be84bb0c9a1682284c17d0b4112ee2dd85bd01ea12ea003c69309310016002900b008e0014284900a800b16fc2dd85bd0b720114a2b8edd284e517ca3890690c0a516474986930932218443187b1106621a441483bd00060014003840f204a40f41d6805f012a009c082810320b23e4435884c0a8b351c4834823d28b1) (ReplayFast.packedGroup 6 0x148c2f8484b908e212c0e8846108c61dfc292856e9097211c002846f0bba212c35a82ce909716dc0028847109611bc2ee82ce90971adc2b781cf03a636648e048478d4e16f42dc8e250d4e16e42de884b1c4216e42de88471bb1212e5a380fd0d4e16e42de8e0d0b76386c002846f10962d7c4ed8681198605ac67686d90c761a92676c4c90c02105c2b8484b968e1a9c0bb837d10960e142de85b91fb616746ec484b8b7216f400286a70b76386c340817710962d1c4ed942f26ae105c88986d8968f03f435385b90b7a38342dd8e1b0b4e38945af837d000a1a9c07e85b90b7a38342dd8e1b0b4e2d7c6ec8e250aea1b1c3b581bd0eca1d5c46d87e12a822afa425c5bd0b722d7c71285bb1c3616dc35991c126ae0df41c28e448d4f001435385030b7a03f429c8e351b951a9e23794548c2f2364462968e87c30cacb5841af8b7a2d1a07ec0fd0e02185a0a4c8471c4103f607e80050d8e1dac0de81b70eca16f42dc83e1035e2d7c08a814906c2060c712460d8b6a538a0a4c3e10b7a03f42dc81af16be045430685bb1c36136400285b70d4e3914778959319da4fcc425810302924c2455f8e7301ce3ad2676c5bb0b7216f470d8ced264a3dd416a8d27167705d43a4835a90971bcc9f981330d7258ec0ba800726ae11840f046a786e635920d7c4d9000a1b7435a85b90b7a0f8407e860d000a13642db85bb1c36276c35386dd0d724fcc67695c11bb2105c0d7884b1c421a048e093572e823902425c5bd0b72211e2438da48d4f55840024499a98a55021f0c0fd09b200142db85bd07860f842a18ddd076a121c7248e270d02470436b43e18b7a150c6d440fd8b7216ec07e85391b5a03f429c85bb0b7238da07ec3e101fa118c37881dd0b6e00148e084d90dad118e0ee81d70b6e11bc3c88463075a0f7c26444638a5e159423243e18f0e03f40eb84630a5e001435b83b10c1503f607e846f000a126420b83e10e4a2cec20b86810cd10f8600284d907860f8434095a687c303f424c8419075e14e426c80050b6e11bc235852307c21b5c35a91c103a6393c724856f09c616d4a318e3a893311bc24c933a8c2f1364260c6df000903f623780fd267614e434085bb0b72381a07ec3af01fa11bc26085230c1611aa2eec68907be11aa260c0fd08de04d46cc846b07be0b3a07ec0fd000a130435b86b90b7616dc2dc8539026a36648e08395010e390471d8cef060a053c72144c1800a1adc26c85b7026a36648e08e4f09c60f0c72440fd8b7616e4237846926761a0407e85391b5903f626c80050c2e03f400286b70d721a9c42383c30bb903f600286b70d721a9c1fd95651fe23dec6f880fd08523aea07ec5bb0b7a3fc47fc8ebb01fa13044258f169be316ec2de8e4d281e3fc47fc8f5701fa130442587ca908f16ec2de90391f1a415407e84c110da211c3e58f171ed2393476b42cf875e0b3a6dfc16f004d36ae0e8845f0ae501e69d8839e800b01e42dd85b9000a38fa6d1c46508ce1e1c562c1d70a5d2b0e0e88572800b2b0c00245f188ca119c3c094be88bb15ac2b687812995001e0ba9452800b01e400380050b7216fc2de8dfd0a761b44704400780f216fc2dc8ac51c1611746d18079000e16e429a846f1b3627446c886810be1368e03c85bb0b7a16e470d85351c212b1603c80050b7616e422e8ac51c2214cc3678e2c958b01e422e80050b7e16e45618df50a661b3c7044ac388de001c22e849908ca0eb46c845f19c26121c6e7445d8b7a16e422e80798a8601e22eed039084a401203cc539000a16f42ee80790b4617c471a8ac3000a1b345624ac38b7a36a42448ac2958b00142de8dab09122b122f8cddd1bbe1b346e540798b7616f46d18dd70b7a16ec03c45dd8a7216ec2de85dd000e11bc6df94cd0be136fe29c8aa690c316fc2dd88609b2f1b443698dee9b23119499d852307be07442648572906f596c23244c98e821d1430044998d025caa080c6812675001e08085390202001c02dc5350785001e1d781010b7220dc003800508de364424c8d970b7e16e46e185bb1bc210640808007075e00142db846f0a46132c2b384c30992373c3058df109ce11ac7858e511da207249bc805b1d1912662df85b91b8616ec6f08dbf0a46132c26184c91b9e12646f884e7007e3c2a6dfc5b91b2f14d46e784e109ce41426c8c005000e20dc2df85b91b8616ec6f084171b220a1c3374d919ffe16e47e187511bd120de41b8431086a126ca818eba906f540c0038fff08663b4424dc6591a3d040624d85bd020220dc29f8d96906f11bc0038101106e121ca2a85bd0f5614fc70748378b7a14fc6e54101954e001c1d78101000a16ec2db85bd08de136441b8d911b7e375c6ee8d83082e1ea438d85e503962a6424a8ddb0d024c3c3a087909b7f16f423781f30a8617946d487ab090e389a6c8c46f0d9a07cc2f287ab1bbe36ac2438e28954f16fc2de8dbf1b2216f42df8489154d37c627684eb1ffd20de82e84e709d640140238f108703181c41b4007800e16ec2de849b070217767028dd6893716f42dc845d88ba37621c0c5590702001c00285bf0b7a168c1e185dd1c5637c46c883b51fda3fe41fb84e5093639e2715c007070215642d183c31c5600142af85db0bba394c34085432d25394e2db85bd08de11ac0ee87910e3638d456284891b56)) (q (ReplayFast.packedGroup 6 0x15fc96392b90962101ca51c539138152861d783b1134226942bf840725da12c429c89a2a92f05aca6c54898b2e15fc4f3547187560eb496590e128cf0fe495749cd9236519c0b4816b12fa273c4e689d128e226424e6c99128ce52240b589cf02d225f44eb8367139952360f683671e695226a338901132205a40e882b3059625444e985ed282951c64eb89b317ee1614ba48343137d4cf606e933c939b0eac1d7857b227e4a14949842d1365259e4b395231399519e78d94a28b071ce42c187950d9a2204b4d545f8d7e133aa2cc3c9008e069a822d04517a1515e99494d6a8a707bca8a542794520b146094847908e0a7aa03caf1058a27daa00ca97058a350a9d8c1ef2cf94e8e54e82c51a914de62cd8b4aa2970d9cba54d7b8e76452a5e9cd7b17a54d263c8856509a94cd622895cc9d133a2463782af14e14c662198a82a6132e2c50f82b3176d135635d84d497032e9c1598b8097072e0c50b529f8d4a186c323525180be43b601d8084a193124c834c3311191418e1bf93fea0ab40a418e504595be56f45eb50298c461bf4792501d8a6a2eb280bd2c523aa138c97c50098a7257c2801c597076a4b02800c59503ce50fa7f3c55b0e953f062c8858b17c93eae2b285149f332dfc6698baa9f1b1a0463841b18b2a06c41bb95e310393e0e32a86570f212e0e5d482b317053deeade89f49ef31a1cb3b4d7b8d223a3c1658a1695a72b4c1628d7a9eeb0b1c53a4f698d16180432d829e9af3535cb688d789eab0b1c1628a9e9d1f29c47478ba8961b281c1598b0c9af322a414e4d5d97e2357416482c714fd357656882c51af12f8655b8d5d17c13ce6a6b88a89abb0b146ae4f3385920b2c5d64f0586fa34126b3cd67153d3bd6219803307793bc63d385dc9dbb3b7415782ad14e93b7663982c514893ae6a8d85b49c8b06fc2d842698cb609a263cc2812a09292e2fd8e4485630ac463c8a4a9d1f0b246a54e89858a0ab45214c79855e0ab453e4a4b94960b1463c4e7d806a0ef273bc0330c0a18447b24b7396e630541628a2a9ce71a0c09f44fb84f613ea02ac60501d2015205cc277017139a63bb87870d4909a607c8269012e0a8272ac6812dd9394e0678f0529d613322f6c65b050617b2728c1332911393e37e96149c9b039486c4e498e8e0d7a722c25f11bd204e1b682d529ce204ca694af395e628a271bc4f91c6d390e330855f08413906228936e9c7f157c6a94e3b844e4eac030829e9c6f1adc2ac84d49c6b08441504e2b8de63eaa713c5410db9387e1be86cf0eb906160ae836f030938762fd86dc9c1714e47924e059c0a381e51082cb1771381616382c915012c665918c691631380e1c98f389be31a7c3344ddd89ce3c4a6dfc00d238136a62e2948c9b3317dc32342e9a9060ba26cbc16f098e15b207fc0ff024e050ca0345578af2101c2ea94a10aad364e24693a29b2318141ff8e689ac717dc36e480586da2012693c267012e5b1a56ac55b099d29ce5398ad49a4b17d42fd82e72d5134266cb929e99ef2394a914cef8f0e319c18e4ced8cb21082675d28725020fd493e463f8c7e1802673c77f06b53146219842d20512fe63bf852e816f02dc894912f084a44b205bc0b724a610a492840b7886633da02ac3fb0866015405b4bf78bfa19a2582c5f50c851fde1cb87ab0d061e423f7c6f30635144ea4a81a486871284a57420dab76083205cc03102f602e212acc0b182a0cac61a417987260e5c67381790a263d54ac7827317f20d8c5fb417999ce09f41448f552b1e05e47bc8f3320c6402417e8ef482f33ae41b080870726072c0e98395072e0d0c12a8c510fee0c143f78f9902f24dc477a81a502f62c120bcc0870496093473b81792005339e7e082872b523f02659c2810a25318e5a28dd50b2a373a07bd50301ed1ebe0fb80890f5d2d1e34f8670954f17142e3845c81ef589c80085c10b8e411407b8cb2916f52dc45b40f78b8e411407b83ef07fa247c80e90531d1d220e3cc8331117e207cb27881c90ef1e5caf5484b81ea139435584be84af4cd412b47f58bd61fd412b4805864e0b54374873b2e62201440794de908f32ec06e936e906f16540f3815a8f5305ac0f885a503511dbe2c088d08d4f220c43b45dda7c61a9222ec61b07c9001622e8539000a2a9a2b0c1731b7d0eee01b83ba88bb00142df85b91b26370a0a4cc630b4103f6a648756800b001407e87230db203f422e87a9000a1b1c35c81490ac214c436f45618eee1dbc2dd81b70eca16f470f8d631c3a1584ad785bd0b76358c190832b289a33aa2b0c5bb0b7a0d841bb836716ba4c6469244c18eae118ea3396f488bb16e40a485bb1c7d052607e8775000a1adc0a494e3163a117439184c088bb14fc2de85b90a6a38946ec8b5f0b3a0df41c28fda8293001428180fd000a16f42dc845d08c637640a487a70dbd118e2ed80fc88bb03f400286b70ef21dd43bb85b708de118c6d5933b0ac21df42ed845d0b69118e562846a88bb07bc70140fd800a1174281800508c6117435380fd0b72373c2ee86811a11177635c85b70b7247041ca80871c82339c182958d1c85118e423846f109620dc3058d91082e180437c84630bb920de1d883af075a20da425c45d0d4e03f400285bb0b72140c708445d8d4e11742dd80fd0b72384429a884688bb211c237884b08ba) (q (ReplayFast.packedGroup 6 0xec41d7800706da25d21e7c69117ed05860698913260226544c683cf0b5226445fb88a7131e101c0b043cf931a034c4898bf7079e229c4c7443f875e0ec439d90fa81a723e41d883af0a9a2fdc453898f10b6001c4ba80a31296034c4c6859d03c602ac23b81850fb61f7c42a87d310a6334c07694bf087d15364c6859d075e0ec44cb879703ce23e4055848d11ba17544ba8895000e03242a6485b932a26342ce80a3129611042038887110a216cb728f0c914f0eb41d786810942119244cc5412dc5213e4938805122105864c683ab075e262cb728160905f16e42de85bf294627123ebc92b000e24ea3dec3af076225dc00389a48ec725b4a9189da8d97548c4b14679880e26fa319c9232851184e3ce85ce8b9b0eac1d683b125be4ac426d92da8aaf23bca4b89048aa720144b6444b9222548c48e4449875e0ec4a6c856b03a21e0414f40a7a2e6039488140a381461a0c5fb40a39246263c47c85ff004a00641d783b117ee263423b80a3132e029c4ba8007132a101c2248553089602ac0568913128607c4382837f02d2096c831877f06ae0a74abc820328c20b922a9c923131e2fdc0518997014e25d4224898d07620ebc0038995080e008c1d58019075a030c06094470b521c140eb89910efe14bc4c984b1256e0ed44c5444b875e17648ad4449931a0ec41d78007132a101c47c84770896154c8ad84491315154e4c68023003203041e7899c8897028405580ad1226250c0f894e8814f029c4ce444987560eb41d79153228e1a7c1f89160814f029c051899711f2248c4c7898d004600641d7873b079e244c06081e3015616741b7818522be1f6c203880f0b9a53644ca43cf87560eb41d79301132a262c203858525724b441da83cd132214c44c940a78146265c47c8923131e263423b8bf707560ebc4ce80a703c6244c98085a9132a26444c5840702c30ed42ec92b4814f15d41c68923131e11dc06785bf075a0ebc1d8873b014e244c055815d06de36ec0c282530fb61f7c40788810f7a1f4c784812901da26542e6829d0ae61dfc2978993025a257c108892f00e6262a053c73b0aea248c4c78477019e23ac98085a9132a26442038f09110a2204429885b11a611242258763014d028e47c8923131e263423b83af076207aca638575014626540038975133a1e5c39d85d5112a032445e81611336061448985a713221b343a94185815606120b0c1611246263c1e784450b9223e44c6847717ee007c00c83ad0aa619044c584a5125e021403990e68aa72fdc3d389230b92129435243cfa98e15d447c8923131e263423b81eb133a1e5c2ea889307620ebc0518995000e25d406785bf16aa552c1e78993079a262a1e7c3cf0a76266a1e7c3ad07621ba4373895f2a46264a0b0d4c70aea23e40f58923131e263423b80cf02c21d8c225885528f5058647c8923131e263423b94c70aea033c0f5884f02c210ec2ea932d11262154a5f87d682c3248c4c788f9019e263423b81eb298e15d442780a3132a2fdc47583af076202ac48985a72b8226744c887350f2e1754449889510aa22f43eb844b014f184c33c869107420ebc1d884390ea60ed41db84e10d9a1b2c2f992e5114e1a7c31992ee8147531c2ba88f903d61724491898f131a11dc06788eb0742151c203884f087a10e405180a7133a16ac3cb95330e72136444988950aae215444088bd02c21f5c22585530ea6184c33c86ab0c0e1fa441787b9079e0efa427c84f10a6215444c96130895531e2e48923131e129447c898d08ee008c00c83af2a622654a4b89130182580aa62c1150da6060a2a6c99506fa1532a5fc3f313154c062d29496a55f0dbca0e49238d1a248a87dc9750e72001c4ca4ffd879a21eca284923875a0ebc06e846c921f43a44e6890f124652fc2a283ab075a0ec48ed930127063ff487d947109c20fcc96c50fb87560ec49c18ffd0e624f241d583ad21f64abc1fb869f25813ff61d583ad1ff94c0600f801926021904042530187560eb4b67814d23870eac1d891c3258e13948dc51db8bfe1b728e1c3ad0762476c1f892d909c6470a8edd30109c6476aa5fc53b255152de93b83ff218952a61d683af0d0211b287dc3ad0762138496c83f3029a43ea954c9230bfe1b5c1d883ab25524b8c9ed52a98bfe1b5c1d583ad076205349c192e31ffb4b841f992cc9247525c49189e10afe26e2491d4970b1615dc4db490fa1d22734491890f0b1a249a490c68108c9243e4e692a921d2248c47781eb0926174444983ab075a0ebc1d892c7255e4ae47fe892112321a0423680dd121d248649185b9075a0ebc1d883cd088a2474a91853b12222494535879d0dd21dfc450856b0aa22482a50c77f14d54aa61da8916a1d3273479890e90a722472874c9150f56008c1d58019075a0ebc0f985e50942245c0608919076a0f348a292af085e4aa2798c343292e43a40a685391e6252844cf4f3187560ec479883b5295252dc4e189c10afe12c496354b7876a0eac1d783cd2ba62762a54c3ab075a0ec495792ad09be46ca798c3ab075a0ec44db89af136a12c41e68f30a1d30d0ca5489af133e43a4a55c539136943a6a4b89b70bfe0eac1d683b109620f3496c92ad21d2139c1ff92dd2b164b6aa54d497068652841da94a9138652241d583ad255e0f3429c89d8a9530ed41d583af0762) (ReplayFast.packedGroup 6 0x174407e80a709321cec1b785cd136e26cc4cb85832955173624c836f0e7605dc0d980a70b6603f42ff86d70ba2008c00c85cd139e226433cc99101820ebc5fb915f114e19e24c8c0ab1201226624c836f0ba21e540d989d103ce21022e6c79507560ebc1d886cd25ea4c0c9668757085a138c65b88da893305dc0d980a70b6603f44de89e70e7e11244d58498889306cc4eb89e70a7226444d640a7814e1cec4de89bb02ee17fc0d986d7004a0eac00c83af0762275c05387350ad6049c97185d9022a47548e684252379071629c89df07560eb445389cb135a11c41da83cd0bb24aaa07ec0fd0b3a16644eb40fd937a166c4d940a793760ebc1d881c5014e1dfc07e856a838b0ebc1d887750bb615aa053c9bb014e536407ec1770bfe06cc36b85d100460eac00c83ad075e030407e8bf7114e0714480890d11fe1b342ec9159275a10b421992ea838b2fdc45385d9015615d40ae85ff03661b5c2e889ab2a821f8446d81c513ae1e5495741c5875e0eac1d683b12a72272c23b915922ca13848a440fd8aea05742ff81b30dae17441d583ad137a26cc47e879506de1b343ab81e311b203f44628539136a176407486e7258a4b5c4cf83f10e15029e4dd81770bfe06cc36b85d100460eac00c83b1038a26ac06088990bca11244de89b311fa166c36680a7029a4f6a224c023003205dc06085ff03661b5c2fe83ab075e19bc6f885cd015627242248281227e44dc215913a8b9b240447d85990b99272606983ab01560accb8095a112a122661d681d31376170c2ff81b30dae0eac2b187910bb22fdc9a392e30f7639cc47d8899126126ee0d983ad0762242a4d5c36501a512660ae85d10366265c4d589d113da241c2cc87950d9a12624d5c15d0f3a079c6c988411219265e2e881b3137226f44d981e72e95264e4cc95e4932317440d983ab07620ed44c892c70962270445389e315c218bc9654915876a24524c2c79f01a525162e881b3075a0ec44a24975a292265c8b249678cea5a624adc4b12c01251637386e912cd24961d683b10dce1ba44ba490ba9422692466d14d22da13848b945d181a6242cb46890b132627ac4dd848d036627542c581eb0ba2225445e8851075e0ec449180a313921e94466843d080e27940038985292227ca466c9bb121602ac49280a101460b2c4f78683132627ac3d288cd0bfa17fc2fc8945091a06cc4ea858b03d6174444a88bd075e0ec44f99491130a001c1bf94470b564c7a466c2a9119a256a4d2c3af076215ccae2856a9327264c4dd499d89da45740cf91ca93272fdc45389c9036627544c989ab133a4c044f285d9132126760d989d5132626ac48580230756006449280c101561764ad0499393262fdc45389c9121611dc01183ab00320ebc95a840713ca4c0449280c1015645224c9c1b3132627524cbc4e122d5264e1da89aa8b9b0eac1d683b12d9e470c0a6938328e20ffc1f985cc93230eac1d7857f080e0ed495c44b7a1c243ac1f8910087a30f4425b937292e318c4196965882c30eb41d783b10efe1e040b0460f8c0a13cc307939e928f14fc25648cd857e028a327c8fb091a267a23cc4790922271a2a6c79d0c9d13361d683b10dce15320d9c1b313e6034c198879f0a6a277c37383ab075a14fc4f689ad03da10fc464942b115e417c1b9889705fa0bcc31889271012534c4a0812112e60cdcb7d9196887f264424889f0836706cc29a853f119a10fc4a385350dce268c2668997113e208c069893f86ea0cc441244cd8926240a21fc5350a7e23343cb8971127e232c44d899708de10fcb5984cd0926264c4d4443f887e266e9f880d2932f1e5ca1580d292e306cc4a3c9971215233646689da927f26649d948cd93d6241cb9980d28fa70ebc1d888a12a961ce44a341b392fe14d429f87d3127e034c367879506ea06cc491895312ae5af4a8f41b392e21d8c4ed89a7138a4ecc46588cd10fa208cab681b32a9925c61ba96d9119124fe4ad89eb1356248c051955113911f4e2ff8025064226644ad80a3065e0c8c49f87d312e1266619880d2932f0acc06949959292001c4aa49938fb626824c8c46f08f21f6c4e5498f8cf65ae24c6c3352b791d8e1d683b10dce1ba43b1498b8b7a16ec4ec497f8bfa19ba4b2c3ad07622594a9189c092ef1e741d683b10e1e152c2a6c6e90a99112e1d683b10dce1ba4225497593b2548c4b5496d99a222523f1c57d03ce1e5c3f1495f800e16aa4a6c73b0e7225fa4a5c38b0722028c4ab494793c2001c4c049438596034a49dc8a70cd124be21692949257001c2d84887880e221a489c1d50f210c66379831892230a3c603490f82d20d5a47cc011109a1052477c0070b6523aeb8088fa91330b1415780a3129922161cc80d290b724e41e6893290a71a7c33647df924612923e9c21129764f8412d82e68aaf0acc4ae454d92e6548c4ef443f8aea16542bd8556879f0e3c1c8894682c32b1423640d3933a0f3c4cc816101a611bc3ed965281a705844cb898d0b220f3c4cc879701a6244c21f80a312961534a4b89950fa6224c44a8855117a3c343ac898f06c252a44c581d1039253ec48747db875a0ebc49047d382c259ac4cb454d82c215342a385ab131a23e40b089970b221e5c21f81eb0baa225445e88990ea515364c6899502c2265c2c88797087e173c44a88bd0eb2)))) (q (q (ReplayFast.packedGroup 6 0x11bc3ed85d1075e0ec42d983cf088e10cc24c92f1033e458a24cc3af076213844ce444787560ebc95e86cd139611c44d643cf836605845fb82910bfe1b5c23787db0ba217f41d5842508520f3c36691510cde0a2c944840986ea034a011c46f00460eac00c83af273a111ca578425018245321dbc29117ee11bc3ed96d8852305840d980fd076e0a440b080a70ba206cc2ff83af07621b5c22385ab000e26944c089870e6a1e743668408833f138c0cf91cc888f0eac1d783b125724bb427092f4876f0a440b081b30bfe0edc22386db080d111e1d583af0762111c2ec92b909c24bb2223c3ab075e0ec495a84e125c9101e1d792eb0bb24bd2148c161014e17440d985ff004600641d783b105220edc223800726021b5c4c386cd0182101a223c291076e2fdc45381610ba206cc2ff86d7079e1b3420380230032111c79880c0888f0eac1d885b30bb2067c80b4407875615342ec84cd09310f3e4f3840713950ede0b081b301f90a460b081b301fa0ec414881b3075a242a148c161014e17440d985ff07560a443de83b50dae16acb6e89e68523058414889a7076a05842e881b30bfe0eac36b85ab2dba27b2148c5bb17ee0edca5481d1075a248c0b080a70ba206cc2ff801f004617f42fc801907621e742e788930dae16ac53585450dc21dfca918229079e25fc22380c10aa2261c4a6826f12921b344508291242d15462ff802506fe533a223c5bb12460eac22385511142153436684e112ba0a4c8f9454da59a10b48b943b7836615342a989c30b560eda2bfc6e906561c3a1dbc5d10f3a05840d985ff07561b5c4e586cd0e720edc96645538ba205842038925132515364f084071389133621692c489330eac1d8897481fb03f42cb857f124d11269349130888f0eac1d783b125da4b1c216916c8743185ca9c438da596453c21792ba82c306cc4eb83af03660ec4053897d000e273c0b085ff0dae0e841c68bf7114e26fc203890108ee176497192ea874305840d980a712fa0ec41d78007139e1614011801902ee16cc33c41618366029c4be85d10f2a0ec41d78007139e16144e885ab071a153444a88bd02c253c21c6c5ff03661b5c1d883af014e25f400389cf0b0a4b8c1d0416186ee034a053c44902c20e340d980a71236111c98089cf0b0a25142e887950e764b8c3a988d9118a26643874447871a06cc22485d102c21e54971844688e752449da93f0888f27442c8873b08131d4c46d889b13350ede2c8842512da59aa1d0c91b0bfa0eac1d783b125ea4b344e69497085a111c145866e871b0e841c681610ba2034c21f855287431744053816108920e344279301076e0e8406943b78b2e1b343ca873b0dce1ba44928163076d0e862cb86cd0f2a59ec46c88c52d1e0cac4b58539093225a21c6c44902c2165c2e886cd014e17fc0d986d707560e841c69497122a4b321c6c40907420eb41d89523089205842cb85d10d9a1e5439d80a70bfe06cc36b838d08e64c0448e85bd0b9a228433983ab075a0ebc2ec8465123224549d64473875a0ec4a91844b83661512204c3a102c21744053844b260211cc3b143a1875a0ec4a918303089205842cb85d10d9a1e5439d85ff03661b5c26686e70dc61b9449288ed02c60e842d583b7876e160ca1a43b78bfa101c49d896487430e841d583ad075e4bd496692e1080e10241db83b510760f52266c3b1089205842cb85d10d9a17fc0d986d70bfa0eac1d784cd25ea4b342168d1f088d13361d683b12a4605842e88449036616ac5fb898b0b2e1e5439d838d114e13344e189d90b9a228433d895501465ccc48245cd8f2a234cb3d80d2899b165c3668795071a12644e08f092d3219ec440895311a659ec05144998b2e1cec2e644498ba205843ca873b03660eb41d88499099a4c044d989b70d9a16042249523136a17363b785839102234c3a944cd814e245a24cc1b30ba205844d989b908e710fc06944498ba205844028962887f1cec0f6914a838b256c353876e82c326f41d683b1087e548c4ef85bd014e249c24c85d1099a06cc4eb838d075e15fc0b089e711c623444f68819089207144f8879b0b9a22944e586730bb211920b0c1b313ae029c493857f075a0ec421f952313be16f424c85d1099a0e341d793012b8205844f6877f13961e7423985cf1126228433d895d0146419c4a082c5121915fe2ba9497291110fe05389270366275c2bf89ed260226f4a4480a7124e15fc4f6930113ce17441c681b313ae12644b98583139626f4203843f06c213341d583af0b9a27c487489ad0bb251aa2e6c38d0f36259a2c1c5bb099a248c453895d13e219dc3cd88a510fa256c29c89de8aff029c49381b313ae17242bf85ab255226b22bfc5c9014e249c0d983ad075e0ec4a5095c0887f25cc053892709321744266838d087e4c04a4b89ed0aea16e43ce89bd02c2272c23985cf1126227c45088230cf6160c4ae4161814e249c98083af076257040d981610a8910fe4b980a7124e06cc4eb85d113ce10fc4f685cd0afe26f22e6c9e7130a17344ae87730cef19ec33b89cb114e27c23b9c5bb09321dca2e6c9230146272c19585cd10360e7c0f4890c8b9b220478489bc887f279c4b985d10366275c2bb843f1126203ca73458381460cac412443f8f3a173c21f89ac89330ebc1d887350e7e57044f340a78366) (q (ReplayFast.packedGroup 6 0x173621680330c69160e3cb85d68aaf1a9c46841c58dd607122a9c75d0ebe1d6a2a8c2d906bd02ee3ce80ba8a9b148ca1b451d8e321c8c3c8450d8a1a4cc2266c6990d42470224cd02911c112463418cee88971bbc3144447806a03d49c383be888b15042d544098f4e1cc435243cf86ea2d3a1d8c0190e861d1c98743af8d02343a1d6d13d252e05f48d543ab83ce07940f18a7a8737079c2c9848d01564cb2158c2b1143906e62da856c81fb0dd41b98b5a81a72f847998f751431028e7478f5517a5009601290cb07f24a1a012c3f307e2435a011c607077d006601180a3004a150c00c84910735009601280a301a606e407e83ab075a055438388a28737125448340d381fa008c1d583ad00da1cf4398840907e6494a051c019128623ea012c0230a86006434884ab12464c4200fc3f9249d0066069839b075e0eb41d580a300460064320873d004a007c2fc8543067a1f7cb5243af81460094011896f121214ec2a189dd13d23ff422293108737028c01183af0762055429d8543088e0e6c4f48007079e0d8c4c144478046150c0aa80a3003203f41d583ad0c82228c3ef973f08de03f446483750895028e47589a9004600649ca846f014603f44d683751192111a23cd13307e244aa226d44703a22352225c5571219111e2a189a6837303f401183ab075a1cf439890bb037242f2222c923138d110e13f9342881303f41d583ad249e0ff492e4407a17a0fc4863440387e60ffc93141b987de4302012c0250372006600c82028373008c2a0833b0de6476c1484025935206e4011833b075a0ec4a918025073703f401183ab075a0ec42a0814d13a6278c539925f24aa1c941f89272804b008c9f985ff004a0ebc1d8839a879f03f41d683af11924d4423784790aea17c20dcc02327e60cec1d683b12a4617fc01283af0a8226a40dc89e30737001c17341b981fa0eac1d683b124be49541f990c2833f1bac4ad41618a8612b207ec0d3033e0f3c0b080fd124620bc1ce839b0642008c44283af07620b14499853b0a86150423e80cf10b624e449e893710f63ff42eb892911261bcc42a844d0eda1da4290851d037212c4a6087d6833f008c1e7816101fa248c1ce839b11e223fc29d8543047608e44818907079a18cc201416182c2150c011416181fa248c1ce839b079e008c0b09313033e250c4e3853b176a10220cfc923079e4c4c01188ff120e242429d8bb52ab6240c20388f482c303f4491819f004503f61ce839b0046221407e88f30a861504b9f895102c20ebc1d8894f0b1625742398f35132903f64ac839d0736008c44283cf056614ec2a185411206241c480898f11fe1f6c47e846f0b1624342398f3501f910264b789e929322772203d4a528a10f3e1e7802311f6150c4a197011352248c0cf43cf804624c419780a327ea38ac192896085231e9c320873283670ffc909419f8d06129469441618926193a053c7972821008e01189bd014e05842c0844281fb0ebc1d88905000e23da053c409079e17fc0d986d701fa05842e886cd014e111c203819f052211143ca85bf00460eb41d8875711a6228437386e90d96008c4da4447a0c217648254291875a4b842ec92d6814f05842e886cd0f2a0a440cf85bf014e0ebc1d8898112961d8c00389e10e721d5c46c88d3118a1f4cb47867b12ae0cc405143cf8e72110a148c3ad07620a44a9185c908950a462e880fd02c20a442c68613112e23141e786e92d1e0cac06943cf8046258a1dbc6e9064e5a3a148c29102c203f405385d1075e0ec44c3800713ce15dc3098897118a26644bb42918ba20a440b0419f82c2174414883b7004626e40cf83cf0887008c05383af076225e400389b6879f174407e81610b1a184c44b88c50f3a0edc2a385ff03661b5c01185d107560eb41d88a6b0dc2267c2d5870b0c565b3a1dbc1610bfe06cc36b80230ba20eac1d683b7079e26f44d786cd114e2b843dd43cf876e05842ff81b30dae008c05385d107560eb41d783b112f226f44d780070d9a229c4db8ae10b021764b674161804606cc4d940fd804606cc4d98161088e03f2148c6cd033f008c4de40fd88de03f41e785ff03661b5c0cf844307de0a440d983ad075e0ec42a28da313410a462ff81b30dae029c1d88539052226b43de8f9f13450a462e886cd1359067e1d683b1033e139c27092d8833f0eb41d884cc82c303f41e7846f0bfe06cc36b83ad075e0ec40b08291033e07c42f2877908ca126422184cda5ba136c9704499804626ba0cfc0231372008c0b089bd0522525c07e83cf08de17fc0d986d707560eb41d783b10b1a4b849ed93030886044c24c87db1b46278c24b88fc82c305840cf4499875a26841f783fd238e0534877419f81fa17fc0d986d7004617444de85ab136e1b340cf84b12955067e01183ad07624b741f7899e81fb008c05383af076203f401185d1033e11bc2ff81b30dae008c1d583ad075e0ec49d692c9093212c44d78da31369126601189b6888f008c05381b3075e0ec44778978879f17fc0d986d7004617441d583af079e067c95e43cf8bfe06cc36b83af05220eb496983ef076f008c4cf4291804617440cfc6cd1379058601180a7075e0ec407ec00712f1008e05383af07622fdc148846f0fb6008c2a3800712f611c43de402382c22fdc14885ff03661b5c07e83b70046) (ReplayFast.packedGroup 6 0x1044393850327cd0986095826105ea244c7cb8fe903fa03dc2818ed892270984489812b05ea25547df4913ac6e09840fe80f72b1a244c48f82f51d2a57b411582411e8e4e3c76f89432c4640324a1c0e500a218141ff8b0b206210b428c4913849a57b2455c0e5116d098609582612ad63bb43bdc4110f1a077c383824d240e485472f938f12b60a7c7728e9b051e08bc0728a0c8e0720ec7df45c183fa58bc07b42619de604ac0a78f968257073419089570e0e076c0ab832104c2255c38381fd01ee1e0c0ed85c503aa1e242e1948f0a2204ac18e891306b61dec17583991cd6170475580e514ea29445308a790aae29da2e0c1fd01ee14442e085c30e051deea4781fd01ee144448981df0f1a0a84190878903b60c7409593710e0e17042e18f271eee0c143818e751d6e28ec07286411f5d09864ab870706421e340ef81db0f122564103831d12ba25849b882a111560bbc17c8261271e250c755877b1cd5250e0fe8e3901ed1dee19085c10f12171c0728faf05221dec5539333262631d44a1901484c30c84022878903b60c74383878303aa09847bb48ab8642255c4b0804512ba1e240ed8959040e0c74383878303aa0a1c7f482eb1f26098608194e506ba09840138aa71155258619081db12ae1c1c0e6815692bb0c840ed89570e0e0734a3c495992ae25640ff9481048a3d1c17d8ee292b3255c0fe80f712b20bec17782f912b6523c78f8e391e4d256e3c681df1dc63bcc122861d04f2080c14f8013044925664ab878d03be3d1ca4782450c3a3c6410182f700263fa423f822492af104417d895505ee3fa414383210816529c9e5495583fa586407b49538a0616aa4a8c1fd01ee140c35c86dc929f253c01a802f1cbd253e77c802d1cf50fb62e285c70c360fb24a6c61d0c89252e41d840a9293588421149459cea0fcc7e5494392863fdc1f98e8692870fbc1fb8e7a927b181401a83c092630cd4acf477b8b82171c32084aa8ceb1c949f345b783da1b9c47a45499566163456441fd8b6e15240fe8575039a07542e1857d29f624c22a4c5490b6f1dec49e89310aea0754a7e45498b8207f46a486751a2e0d8c2db85c31bc2171c7eb8549128357dc7e746758b8207f433a893b992635241598a9c8ceb24f43c187050ef516de2e081fd1a9217040fe96091286345c2e28dd9071625041b189451bce1b9c3cf85b7103624ec1cf45b78b82170c6f081630e7e171c6e181df0b6e203c45083490cea19ec1298de5282a324a4a2d609128207f42e089431a2e37a42e085c31bc217146ec881327e6337a4a1c93d0f0607541ad837f0ef525060fe81db0b821e24190831b0646337a49ec5750ef607340ea8f1b2902069a49dc1e9153924e6551857b153524de5eb857b179d24ce00d8084926307f42e085c3126237846f485811b9d24c6498858d0aee378a498cdd50af637323bdc1fd0b82170c2be8de91bc216245a5457d89462d3c2bd8b48894715f42ca8de2856b0ad4b6a41fdabf21dec2e085c71262109c21581fd2bf224c43bd85c10b8e128c2178427126d1dee499878d0ef6589c35240d180a2014c06849339272171c2e18933083624eca078ff308621a7c816493b9d8a1a7c21a902c927310ac21784270b82171c49c84a51fed24e62e085c7281e12947644933ac4e24cc213842f08563fdc49bd40f1d9124ce32c8931ac4e40b421a8ec50862503c7f949298026553a493cffb2c123df2492c6ef0dda2352491c55f1f5517762ee863d11a92476375960092370d9c9a849198d9e1a9a48bc59127f1245615982c5170d244ea7f8e2b2649243606b80db023512f607a84e3097906160f1859d030920bea49882e9157076c0ef806a80cf019c455490b82ea1d24a7184d306b5242647581a6813f027c332826a920f07bc9e781a4920b036c013490383d65d2a480c35f03c20a54a0445d1857e2852187c5a70ba1024e049830e907709349b843d990760f6225fc0f5097d23fe30e861b00d6009a47ec61d0492191247dc61f21a523de30a8057051e0f7499c95068aaf155c0cf48f586623b6a00cc0191de123ce00c8f6891e30064a6d48ef8032292a31fc0190c7d0eee00c83ba8993006426448678032219a2b0c0190ac1144e00c85128bbb00642ee48ed8032415a475c0192929239e00c911291c7006483b4137803204da46fc019261d235600c93ba8c17006430548d180323cba459c0192985229e00c8f3c914b0064a31411b8032046a345c0190d15226600c950c910f00649f148858032237a43dc01911cd216e00c932a8273006409c40278032009a300c0190c01213e3c086a49083074c48944738f3211ca33bc1e70ced20be2c2888690571ba44b847f7810e36fa3efc42d105519ce06c9022852f0a5c339455182da15423edc6bf15a91f5e3418e348fa7181c6ee416f8b821fda03ec16f00f9110e04984428f7b0014781479b800a3fd23b9c0051d091da600290468ec70014821475f800a3e1a3aec0051f591d6e0028f608e330014763470f800a40aa385c00520811b96002904e8dc7001480946db80324fda365c7952cc51a9e3cc88b28cf307ac99646778f2e2102339c65f2699193e1988cae8c6b1e5ca94463387f2557a30bc2731d2d0b5e35b82d68bff0d8c63445fd8f3e56b22fcc0051fa517c60b585a7286117460b581ef29f5))) (q (ReplayFast.packedGroup 6 0xec407a471782e205b401346d58392516a35dc3950266034235ace4706b10ce619c94ba8d670e5c09a81ef082221bc0ab808311d51ab686c80e725351aae20b8745158611b2351d4f128664faa132c26502e251cc14f406580ca0184068469b9972211c65d46878d0e1a6c8ec84e7236d1a6e26d84dd23791a1e40b91dc8ceb026c068460f8e760dbc41b45f3883e1074330856e8b9b1b5c2e386b30d6a1a6c35180f48b8f398c36b400d801a2402033c00d00cd171600688fa899b0034266451d801a14722e1c00d261517060068f788afb00347c14519801a4d2226ac00d09a91436006945281ff003407f44bf801a4cfa25ec00d2b8d12d60068d2685d300341744447801a2162209c00d0d59104600688e287db003434343d3801a1aea1e8c00d23810efe00690de875300349064387801a50621a5c00d27d10c0e0068e3284cf00346e04261801a520a0fec00d2a290426006810883c30034a4241df801a4f020edc00d10f50756006872c839b003438b41a3801a4d1a095c00d26b103de006934081eb00343c840d1801a078205cc7952cf102ce00686bb21b501ee006806707d101365b1857c8093093c9e840118bee1912006c011001a04ac1439207123e01344a5962527de253caf6822b009203441ff9583119d0136095800d0daa077c3c682a1050e081400a9445240e247c02681fd01ee17040d19625082612d42e385c32bee2554130900d124e3fcc7ac86030d560ea413a8910802300341439625040a004cab7937700f619bc325812b240e1b5425a81f5123e4fbc024836112961dec4aa82611d2a39fc0088e7b0d56183a03dc3a3074a3fba024c4d9078604ac4a5895504c217142e180491f2657f49eb4049825600341b0894b0ef6098427284ed124d00b61188386802317142e18e6b2bfa3a2a006c26103fa03dc008800d07a658247c9400d802204ac13081fd01ee01247c98f891eee58dc735807b123e003401680b31ef900b611b804d0256252c1308ee9005a0f4203dc12b12960984774802d01ea0ea4126938d03fe080c7be8271002601041f68eab1f0205ec029807b04fa3d2a03dc5c30b8e1ebc3e495f70b9a3e12024c0110256252c3c181d50b86171c0ed80b906ba0124383824d271a07fc101894f04e2004c00a801700820fb4173961b204e17ec78c905b1dbe3db474a900d074a014c21180f502f61ebc81f87c90b9901263c181d501720d740ed801103fa03dc2e185c7123e10440e6834b00f60124afb850d207e0c0c74a407b882200c41a5891f0256252c03d905b1eda3a5480693d7075203d40fb808901a2508446741cd8f06075405c835d002201ec78d8ede80f704ac0fe80f70d7201ea05cc1db002204ac4a581cd03aa02340d28267123e104402683bf2c6e0034107822b0172396c767802d1f1e3af41e8c60509c60e1e1ff8f41119d02e609596370822247cb0e81fd01ee0f447458e83011612f405c87d11062111c3028386897b07f407b842d088f02cc73d43d1882205ec13b80e504fa27da1dfc08d04a604ac28c8edf060658dc74a430382f600c4045905b01ea0ea4095894b01a20c0c1208f4703ea09dcaca4303a0b64e3480693d70c0a0ffc223426782560934107c27d03fd076e008812b129607f407b8fd71de63fa41d480f50d72076c393971a83b7076c0468eb72c3a3f3c045812b12963bcc0088fe92c6e39d401686b9123e003402680d1046e07d410687b9051a1fcc107830305ca0084a2241db80223fa435c812b03fa03dc3c181d506ba01eeb0d82e3002e080c19c971c802304ac4a585c50b86099cafe81db08220bf403d8eb7011a3d4c0fb8010811b010404940118b861714095894b04ce57f40ed841105fa01ec75b8fd701ea1aac1d4891f0c0601341df87eb069639d401680d100220234b1a8fce869758dc095407b8b861714095894b04ce57f40ed841105fa3f5c07a86ab0752247c301804d006201ec7a981f701120efc3f487b901a20d2a1dfc5c30b8e19444a0407b8b861714095894b04ce57f40ed841105fa01ec7e2827d2c4901ee2e185c50256252c13395fd03b6104417e961d1f9e00c47eb891f0c060e1c03d834bac6e39d203dc5c30b8a04ac4a582672bfa076c48f83ff01a220c43e385c30b8a04ac4a582672bfa076c48f823d00f5099e1308f7705fa3ba20edc12b049a080c00983ed008207fc383894b271a253c0ed82fd1fae39d47e28eb71f96251435584e50c0e014c1df8827106621a425e84bf0752170c2e395f704fa3f3c7a98651011a10b458781f707a1076e095824d0406004c1f6804103fe09c4383894b271a253c2e185c71cbe3be474d8efd0c0e0fccafb827d1e023b94046842d115504ae130812b0f06076c0ea87891ee219d47df82671f2e0bf47768411291e0c74a72963906b9099e2f9812b04c23dc43c681df122609e41a581ff040a091400a82a104cd244e09585f3271e3d3c143812b1d621c1c737878d03be07fc1228f2305420a3c13a870381ca288a2f9c12b0b8617141308f712bfa3ec433a8fbf0d560ea42e3891f009a180c208938f09ca3ac43818f4f03ee57dc1438fa92c4a19447ce85f3104e3cb2381c2792c1519d6095826112a23dc2205c5030db9098613082f102560bcc205891308223bb40fe80f70a2219d2205cf190e06102a489c1fd01ee) (q (ReplayFast.packedGroup 6 0x4f948eb89270e3a1fba123c2a70366205ca0a93670392075c12394648553196c1a983970d3a26941338646854f09ccab5950304e213f40d98271054a18f43008659054e19044e8869f04e6481c5a080b705520e224ead72f287246d24e9ca6d07fa29b41fb92b32366139495649d1a71e09ca38ec7a70e3a1c9c1c149cf806e02124e6c4eb21c1261e36a82a0857f0f444c342a983de3d7cb618faf057e0aa4b5b49cb97421cec5f749c991320d7a04ac09508d9271e6b7864292075a4425f463f8e861d1c31f4715872603d4095c12b120512d638a84b481871fcc04780c2938b10948af49c39ae2507467e41b3836609c4a53466b8afa19aa4e0c74928ed26f62be874a935f133436e476187a21b6215cd34b286d09d61e993b683670ae41398271040a005463c80170026380cb128f1b135e0e0cb3781b3054e55bc337889907d617ec35a82e50dfa15f43d586a1137a1d8424282752bad26fe0a9814f034d26f6b2182bf2c8126ee3678d74937334fc4dbc6cf1a792656685899519b1213e3ba884e936b019c1f549b38042037a4d7c2b905810f860ef83a8857b1ba41f042b985720af440b8837809e4d9a15cc83705720af641b82bc85730ae440b941326ce4dbc41b8271270a4f440d9c1b304ea1f9a4d6c91f01e926ae3bf834f0635267e030822691db006c47647e7933e2cac1ff87e6935314dc03383e6934f16d42d884f1000d269634183970f4e239c07a49a383d6549a4d0d42f2c1e001a4cfd145229e0fe483a46c58d8a2a2a4cec4e90d0d266e34384ed27b526660e481d12c1920de13894a7106e205c9b3941500c2035413982710712229412086d492071d0c30048ed802623b21cdcda90df218020ddc1bb0735174e0f589030ece174a4cbc5811ad90d4e1a98382932b20146d9499395762ae452b880514cd26462bb858d1ae115262a485770af62aea4c5c58d287d261e1e98514930b17d4397400181ca00024c1c4c92d69260627a955292fb138c276916e92f70f4c4bcc109276d25de886911509c244424b1c96309d213ac92d4963a4ae13b493c49598b8a0fa24a5c94b237642341f991c49297252c1ff83f1210d252e84283f92365247e37d86f70c011fae33080f48e5f17ec37f43518cb6180207cc351013603e238ac35101a116b638f872f01e90aae48f82ab219a0fbc86542ab87ee0ff493e427384e609c40ff4277847a2442139c7eb1e3609c4b1282050026005401d9445055609cc4be897b12c609dc1f98715129625da13bc7eb2cdd09ce78d87eb04e2081400a9445055609342d6948104e609dc17b910692971a7c30d8c9d01ed0aae3f58271040a0054a22803b1e365894155897b12c625e41ff966e85571fac1388205002a511401d94811e365894139827720de447c891910707fe0aac12082f70b5922c666383271a791fae1388205002a22c412287eb116209c4102824512b2252a458c271040a00ec4ac88b12902205c4c048b192b209c4102803b04a2085400988b12c4a501401283e92b9e504a4acc271048225644c14941a282250489b49838482535c1268271040a00ec00988b12c4a50140128d6f07d122c61388205002a260c12288b10fd74d9c9a2865b01f207443f548b1930609c410282451162252e01d94810daa252a4c1c271040a00ec458827704e63c6c1288dc7102e504c9b7912093031b54a0a48b184e209044ac8271040a004c1258241049a09dc1398f1b280a2604a6b88b122420a644a5498184e20904ae7829c8e2b258c4bd871507fa09d489e497fa48e42e41fe924292fb3acc13a8f5092f744dc13a920292f3450413a920892ef44e413a920492eb05e473883ff1fbd25ce7a88b0b1fbd25c66758c6b25320fc4945496faa061cf24b3c02f0c0a54fa0d9d0a712ce06cc854496787e20fcc85643f592ce435c1fa90d092cf259c94783f72531259e4b383f587ea1004866496b91ce1cca4b4c0af015a27fa4a2c14302960342012c025128a49f24b3c3f9251525865979132915715f4337486190c237ca155c27304ee445c891906f0556447a15dc96122790aae15d82ab1155259604e95cc92c7429413a907292c303a407290d092bb139c95345ad8b5a09cc13b911c924f081c0438261062a15f430042a7854e0afc1548c6e8b5b449c13a91fe837306e42d6470d8e1a249c94048ed803a23b24adc533286d25669be936692af07440e481a892ab14a407a49518efe1dd439940f79aa203da4a7d3570b55252eb4882a08ba3017c29a83e68a3714d4a1b42c38d3e23f215dc8ab0586146a15cc5d105720aec5374945a51e0ffc86649439a660afc543486f83de21ba493c70d124d25061ff90728ba317445d342df85be1802493d29708564a4248fd28b21a20fcc94049138a560f9a488c6051ec922ae0288611047a00bc30288aa854f29c41538a4292031814a598ef491f7005c3c448e3aade3dfa455c7ed0c6e0aa496a487b80a218447dd47eb8d2e1faa42cc89906b9211e1f680c2906f09c4338481784e24df23f9c151028a03423f5c63d0d3a078430047e991d603423c1c4c90f051f465138a25065628da3e4c5610add1ee6264856a855b29241568a7a8ae31e142b8479195120acc69a478d948229bc1568a148f13098417247838cc2108a2b4c56910811dee26485708e5b150c32447278726) (ReplayFast.packedGroup 6 0x12345e24e83923e1c5211ac0dd054508ce7418235047e08cc88d4e3b8c3a38ea741d13320e208dc88c4201808a0802692d43d003a34924efc10705cd10d621a89df24a539fe30584649cf7140c2da4e75ae8e353a4e5c36306ea346a07ec0fd139539b67368d3f06fa2c92737d23324560fc491d4b9d86ce2e72736c37506e62d0a72dce5b07d539ae69f8d390af634da71accff06da35da630c4df25052716567836714d1109e21389c518c238d223ac475091e2a9272fca71090635022abcccf1ada35942ab8cfe9bab350c1ba8dd4879f0f3c6a7837d164d0f3e1b983ce93d710cc4f54e5ba7021712719d37508d1318621b8c60838f073c0e34c93833a06540684b2bab8a4b024cec6590bdd066e0cd819101a1041e0838c92933719fc31447ff96ee4d14152468793361a1c275899c859b1ffc1664449a4d21124719842b22591b0e36195228ad315a45954e47a6461ae44ebc10b020e275c1714d0b8fd610823a6d3c30e9a342a3f5c65d0fd5198632e86610b5938e62ac84d09c6b452421792b49bc74b0c6f192e89c3b38743344dc79b8e027a719d2692251387e2c98b429b9b3734334474da7861d3427493049c2b1144ab98f7e935b0e544d64df3a52e459c0bd91d09bc710b48b44ddda8ae542a4eac9d5257e13749624c6984be31a26e6c5f50c89371ea8588a88b1f163c2c68b42813705a404d4dc180be32726dfc4c50f7136ee2be86689b53072c0d24da3a66e55726c5c60b08d53616922924b07e2490a6c1c1231165342e96784eb259531f69c081de98d308743004b73923e04da53bc1b316e51fe644e87f91e411bee37b86fb11a9071e0e381a492030fec480496787e2259a393c7a70e4d295e09996c4882307bc208442788de109a1bcc37914ad128e2c984a28aff1e7c2bf40558066015247cc59d1a150b360d982cc85a306cc16846ab98d231f2342c6c114ed19ce34286aa84cb035413243a7826219ca07cc28101f101f63a0807c83bf081c0ef420d874e23e20fac1f5041922de01788b69adf0df4a6246cb8d9e1b2a6a8c1b32b6501560d980548363079c0d84d278f2a387a603c3a7180d347e1b691349a170dbc6dd47ed846e1fb266cc4f52ac528be60b8b75058a28ba5d0c8d5110e18a25c1cb0f17422d5a506ce8917050b7e0b682de92630a3c506432d9262332c1968d5e94333b745d68a1905662e125d8d253233613b4938478d8f1a0abc1628c6c926700544994bab858a34ba53cc6b914f12dfe5d88b7f173633645d5451f9646147a683cd771a92165c6ad4d019a9e16545934cfd99ba1e5c6be4ceb914a527228fd5491a7d10e621c851f0ba9271621392e722ce10b49604427884e2712671cce306620cbc5ea4ce397520ccc6a64b33add62cca4cec4df133a4b2266cc4712cb90aa63d386970551205e34b869d0c3a205a4e5cd6106fa2ca203cc9cb00f11b0e3618c1b2619335e58c8b232ded26ee4dd8d7689831e5426048b191620c8cb704bf797ee334c6718d4d23f62d32669c331064e33225fbcde7066235220c4d201249e06248f3443593be2fdc21a912899a31ba447a4cb797422d942cb8b5698b72f8c62d8bac85bf0b7c1ae4caf93de0342649c10b01a131f6043822f1cd931ae6a686cf1a9d31a6116808698cf2f444648ba8984b431411e927691f723ec1014c1d8f4e1cca589cb33065a2c4a606cbb7171e2e6c4028bb897ef277c92b4be196d6276a5e9cd8b1a0e36344028cd6974316642ce8e14972f2e5c5f78bed100a2e825e1c37500f31e6403c4995932a36d216fc26305be0d6a2b1c5630b6117fe2ff8f0497832c8c9a84b8787a61ee213dc27b27261b725b1c58d1a9d2d56398833e8137026c137499ba7b6266c9f68686961f1724a8c8b0e96932c8c6804b2fac2216c2595c10909a92c3e631858d0b1e2d3a572c5910b262cd250ec79712da17524e2ca1d273a2712570c5910b16358256cd0f525820ffc97d4ad598260cc46154ac3910e03d20c4c28f03112ace1f8927687370e6c07a4aaf984614d46124aa783da220a52bca572d16307a33bc36f0ced220e1ba888294f31adc0884a77869e0b8a20ec09d0839299eb3f8c1e908305ac4204a598ab616aa4dec377119121060e9884102d226f252bc37506e62c0a528caaf183a0ca46064a4ba9c6134c4e04223840e088c0efc08703bd292660988c9184d29062e289b494472e745c88bc31782155c5df4a1da5824e748a649f38f4e502a2b8c1d30ae105ce2fb81730ac6009c0b6938093c716444f149f186ba05b43c4835882e705cc0b8874a93df15846c249ed804257324f5c42522c127a62ca8b3893cf0b947254427886a109c2189146938753c44e149e587a21b5a4f1c59d15c927862ca88768df31be431449df98fa49b4219913093bb1a0c63349dba08a2ea24ecc8e70e4d275e1c980d093a314ecb74432b95ce2b641958ada938f29644e3840107fa49624e3d0bb07f6431a43dc23710f5244e2fb86d692071a04b684817872a180448f82612d511fbe5d3832317211c76033891301a10de61b8837906f62cd21a9c6570cdd0b06ab78228848f360c6c68d2f1b1616dc6c341b3836609c412382c1072e271c6a889028553098446f42a7923e0c6a139c91f2899091e139956b054e06cc34b869d04e609c412382a9282a4d9c0eb80d90c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc11982510cce239c2a085430ae6039c2378699094a47aca6b878d141a007c4b0845124d23b944a78a111dc5039e2b980a900fe150c4e380e68ae702a403f82330cce15043d3896b04a20a0c7749367138e283450c83b502f226ba119c07f04a202a403f853b23d6193c15294d704650bbe264857280ff02a43d38e2b0c8218ec34f86970a8604a433388e713b20bbc03f8e8b01ea14ec2a084c90b5610d478142ef825202a434f85430c82244414193670f1a283452f92530a820ed450c4129815219043d3897d0e3622aa054c1290ffe094431e80a902520944177811f04050bbe05487ff025209440f786d51e320bbc8318f5f120e15d41b091eb181a4d445cb93450bb2271c3c6497d872e0a924bbc1b316e91ffea4087fe864f0c9c198832319d1250eab789b491f7250c611487dae5235f23ffc6d5025209443ff46fb8df625da193cccb064e357a37dc97d18be4542195c87d06550cb61968c5a8c9f06cc5b840af95b602ac50940a98252094405486fb173202bc09480a90df6094432791eb138e258400f88fb0a7212842ec83e715e65ba4009801d24d223c450648fb894a2f846aa84511dc902be09480a90df609445c980ae8df71bec47040af82520944327869123d62eec56e8ba7142a02ac899912920e244641598ece815304a4128864f11f602bc29f80a912fd08ce128801f054a1ffc06c83e68153094411991eb1d56338c1da80a9182d02be47d80af0252094425294d7054923ee094825111f625fe0d98b6e91f704a43278969046502be09482511cd2271c47081b3015d232e50b88bb94be124c5e8487d96260cd41948b168b5f16bc3434867946602ac57e4859961e4de46f4464f825209449e8463d8cce2e445cc41298d3e04a2177c1ef279e3c640d3420184020bec177918a840346c41769226838b432c0729136831307cc7af4129840218f478d81291e3e39cc42c864f03120a1c0f788b11f5e048436f82bb07321a74333827d11aa3adca7288670a723a8c0e28489243907166ea8d451a9e33d466481c51a8d219e36f854510ce260c2d581ab263e488c080885f2439062609482871e363a2c09482011ce6216432781210dbe3c7c138863d0d2221f44bf869d0cce09f446a8eb729ca264c45d85391d463c0c78083b5031122ee36f8545138a219c4c185ab0a9210d4684927890fb29bca2e8a908c9f04a41008e731e3e3c6c31e862b0c9e0a1c7d782bb11f60e4c44c869d04fa27c242cc20102523c7c78d863d0c562164143890690b34f3c32782871f5e0aec47d827d10b1193e7458a090c9e0a1c4bf464f93fe294c53788bb152104a678d82010c7a520410286d5002e4d140d98e730f82193c9b68e8b144e28dc0948a248c9f4f3c0998b7b0bfb4ef41c44129aace1b549e7862b0dd217f432788cb13ee21f40f793bd10de04a474a8a3126ba28b25bdd3e111c21bdc3bb8787123e0b9c741947c85770aec07480eb20e51f060d987c091f70e6458c8cd706fa5ca2100c8fb04023c7c5cc420184022dea47dd3d11d1607fc78f86970d3a0a1c03f937111f61d844838a0924313c7e47086f70c3223525c8c91f11c12dee36a87fe96df2dbc5bc8a0b16f607a444142bd974e2f245c88bcb15ba0af45df4e95a79e1b5474a490d921a1b5278cc0bf017a19d642d93bc812f025c33a4f09890a122451944b5acbe12d2782c10308252cde4e0809f000d25a64b48b3695e70f941f385f52b71101e29b83e6880710dca5b401f803e100c203496992d22bca781caa3152e299452a8a99038a2a6a780c45d07d6006c06d8ced267501fe74586ab00fe285a77ec1b32c7d1466292851898ff2a0c69782b318fd09de1ff82769df311540684ef589b24edc5394ef387a21b7274bcbb306ea2fba73fd33b1cfe25b606d83ea814f1e5c4b680a694232884509836714210d561aa8e969de32cec2d544fb8cc613ea64fc2391de11fae3f5935e827b04f464f4ef1845a41f417d90a29ddb0fbc8774095811e0252741c65b1d0609a2774c28326ce1e324e2c9c514f53b9607290bb085a42fa073d1eb04a2213c0738e8b086a02dc50d85750cb217bc0d98a0b050e09f4510835d1426246c50849f5943627d4510867714213b8e50988c9143535565098a1b1ef6288264fc0db2de128265048c9f13f906266aa81889dbf164450e401fa4b2007c85d4edd85ea486a52fc489090a286a073c69114be039c50b4edb8832009a73bcbd117ae2b7c33b8b9e922308ac9e840e79db6244407390bb1cee424a488d071225200bc48891189db7431c07391329db3026406849118c2244cc48891289d9f18143f64a5f94be49bc92991e91cee44ba6a9d5112bd2354a764c5050b693b1e17982fd23113b162638b1c9d7b2e6c1b68bb89d6f1c543bf9510970302fc05e813687db0fb4060478d8f1a2e02758c3d3099d360e3418d829d5708b411c909697032e0450a4b8b976e0acc5c54e9b8d0623c26aad0bb045e479a5b6cc47174e0cc45e44b459aaa1172528cbed06622eca057ca5116d902a605480af015a280a054cb4501522a5a5e3ca15174e0b2c5e34e978cc61d2a5cacb9506462eb274ac46b0c3626d2623c32f066634f260bcc47066a305a376c6ed27a515a62b480d09d1f11ac06d943c9d174e6498b4e89923e0c7211ac68d04693a1e5dd8e85942a) (ReplayFast.packedGroup 6 0x8416f826e96cb0d8c5d24b618e761ce468a4ac98f2a1d4a480d24b2486491c89391e50c222402016c6050059278e6b685851a91164e4f1859315d1128e86b822f23d90136251804d16962d942c28b60927324e45638c9f153924e65648938993f161456746378c1218da0e2c1c5085a327a21cc1eb087118a607a86290991164e2c98bee959316442bc8ac89a0b341486a4d53924e09ca6a8c219124d344e1478d509a0b039489f4cd791ce30724f5c3932bd20d5c0e880b2885327ac2144c118132362a589c36f1a251aae35591a484f709ec9c5402d805e00b2251c4a319ad1afe4548d52824b0494608465f8d122c4a1ecc6570d7d0dee2d38ec486e3144436f42998cbe0a62006c39300190da61d283d884f70a1413d41738bea05ca016c611005909de017827682ff3a0c0c0817f221104961b8836906f6341208ec125023a009a1d6c3ad1be5135e0d4816502d6135a741d193249205f48934e7f982a54846194e339c6608d272fcf39013d0a6614c965e9c9b219476c8cec9c6b0cdc7af4e058422330237bc5f70dee5aa20edc207010e076a327c7770c9d37de0558b068403080490c4ded820e0b8266bd6d719ad2e1e72f8d4a8b0f5afc59345218b0e148459a45718bee15c45c346ad8d5a450a2abc5571ab5375699d84670d120faa6d8caa31a9e0b2c6f64a6994d213ac26e91ce925724ac1c24d7197b20a7c4ab80c097070b2cb864b2daa061b22405c46919762e0a305c9050c164cea2c3c5870b3a35c2290c5851659122e405848a875b14841d64d9d87861b22569ce0515a62fca6beca6925ee13948e84a69a3aa4be426f92fc9167084c45945498a9229a25cacb95067d35ce2f087ac95574a3495183f1250911c6243847109122aaa2b4c5270a4a15a2150c29d05420a0c2a74d55920a11aa696c39305c134ae12e8c068c3f187c79246c982aa1b225e3d25118e2535c09f4b1996f6555255bd2b925e60fc496846c9850e1b224aec3f121651b4665e86cf149d1b263648731195e1b265e386c9156e257439e86d10a6e56acad28e612e5639fc1f246d18a7e32f436f90ff0da22c5e58b8b1907f60ff4882495d956e25741584cbf8da6293e65f8a4e92bb0cf436485d912ba0a24695495d8d9217645e38ab7051209f4120853f029e38745ba894113b232f487f86d112ba393494490d923de2c2c9054d2b829e06b255bc6c9156e2f1c695873c956f53dc5e386c91aaa34b41418e67094e535c55b8c229aab096ca7b4d2d8bfe0094695c5391a37422c06c80dd07cd2d8e4429449180d2ade29c94368d932f1c25686c90e5223a468d833d0d9334ac2568ab7178e0ac413e88e904e2090465e880b0cd23984acb8b170d9e1b4436482fd2c3e04845b14ab7978e09f455b4d2b978e09f455b84ad059223a268dc80b162e0bf49b88d01a36a474c1ff908899d3440411791f8956f504c2558b7b0e7911d623a8ab708ee37da66bcde90b0e38ba657cb050cd1327e07290ce8a4305fc0c0910e81771ba409685210b9602ea632ca5b1599301e36d829a96c7474c8da918522f647243088605051e301a534ca6915692d0e118823d214529a65678581158d122e5a18db1091e122c546436d96c60db252dcacf14b620145344c639a2e20146f44c5f95ce02ac50f4c5d8da62f2a62dc5d90d0d26ce98383031366049a5e3cc75058e0904477866894db569470e853d0db11bee53680e50df524be49792888593317450442c7978e0b2454782c714dd308ea0993752679306e5418d89059634ba466d38301ca233260bc0db0451303605e80bf004d2f8694e9284972f4a4c89f842d25092b965728d0096430d8c63242b5856a2c825cac91f063d2e0e233846501b62ab2164c2c9058a34ea5bdd41326de22146b9829a96eb03f42ff83590d0d2da627492888a9f07440e481a482070a74442829b0f0e1e0436d81030a9d2d3e36d829e96670264ae64b23a7261b6258dcb6916652c668728401259d17fe58c8b230bfd0db65a7836d16352dbe482846c96c70df41b58d1a920b035c482406180c211aa5a1c80b2636362258bd2ff258a0ffc87c42e9820e0ba218fc31f067d2c4e1ef86f893db133c9db89ed2b0d2c462f78ef895bb16d4ae28a37829e5272518d239085a4492497c92f228506660cc818f01a11afe35f8fe688534aec214914e945b34cc6ce82cb150d1b063609510944b0b842e182e3020e116cb554a1183ca220a4ecd0d5250a0ffc95149d793ae166c2cc8bd693af2ba42cb8ade92bb257494349c58b2e16645a14997885e10dc93f497fa02235841b18d2292fb0d8c69548e59c6a0dd41b18d2c86b357a4472835906ae1afc60d4911a59645c421692f28b17162c5b1490782d615b23ffc9971aed1e2e5c18c628d57442c21691a88c9f1dfc3c3878b073518f64eb82e48467196422a8cae843704849de4197843604cc20893bc825322949de40a9832e211a03fc07f0152094409486810d06274434c8232825301fc094825101521e9c333896b0a823bcc9b895668b5f3c6448342338e7a1e32094c07f04a207fa073d41716224acc1fc92ce80ff01fc05487a71c56190431d81290d2e23540738541172a0a241439371120e08ca2b9c3b51419039e35583d101cd08ce39285430a8214ecab384bf0992517c2d740e7a6e2327a03fc0a90f4e)) (q (ReplayFast.packedGroup 6 0xf9c3a489c11b8e50ea0fec2630c7e06940fe81d70a761504269854302d20e4c0f78a5906be025c14b85ad277a0f1c06f89f3069e27820fec53b0a820e4c0f784fd12f106962a1863f04c615040b4839303de28c40fe87f30d761c74097827b03520694b15873d13c109ee1c981690e3a217c13d85ab0e92001c45484fd13cd09ee0b481a728b21cf447d827b0f6528c631f82630a8214ec0b4839303de075c51881a728b224a442383e7006e1b5439e87290d0e23ea518c5430a8216ac59980068c7f07bc1bf90630a8205a40d485430b560234af442638a8214ec2a1816903de1cac38d863f06fe418c9ec81a91de202fc2d584d310b657a400393570a1a098c23093628c7f0e4c38d867d097e1c9c31f8b768f7701fc51a434f8a864c4c29d83932be2055468188a30cfa0bb417d8e6f0f760d3c28e49e18cfa1d3c687871b13c118966b1862493c31e9c4a749878e2e07820f3c1e713c10d56331940d09920d5415343118eee0c4405448c7a936231a43dc5030cde13f432a86d710630d4c28e47fd8d6e156c56147f5950e36042468d9a80c350dca8580608f7f540c47f42a185020a823d7c69d0346099c473864684d309f413446659a2232f230bc245129913de27b93b884d719249f2807e847f0a0c338412780a60fcca1240b580ba273a000c127050e185cb12922f10f6487c01987af00022d040ff9481048a42dc102919123c600540d9867d01ca33ec3e187cd016a562404591fd247219944c3826a80031ebcb12922f10f6487c92094a7216e08fc1ff81b510621f1c00047af8142589491795811461049e093922710f6487c17b94812321049e09386179e364492287cb7b18d9049e09390b7244e21ec90f814d18f1049e138922710f6487c13e91fd01ca08e40448d2d03f60b348f1824524822c0c0938053246e0e8ea1b934b1631049e044802b284a1efc3e187c70f9a20c40588177030205ec91f91910a1e48bc1d188cf0f5e13640778126859b0e6411c80510c2e0a3c16687f50ff934b643d921f26e231e617b9190960309149fd943c90f7540c0aa90b718f2490411e8f1b224a00ac07281b3245e0ffc3028a150482478c5148b0110f531e678d912502aa42dc072824d03fe4e3491786c90d3e48f41fe931896070ffc5814b81849a080a5a1c55926e92c0ea81922e96031a443644aff8a820f1a57ec09d0fe52bee1be837515b52be61cd8910841f039c1158af71976083c5bd4af79686406257ac777063d2bc69be941295df00d4019911495db3b1c92691a2863b2e04990831c94d7186c53543db82320f6a575c1d31b5129a654b84931b9d23fe1268ec482cb07440b288fe93ef005c00e921112110a8e151933c92ab16f42dd8dd68ea714fc1e14235a67a08d43468955286d10769b2841d034d1bc6a6b84aa8c1b06cc61041418282071a0b8c08300ba081c04382d9004e24140b887f2833f2c0c0cf8afd0a72067c57e860d0a862c02306caf915e25ccc4fb419f8b9231e44fb819f15d60acc578419f95e218344fb81eb1606160c44f8823112a22f444b88791db22bfc1cb8b03033e24fc580419f94d22bb458187970b921d4c3788af915ea16442398aef0a82067a3a9c33d0f4e2c0c33e80f505221cd436385411a5a1d4a306c9f70cfa2bc43068b0106761bcc53482b3297a2baa306caf113ee07ac5818583113e208c49f419f95ee24740cf84af0c1a2bea76cc9f705962bc2696cd2d15ed31e657e8af5091a27da30ac6c90ce1015e30a80568eb31e643ac42df8cb6008463c950511320b7a767c6cd27be5752762c245049e01fa75bd4030c85362668d933c8b9b1c942e6422984fa4df2030d55500c208a26bfcd891506120c6bf45738ae61e32750c017003a021206fc05901bd35f63ca879f1a9d320e29186f896132c2450082b3164d2fe664582b315251e463c88c828ae715cc50c43e1a67a11b40e881c903ae2fe41f04a69836629a256bc1d11a0d197e1c7838b198d161e32f84c88a4314842c346c5950a298c5378a930d8a2a0a534d40715ad128e251823d046242523f8d0d925120ffc95342cd9d420a3c16687f08f6729a46be45278a4e25e21aac26106aa03d21d2cc1527f230c212bc3a500a61eca02bc28f00ae095a0fac3a5051e015c0fa4639a5aa18e2731c7251cc53aae39285c68f931dd43e449118b8a0faa1c6c9112df20e32751d3fb07cd3a5600b8a569ceb45f48fb84e323e933de67b934a9cab30c46058af523f63052696d6671a5937f6419840c98c313a46304d2d989e166c57e49df840e021c7af93cf07511b0e6608e2b0a89193e361934a8a5f193c29749499a36308a2b3c251286e0092151d437054608d4b74410d821a02742b389488e8b14343a281a903a6277a3a2c1910d760b8a136d4e3274e09b43a2856a930b059c91189851a15341e0eb8111120933a62d381ac980b4d5c1888b3a9397272c73a4ae199d208f4118909e8f1306cc60245f38f4e378a2e5c21129ad152ea2785cb0a95162e6838ae11a86162c68340a99a5a1e2201fc0c5007e02a22b6c5f30ad937cea0a899f0539378e72a86a48dff1bfc4204d8b9b1655d260bcc1708d910a62148de29b175cd46b34d158b7216f42df8dfc993f354c5c841bb8376364a63dc2af18f5077e0ef8228974b49b492984db24d52d961ba8b6485bf) (q (ReplayFast.packedGroup 6 0x378c42787ab050e540c1448a0d00fe109c51b8b2e83ef535c313950a83eb11447bf40ef9e3622a447680ef0d9207d484781b3237a445407281f7049a54948ef41f7915223b407786c903fd03be0fa908f234608e407781f704ae0b3414391b107322ea212bc1ff03ee03bc45482450ce645fc33e81b304a6143a0fbc8d711da46f4454842d0e3d03be0fa908f234608e447691bd005e06cc8ef83ff11f60a2413e9115230e03940fb808916161a4c45b917f085a10dc8e691dd1c82471c029863304ae364428b80ef0966136471c91d891f7477c0fa908f234608e40d988ed237a22a478d911501ca23ec45bc3ff0c0a22da47dc42d0cda19648e648ed91520f0c47691d50a7e122a476c3c31152251a349c8a923aa10043498a8e916f40c400488b6915322a411581f5211e08bc11e823922fe477c8d1861d2bb922a645488d79e364452454c8a903ea423c34880e511ae45fc02888ed0f7e477c13e86111a26461a476c8d703ea423c07288a904fa45fc8c393671261235e0fa908f01ca22a446b8a1504fa540c34d91bd07e6471a46bc1f5211e039445487bf23be07d484782872a0609048d891bd23460e641ff8a6e915307d484788a923be06cc07296252a4a46f2454c7bf0d3e47540d980e914151ece31e8aa28f13181411e95bf266e3e9237ac4511c7e2be20fac03b0e0e477c0fa94a70dea013c8bf803d237a0fc48e3815500be468c0a8827d050e0a248c393672362144c88a828f073228246fb83ce8deb07d438391df0f120fec37a4789807607d43c4824b23aa1ecc38391df009e22a48d1808122fe3c540a28151007a46f41f891c720aa116451d80d1060a1c5c6f680008f671c1c8ef84ab0a7257c43d948a9a9ae12ac29c8d1b0f67471c1f8950f23791e260fa870723be49448e383f10de9021647680848a1f0a74b5741f5a94e1df412591a30456090c8bf828723620e6413e9187051e0a2488a80890e0e477c308803b2a0646f42878aef238e07d40778c0718d91df63c6803b009e3a8474d82c68e3f39848e646f5807a46f2376c03720911afe228959c8ce7573c8c342cd84e20a2413e8245050e44548c3917f2362039404482cc89ab19642ac8e3d2c8a008426a86a11cc119aeb2d95c108da1dfc562466183ba1e3c236463f8c7e16742c88b3c8c7f387c6da4351aade13f433783510cb22c64a098c168b0f161c1cd419d82aa1efc427819d0a0214142818b17050e09f4474863f2a2216a447289cb05fa1214680463f91d217fcaf4853f0b6106763df819d07120de428088e8833b14042d485a72ade13f43df863f109e0c84281867d162e34a40ce8361024a0d44a88419d83661cf4ab7940d11d206740ca8e4d00f611a477e8c010f121b3c78488c9183d18fe3be863e8cbb07449118dd48c7f1e3c352463d99320acc6a745798dea260a27dd07921ba10b487844d38d3e1a74a2a4467a696249c660431b83ae0c6c4cf4139827214ba18bc781163a235a09dc13b062d0eee1288b1900490a661ae82990e864c9a1afcb31170627f21add5752af6359a1a7c2df072e0a2451a42df810e081c0a69333029e01fa14cc357295a0b6c14bc60104f708645c841c38066070a0fec78f0ef21e1c34b866a834b1eaca05417183de0dfc83193d9017e216a054c0a917de16145e840a98af224da01fc1690726150c29d854102e2046408f8945120a00fc0d08ef10d7e134c4af403f8a8605c408c81690726251408f8905094a1b6c2a08047029e050c0a681ef015200fc0d28e2b00ca229404c84271df9069633887a700fe18941d440a98a8605c408c81690726251408f8905094a1b6c2a08047029e050c0a681ef06fe4ea40ed85c11c5601fc03181fd01521e04b55932706b502a61bf81690152339c0d241fd8e561cf463a41a586fe0e4c05480f509f6243a0b8c5410a8605a41c981ef02e212b425287a70d02069425e833d0e3e03744a782a506fe06a20d2c1ef072605a429d854102e2150c25684a50f4e1a040d287f301ba035c22a863f1f6a069c4a786ef0726253c3bf95c304ea134c0b482df139106962a081710a8612b40d2854302e21294256868103de0e4c0b4853b0a8207f436a846d04f6277ca0a87a70dda1c5213dc7a70c4907f6a1b84590fe612f40d2c3c300fd05c62a0853b0a8607bc31f81a504f607f40b885ab166e098e68d950a82e318fc0d282972a1605c43d38a3482e315042a181fd03de18fc0d282970b561d2429d827b000e19cca85826302d20e4c1a782991c560cec0998f5f069605c4677434f8d7209844b5846109790a661c985410a8607f40f7863f034a16ac3a4853b04f6001c31e8fc708c216b4a5393bc852f07f42a085430b56069429d816903de0e4c4da85f7286e38ac2a185410c7e09ec3a48dab0c7907f60f785430a76150431f81a504f605a41c981a7035251644fb94e303fa0a5ca1b89b51c5658a214bc92903de27dc29d950b052e4d7c1dd85f50cc219747af80610f750a5e490867083fb538c14b829926ea07f214cce4b1c921e049af8464852f0e4c4a1427b82d20e4c269827b13ee13449db8749138250ec2fb89b51b8d09ee269839314b216ac2ac835f08d207f44da80670bea597c6ea41fd88ca0a6423341a58c7e150429d854303de0694269827b03fa3bc213dc4d302d2069c4fb892909a2) (ReplayFast.packedGroup 6 0x19e216fce031fbe0b7c050834f1cae3bbc7b9824d05da3e5216fce031fbe07640bc8eb3086e10cc7ec87c51fa107660ec86392b6d0766043839703660a3c5fe81d905be0e4c144867283b30b7c70181d903960e5c7ef824d0be619da16fc39705be0d6a182c087051e0c1477582f11edd0c160438395072e0e6417b8c53060a3b9a028c24d1d4e01447564679849a3d240288f4c8cef0ac412781568c730e5c1ad85f3810e081c0ee87bf0be518460408083004d11ae0bc8087040e1e3c0ee807f0f7e1a7c928893318a211acae64051810e0e541cb822d060a28ec47f8050849b093433b405196fa2e3c1598a0e805f014401786050c220ffc31c4677872a2d52059c1d102d602ca0dcc5d90a0622b40dc8545286e1ca40b0807f1ac63c92339c36115d60db20dcc5030bb23a7429195432b8a06e422c886f0f0a570a330c203002e586a227c3f3045e58b4093c44f024d02c607280b08ca717e47ed8e9d1f9918ce4648ada8c5f34cc5df82c5150d188e1628a648be728349a280a288ef285423b8bbc880325cc04342479a0229346808401048d0c06126864685ff009407382fd1295038e18082ff0226038a2c2c1b3284e2dc22c1c099120a107a2bcc6051f490a8e06e82a28a3317dc6df43118f0e0c421edc12f07b5145e06b8b888a1f0d845ba44c39a4a4eaa21cc51904e90e461c989f086d3316c4ea434384de4a7a149c9910ffd08262fb857883c3186c5a24187891e11dc6ca40a7814e2fe40f080a78f1a31d45378c6d041239cc9cd87bf18fe34fc0538b2505261eac0c383910d4a34dc698846f105d0a4e69c821b891a581a053c209273634fc63f8a6f014e34dc0c38d39043607ac2468292814f31d469f8c7f0f1a1efc104939b1ce631b453787390b0a0d0c69883911a7207ac1b480a687231eacaf04369841226e21a1c5850e7211dc7868857117a26dc5644293a9de331a137c7bf0d490826104820b8a8634e2104cc750f8231fc69f878d0c8224943d38a6f03d612341048d370e723b7c3639590841329bc63f848d03d634fc2c1889510a216442e4820b04122c940558677087a33cc20289a08417164439a8749190e50fa104ca6f18ea1f0463f848d03d634fc2c1889310aa22542c887970b72199c3c689250f4e31b41c8898906861014a4384391a621a0420c8d2926ae26b407a933504de33cc66380870e760a3c149820b04123b7c45086531eb61aa43038368868729bc63a87c118fe12340f58d3f0b06225c43c85c90cce1e3449287a72876570425783431a5226b407a84a5198e1984291891d0f210d0e32087a70f1e1ff4ac841e183c232142618343150e150c63f837527360cc429c88c30f210d0e2a185390d1e4e6a0c3c54318da31d40c385a5068634c433d85bf27361e543e08c7f0a7e14e469987910a1e165c3738c872cd233ca0c3d39b14de31fc7368b250b3a02ac29f8d33022a061c3f088db1a4d143e2d2837f1215130e0f0853f190907860f6851727360cc42878a9306ea1b3c49f85b72bde207c410881d0f222a2c462889b117a5754543966109864e6c2e485750b2a538c4ff8a6316a620143ba81e114a5143e159850f1915145e0f687c10f1a31d4492851705660cf41488c8b0d8e15041ba8c810b1a21da28bca9306ea145c63a878d0c821f0449287a70b9231fc2f986a50bba1a0442f891706420c8c1488a530d724fca2f9c3750f4e11bc34c89170696152e1918a528a2f31d43c6864103da1cd4427846f152631fc1ba944084371f044db821b06c207846438775148d086e69c8a6f03d621dc2c88c7e83c30e549cd8c750f1a39cc3e0851714de34e44dc81eb0436152c1b08c8702d207842ee846f115e1e4437e935701ea39ac39a8a1c8437145c5378d3903d626e49cd879518ea1e3473983210266086c699858d2baa225445e91571a6e21dc1908361190e2cec9ab83150d85086e0f78a6f18da03340f5939b0f2a1e343e08121043601b4040808311d631fc24685910baa19e444a80a1117a50c4a4e90630b4e0d844e1454b94de34e40f5939b0ba634cc2a58e6b2d39152e5378d3903d64e6c3e0878d18ea330c2ee846f115e14d43c84517a73632140f6850f066255342db88210f22226caea8535150d143e159833106ea16dc2e987910a6a320225ac4211822106a259c27d294d125e57d8bb906e62ba2232d31d0c020864172417f82fe3a0c898817b233d0c2632d8281196612d2166c1ef1211095e0d98a2e848f42341fd908483ef34e424b8d3a837f46941fd91ae817755bc3448465017649440fb40bb8d124cec06b81d108ca0f7c1f1861b017617cc6f1884f0f5607eca81827d050e0a24013835d19d617fc0df8e450e1a01349519285048e0fec94b40bb8d1211941ef84690176150c5608cbd0c46189c1e58ed30a7e28ec87f944f10ea23041db8a4e81771a2423283df08d2095c31386231da60f2c63a8ac1159632f451d8665059a3354096944f017621fc43a862f101a208c44983092a5a0bcc4128a7c859b2b045658cbd147619942a542578d124cec0eb84650c36189c23485f70bea0cf4744825115fe15040a690ff04ae32fc36e8a3b064603bc08a82ed06be000401f82e284af1a24232846921fe31d430d85f70dba32fc92d8bb107f649ea0fbc6892676074423283df07c6186c31381f70562)))) (q (q (ReplayFast.packedGroup 6 0x1a043d080f512761cd4a3493b50ea90e56521846f08fa34a43408c8c8727290c1c9854312750e4eb39863c86d7325c550435d88a22bca16bc0510a460b5a182c5ff03ba0de214cc05102a20e1a117c05102a205141c3816907d9070e0288846837f2eac541416d83de144a02ac22b283e08acaf68051060a08ec8f58231037e1814117829902da02841d981b304564dc40ff86c904fa080c9e686672122005402a80892136070c3508699085a10dc84c8ae1266a33b47218629135a239c19f4305845e05b40df83b30456428411691eb2bf6128c9b881ff0d9209f4846936705fa0bc457b90b5040600540ff83b30d92199c13e86612bd21084506842d21e508be0df816d045608e48f5822f15ee57b411e830506ba005405083b30456128c028872903fe1b2413e86d929aa4e245918af5099a0f440d6836d120610a2117c23d045e0c148be822b2bda0bf4251435d8456080a182c22b26e10a660df8299047208f411791eb060a053c8be43058766044c2768e7501d62bda14cc1bf0532428411691eb029e423427684e315ee03ac87e4299837e08ec11891eb0532053c83e429989da138c57b80eb213906fe11581bf047a08bc9c691f4837f08ac0df8231271a425a0dfc22b271a438a0b6c16d045606fc11893d120d906fe0b6822b27a241ea0b6c22b27a24e5a075c6b7130103a60b682a5042a2262063c14f2c72011406395692501031e9298361018e0bac91540c7a6e21ae499280c7042e1bcc36c40c78d7258ec9b89481008a1c5c14c40878d02542c74740499af2029a014c087235600a433e8049036628ac07480eb2216420c01b92111fba2d3c77e4087805201240d98a2b010e420c063869f235e0c1461040c7836606fa043c03d234a031c01480490366308413b869f06ba46bc1f891a7037203bc74e84a50d3e11bc2ba81b3074a3bf419087091b1230d4299808684ef06cc73f41bfa07630ca014c049037e46ac13b8029235e1a7c47e84a729ae0d6a014c05106d606fc8d58277007a46940638575009218ac1f891a70bb206e402f8dc101de12b4350866715f21cd41c9919319ae1c246f38def00522a821c9c15504ef420c13b91af06d60c1606383ff20d6469213bc051037e46ac34f8caf0e361cac6dd41bf84ee0dac0df830486d701240538c1b0d060daa13bd06b018f540c8d280c7072609dc1ca86990d3e12848d7836b07fe0fc48419009234d0dae0248a83014e0a2413e910b053a03941b5439584ee031c1c98049235651bc0df81c91506029c07494b1221509de0638393009209dc8d581bf10be2a0c07480a729e6442a13bc0c707261a448d2869f094a46bc2208277234e0fc43c49083014e09f441b4277818e1294220869f235e1a448d291ad009211448d4839521060ffc0da82771b0e363441385eb0af637f21cac393094a116402f839500a200ec2b087f2872b46b4026828903590e4e06391a5235a01240d98393072a06fc8d5869f235e30c425283ff07e2420c8d384512ade30dc794857b0b2a30bc483819e837f46941fe81bf07de420c3df9251234d0e56024860c872701240d98c21018e1eac8d2945506bb1a7c25091af06ba0fc484188e3234d0dae0279082818f031c8d58305a34a01246c580a318360ff40df83ef210609248d394d720a5031e02480c7060a12b425380a306b64cf4a6b82151c150c16841830523490d761ff83f3235e469c30d845d0a6e0882182c049094e0d6ca09865b18360ffc6f891ae818f469402480c72106129c22891a707e6306a063c0490187028c1ad824329f101261829083007a469402491ad086e10ac218910b235246ac01b80930cb21afc6588d711be2469c8d783f1014d01260288305210600ec0248289018e030a024c051009246bc1829083007a469488586ab0866196473091ab0cde1a4434c86a104fa013c8c1917904620a3c1ab91a700be1bd21abcc030af101261829083007600f41278049093a373464a89331d421aac34f8d552b990c16a8183051e360d5a07bc0510d3e03da1abd1a522161aac21984370cb246ac8d688530cda3a74aa191af0d22469c2208788869f504c0534305a34a09f4144910b0d5610cc21b91ab235a3a74aa191a728260fcc05342df8102055a15ac2d908c90a9612d8b6283c31a040f08920849b162439c881d117a1d620eec25b06ae074446341d98102020c38b416d84b609941ae816d03f6009c1098c0683a71cf405341cb893e03ba0bcd6330959021e2918e9d0bb206e44a895c280a3540c78d95b502f201441c98e03010e17fc0a68aea810f07740e583951f2a053477782ed1ee6391c17d8fe480a301443158087040e0e5c128807f056105e60288179072e05540e98e6507fe029a0e9c087051e074c70181d902f20144302862b010e1b24b1b869112ea1fb473841d980a218ac0bc83971c060a94759824b1ce2039420041d386c205e41c981cb03a60e5c2ff89cb2e42029c1da948b164101460bc808707260e5c0ec82df00a2093476a842d206e56147b3828f056a58dc74880e5147e28f215ac087051e0e4c1cb8fb707325c82126c05105be02841a78e571e1e0bc47c54051849a014418282df03b2380c0bc83930396074c1cb80a708d60ed487f948b056a0d7c055836b14c101461828e5700a10c1616f80a1069e3fac72b824d060a) (ReplayFast.packedGroup 6 0x32c0df800d068200e4107805526520cfc00f403981660474065868300e61c0475080850072087c0d28055278a17dc29c853f276e1b5c10b421f81661a0c04280391d4201cc380811d16d6032c6cc8155237e14fc29c8ef5280104760068341019629dc03987010cce247c08e8ea1043e36649f28a56843f02cc3418a770cce1eac02a821d02aa327a107c6831b324f941348884823b0144a8180b314ee199c06581bf001a0d043d5868300e61c043b089cb023a0154107821f26de3424aac8024843f01443d580b30d061d840df81a500aa083c10e8d090c02550c15f411d9b324c5410193e5123e3a52006c0cb016629dc341816f04b6511c14e81d10392075c006811c842f316ca00411d81661a0c53b816f023a0b4c143844c82df188c67a411d816601cc3808b6b14ee1a0c12d829d040e06fc6be8631023a0b141838cc8823b18c41838a54801b0874006874311a9003610e816f062a0032066c70119c5032e50b8ba903d201cc4418bd680e702cc065811d014618ec03987a70d064fcc4938e2a80e7085c0398ba9142e032c08e80a3177618ec059868314ee37cc129825f04b626945cf84c906ce2f3ca2188151136150ca978bd080e7085c065811d014618ec059868314ee01cc53880cd1be62954129825f04b60ca44d28a6509920d9c54d9443101e206c41293a30a7e14ec78140cd8196047439880730146047406580b30d061bcc3938a650c761e9c1a584c91536058c538821706ce048c13093af0f320a5c2a08a9915362a5c2c084b10d4501ce10b80cb023a028c31d87a701661a0c31582c51a5e01cc06686f30696048c39384c919ea351c10f82611a824ebc398828d1a8a0a5e2998cf6851b506c41f88810ede15046a1426180a218ec3d3868306961324379941318461cc41aa421f81661e9c341834b099234bc237847d1a8210242338948819b0b1469780b3019a11bc23e8ddd1a81033616280b314ee028c34180cb023a18ec6f9825b04be26942648d470e6a094c10b80cd19ea058c0f595331126203c4e58348842f353c55182c517ad05665a68d19277e37ba065c0cb023b2f5455082c51a99032e0598a770196285c5eb80a30d06343c2378667134a1cd45d481e902b2150c2528bd12826535cae8825d0506096c5cf8367291a262c5e78bcd19d2132410f811c82b3032c5eb8a77014602cc3418d0f08de2ea43cc8a1703d2199c4d2873517762b7c1bb900117a21e8429e8bcd0786275c0288bcd17ae26bc6b786d30bb20564b6785e31351032e0518a7701962a8c0598667134a1cd43418d0f08de29c410b8a01007e29941b3832f04c207b40664261917e20842a1889b28d24e8a10bc377200203362a193a2819729dc0598667134a1cd40df88e70f4e1a0c02a8207058a085c59381e3019a511c38a9357019608746a3853b199216ec0af8d45071e0c94185421794ee02cc0df82c50cce269439a88e700aa00fc066c0511a9e1e9c05986831396033460e83d11c4d03360288cf501660a340d98321067633242e1932905aa14ec6a296c91026201c408834504a61fe4a0992751a820f3491840b386b61ecc1b580cd016614fc49d85b70a6a098454c40cd816614fc49d8a71019a124c05340cd856a1ecc3bb8a7101660a5c584853f127631bc066836b1dfa0dcc5068c6b014e07ac09081ef29de332419b82171c6a07ec03688eb2a261aec050854f059a418c1b085750b4e0e5215ac05114e202cc14b8b090a7e24ec0f5836b0f3a04845068373027e09bc23782b50a6a03d43d98d450e6a175c3738895117a1d84635942d01de0bdc3aa42b59dfa02cc29f8a0d0f6624ec1b58373027e09bc2378a7103d6199c48f94ef19910a5e1b587b3014e02cc14b853f12750a5e53884932c0d09861598c90816728343df836b1dfa0dcc3d986df0166053c13082871fc509860288a0d06e604fc15a893b0f5609bc2378efd0cce1e840f980b30dbe34243d9839306d607ec4d98289050e399c6a385812d2e334c48f944d04c20a5a15ac0a706e634243d9839306d63bf4506858d0cce2a9c53881eb092653bc43b8cc913960cdc48f944d11c2085c15a436b86e63332059c36b14e20dcc6a683931a121b7c0778115161207bc3d98a0d016624ec0f595d5112e23141db8cc9066e38d41cbc04f0d8502ce028837306d635341c98d090dbe03bc08a8b091dfa283409f87ab04de199c1e18c5b01660f4c190829719a50dae1c983731a121b7c077811516121ecc77e8a0d027e0dac198964b12761eac13783c3016701440f780ef18b60f4c2ec853912c6135c059828b137d0e4eabb8a9686e70e4c1d282b3073a0e941c982b306e6150454b4373874a1e941ad839716120dcc0f283930566283477e89250c821e9c08a833d0e6614ec3638aa3014e2a643f1860f131e2a6c5328a950d024d5a1d2c3a50a8635221d2c0a714e2124c1ad8a71072e2c245068efd124a19043d3833d0e661b1c31a863c872f0e5c5388543127618f401f80a719ea15042498d1f1a850e5e1ad8efd141a0e4c1598397073b150c54e4397924a19043d381ed15460dd419e803f0e6629942a086c70e76328454b439596c2056a1c9cc6f141a0d6c0538a4303662ff449286410f4e0e541c98321073a0e6460e863d0d8e0e5c1918c550a864fcc25286b90bb90e5e02886410f4e)) (q (ReplayFast.packedGroup 6 0x14448843e180a20f821e9c0510a4d0f460288dec879f01444c243cd80a218a21dfc0511c990eee0288568876f01441f6419980a20662119c05104650ba602882e88753014451243a580a210e21cec05116210e6e0288f04872b0144758439380a21faa1c7c0511cb50e1e0288dba84eb014413a437b80a2342a083c051020d0dce0288c92833701440cd42a980a20aa21b6c051135d0dae028839a86cf01444f2435b80a229021aac0510e390d4602889b4857f014415f434980a21d821a2c05112890d0602887f2866b01444ac432980a221ba032c05100c90c5602888aa80f7014403d406780a2019a185c0510b890c1e02884cc8607014428e42f380a2170a173c0510b810ade028857c81ff014407f42b580a212f2150c051088d0a5e02883d2852301441e8428d80a20efa13bc051075109a6028838684cf01442f4426180a2099a084c0510211075602881d4839b01440e641a380a2068a07ac05101e9034602880d084bf01444bd42318c3608c212ac0a7149e43fc65e83b50b2e5b72118c0510c86132425f42178e4a13d42e341fd9b321b5a0fcc1b317f628a415b8c28802300449f986b91c4d004619d86f3042e0cec3798011052207e2008c1f900a24fcc71581fd0e56004419d86f3046258ec46f88870daa130c25f8663053d08c602885fb0551004602882491d420b9c20989dd0021085e60e81f883fb4fcc16d8e2b03fa188432a860083fb0cec9f982db03fa084c1a587a70ce1084e713895083fb0144715861d03fa226425f41f996ee2ed451a41bf82b2000417e918d20fe0ffc8c7415985e20bcc077412b8a861112094c051097d02ce3bf812a80c310249f2400d836600340fc8c35036600345158c1503d201841908c372a9a207c46281bf18161b3c2bf4039802a008401c400d80c202cc0ac81290d0600349b38103268a036445282a0801b09040064103802a040a0eec37f03b905660748129965a0182074c00d00c203a410980b281d3018400680b301d2094c120936681d308c40308385079e1eac19081bf042e2f4c12a846f01d2056409488c918c50956059806104620f3c12a825f1a36098402d88e884c30554030425f82aa1a841fa42558f7e0032118c00d0166018410f8683048209a49b3421f8cce1a0c12d944726ce074410a86010e2a1af44e44217801a02cc19e80cd80a2249432087a70d061ccc1e888d5042a03341284213848207ec152420f80a216b20fcc061067a00320dfc00d066e01820b7c5d91555056667a8b271a9207e46a74129998a2c5466f81f919c903a655081591bcd030e02881ef0fd10186030800d0166030c12180cd89664d9a061c0510186003405980610f7e094410a82110d060334074892511aa133460e40e986a2150c25240cdaa06030c237800d016601843df82510422084c0d980cd04aa308400f936f08b2346c3d086b31ca90336061800d016601843df825104261a0c0fd8039004204bc09483cf001a07ec3df80b30d06540c12882150422084c350828711aa09f44c383bb17a5030e00680b300c21efc1288211272a3c6c061827d16f607ec14380e912de2f4a061c061016600349ca81b314560954745406180c2129c60d80c3029a09dc00680b303f64ccc08e80cd0207008469540cd80c2030c0a68c1b094e4ccc08e80b3001a09dc06688a50236040a08ed36f0c2e1cf2081d333001a07ec0598251054a3aac9d7836d020609e415540cd83f600741d382130072274445a40618186053402880c3016609dca09825d001a535c10988a52896172c08d821504be03743468047019a12b4245950b08d201844a2853b0a9a2fdc2f78e8b174a2a5a066c05129ae084ca09825d0236229406e81f303f60c0a061c277001a02cc06681f3023a129ca09825d0186055c0fd885a8187030c08ec0cd016614e468d8c1b0a8614fc059950b1b62342436f811d02de35145c396471a8105be1658deb2e66376a08eca9f14e22a840399544819b12b46d8800d0166306c245811d019a06fc6a58d430b1635249bd816f112e38144628cc9076e14ec6a641bf801a02cc1658de506ea41a46f588c9176a0c8c67040cd801a02cc5388a9d06ea41a455088c9176a033208ec48b1b6204740df8a71153a0dd48348541154104766d88d4b06ea04720dfcc1b0596352429a816f8166351468d8e532a16350208ecde51a9615046f5848b20d103361918a54814723bc5b94073892a11ec54a4039916623c2006c0a3016601cc380800d14ee00e4066827d2825033634184a528164f94065c27d053900e606580cd14ee0034039811d007103360668072823b04749d1816f274629c40f58d4f28023b3c31881be82df29c40f58535037e35143189704823b4e8c3ba80b3066a0b14551898d14021c140b7843f123650042ba893906f605ac6c180bf2861032e0598a77001a01cc3808ce3142e2f5c5d4877513b61c145cf836718ce22ec5dd40398eea29dc00680730e0202cc5b58039142e2ea45e88bd713b61c145dd8b9f09265a8201cc77501664e8c01c80cb03da0b145518a5515322634a118a0128021c145a9816f1272246a01cc7750072032e5388cc9105606fa01cc0b303da0b145518a55131a2804382816f06ce5bd4997881f04624e42006c0730e0202cc00687a127ca535a006c753016601cc380811d16d6) (q (ReplayFast.packedGroup 6 0x129c09d868303de14fc29c85e1027e05c409b854306ce07f429f8093094e04ec1e18193268a50543eb85d9027e04dc0f7841d0a860c9c120800d011a112209dc0930bb204fc09b81ef0a7e14e42f081710a8604ec0d3816903860c840aa86df03be38d40fe826883bf04dc04981ef0a7e150c36f85390bc204fc0b881df03fb0f0c62d41df8a7e28620e1c1370126176409d893503de069c0c9813f0a7e14e42f081710a864f3c1e381c283531b7c6848dbd179a374c19992648277064c049813f026e07bc29f85390bc205c42a183c90276073c0d481c389aa1b7c62d8a18835314fc1e4813b0126129c0c88169027e04dc0f785390bc205c409785430dbe316c4bf869f004a029a09dc1930126176409f813703de129c2f081a906820ad435d80d100fe04ec09881df0bea0dfc3374193826e024c2ec81ef03a2069c0eb81930082070a0c9c137012617640f781d1034e0a2c4ab417185420e5422d84a70d0605c209fc093026e17649d887a9032617642f085390a7e04fa0c9c0930bb204dc9d8828b0f5104fe90883831496538ca17871304e9024e09f809303de051401b82890385024e09f941f026e024c09f8671028a1354143854e827f024c2a18caf012604dc09f85a50f524ec41428670827f04bc29f813f0a7e0f0c2a180a7025e308c29f8093058e367c09b81ef1c6a22c40c9800d0a72569430a84cf14e611d493841938a8640d209fc3c30e79024e097853f027e024c0d283c303a505c642e961709a1024e09f8bdd295e04bc09b85390a8614fc0f7906b0f7e07f498a8d99099e05c40c980930cdd064e50c857313a60da20b8cd99262a2f740538585012705c49f28885017e024a09fc1370a8607bc09f87bf17ba52bc0c993151b3205c6209866f20c61d2a09fc1550a7e0f1c0a294af0aea1eac5ee812f0a72069442786a50f4204fc24889330446037c02a850d06e6288c4518971001a0e645bf413f8f561a940d28543027d04ee4ef807e825f14e42a181ef025e16942ec85db027608841a88689068614fc1e186150a7204bc2ec817103ae04dc22393bc82e314fc0f7853904420f0c09785db0b4a019c1c785d9286e04ec71981370a1a0ad41a081710f75088609785a503de073c1df8137039e07bc09785db0a7216940b4838f00be055c0098f1d0bb204ec0e881010c2904ee24f83e5051a05a49c0412f8a7207bc09d812f03a2116424f412f8a7204ec1ae85e1026e150c29f81ef0442516406881a706aa0d440d4835b025e128422b8913088609d434382a321fd088609d85e10a7205a40b5822107ca4e041464221826e073c0f7813b0bc214e40b4816b071e017c0ab84a10a7e004c9988614827714fc09d83c3044104ee29c81ef0276051402f8f252be217d432e80d104ab117c05d4221a95e04dc29c85430a7e07bc0a38221034e4ec417381d1054206ac36f8686844307bc2f28779295e14e4a1b81370a8614fc110806700c605ac1508255267638cc9118ecb0d0e43fa12ac53f0442018c29c81ef00ce05ac1508169125200740a383210bca1ddca1b81370a860f942fb89130e8a295c343831f114e09a2110c53907ce0fac2fa865d0a8614fc29c83eb122617dc1f3814703de17943ba94af026e034406e845f2e8a133c3438255035714fc266413b83de17943ba81370a7214fc0ab86d5279e04c4a068935136217d42fb8dd507a615bc9af41378a72150c29f81ef028605340a7811f09461b7c0d5818f031605a40b3818d02d623ac110943700fe04ec2f282e70eee34244e581370d5a3c0a09dd43702d21784253845707c60e6c09d95a50dfd08860a781ab031a047c475816b02d2062c0c781d1094605340a185430a7e07bc035800d05ce178426b8c7d0441135e0f78143035605ac1df42218dbe112424a822101ce0be401241ab823e046429c81ef068a241424f81aa892b1b7c6cf8c87125d06ae2a1814d094606ac2ec814f0232047c1a285db0db6029c39e8caf097e09aa173c3bf084d06ae29f8119023e0d1436d8543094606aca5786df04aa00320d5c119023e0d1436d89050946053c0a6814303de129c03f806505ce26640d541df84ee4e040ef4269802212541598992832700dc0c9826889ab020c04080c2899b350c6e882cb152d130e22c805f0185128e0908046893f019c1f344959ac2355c6ac8cf91026332a249cb270b523522008c49500220cf450c4011948a00445c282c518e5004600881b317fd00460088c57190212545228c7303d2128c65387a70c82150c4928c1d19563294363853b0926328c7fe8c9b0d0203d439a8edf191d00466398011093e329a008c495002238ac10c93f30de6190460e86b911a912fe739826e892b291424a8c9b190211f465484bf194a1e740f585d7113e208c639893f195512fe6558a45195214e4651973318e512f603393ae892b12f46528c81195231cc24a8a45219231ca25ec4a3194e128463987ab097e125425e44bf8d02467225eca4503d232a419896f5103e231438896551955128e639849f8596291224ac375195511eeadf80532bfd11ae2f1835488cb02ec7928920889b0d044ce8100888f57c479285f5017617bc222c45f0681014602884d4887f01442c3443980a22bf204bc051012d10c6028887a882701443d7440180a220c211ac05104690fd602885cc87db) (ReplayFast.packedGroup 6 0x32bc334871b0e560ada002c051005a1a7c002861b0c86070434f861b0c8616ec2de85b903b614cc70d80ed1a29076e34f85bf0b7616e47088df501db115c118400580ee0144016869f1d763afc00280ed038316f429e85371aae383c1658ab081db16fc2de86490c8608ac30e8e9f11ee09f475240059d7e1a7c31580050ee206dc0e087650b7a16e40ed85351c42369434a83f311721f540768abe83b718ac0028771036e07043b285b91b36384c1f9869511721f540768ab4805b01dc0118eaf1d76014413880431dae08ec38481ab1d7e00b432c865b1d863a943e5884d10661fec413889d119e0a3c72c8e9f04864942016c66900ee3aec76b80231d5e08ec021870903563afc02886670d321a84006896b03b63b44215802d1d85076e2dd85bd0b721764aa18e2d025e388a0d5c3f11b463d0a016c5bf08a20d7425285311bf1008e028807700861b2400686910cce06ac0e186990d3e1a840118ebb1da23b5c2158ec3005a58dc72c402d8b7e1e240168ebf1c823a7a011c691001a16fc2dc8023200a3ffc2178ff103b6055473c80e507f23fb4228835d155214c455241db83b60394b1b8e7883b716fc2dc8a8d0f422a12011c00d0c0e10dc216803320ba40cc09d8381004641444149637052e1ed47468601047a18da09dc3f107fe406c09d8e8c83871c643b184370f3506ae3648667001a014403b804303561c643cd842d00661c3c0e1855f0ab21c2c1c081db0ed2077e3df841283b70ffc0aa8772838716ec2dc937508361084a098681002a00846aa840906861eac7088ac71b5a06740cd41ab8aea1b24333832100a2010c3b585bb036e16f42dc81c30bb206ac70841c38d3e1a8434c85d90aea0c843b581b70b7a16e4252812f1c4a2f0c6b2412f86d610fc2af84c90ab604ba0d5ce2f1c362f0c29989ba825f189c09741278f42168c5524051850e010c03b80510f36049c26c85b91f8609f42ec85ab2bd2239209cc14d1cf1049e021807700a213647ff879b09ba3fe42758ef7020a3aec006842f1fe204e4730408d85f23f0a028c4e700a23b4400684e709c2414404681050ec613642169033024e04e634c86a10749049e3b1842d206604e480d86c91f66049c0a68e8c824f08e40728127027d04e6291835c80a3138426c827102721c6476685d900a2003476183b503563a943e5884d108a1fec41a889d051e3a7c2a68ebf1e8604fc76b82c31cb106ae2dd85bd0b72196c0e1413989c2136409c81ab001a10b413e8f6300a23d720e1c4ad02f236b46d286a10ab60daa0d5c75b0e1600342168b430e1d04e627084d902720a1c2fc8fd500a200342168fcc82731384276836104a604e43de870b008a04142dd800d076a10b438786590bde15642c18341151603943b9413989b216ec2de85b9001a0ed421681ab0cb2014478380450bb2550c74e8dad1b4a106409c41ab8b7a16e481785d906b212b40bc8da507b2199c350836a83530fc401180bda69e3d0a03bc28900ed02562dd85b90856167a03bc0770ce1023627384ed1e1501de03b808d0b7206cc05e84a5282630040468077017a1294a09940f0d421a7c34c85bd0b720a2c33381a92bd2025455f8cad0566359204ac36b087e13243138095014e06ac05f8139099615945b741ab963e5cec01241a98b7616e45638cb5056635b205ec077008616fc2dd85bd094202f46fd853710c102f60d981a9051601dc250959d001a1a8434f8699011a02842df81b70eca16f4af480bd0a722d4468e952b1c0102f605e85a502d61ea42b6877b0ae213dc08281db190506a603b84a1008616fc2de8c3b0a6214dc6218c390d9a310203bc0770f560a2433e826f27a101de046828900ed066e48a8bb3055e31da03bc1b30b7e16e461f94131801010e021800d033640f43729503201610dc83280771d3a40920b8c4a51c7e177c19a4077aa06402c0b88e930056014c1f9813f107a1f1c07280768337064ca81900a832710b40064191a66a114404c809d032505c60c8805f0dca00ec0b8903d0cb24cd422889ef0132064e23584a483234094b1b8fbd02e240f402785bf0b7a3d1411688f71ed609f472f4171807a402c006842d008504fe2df85bd00a60fcc1eb413b9c2a04de04c8438825f548c1f040f98e765c92049c53f0786024c0f7853f0a72178409f8171026e150c07c86df18b503e60c980930a7e14e409f80f9094204bc44890fe825f064c09b809303de14fc29c85e1027e05c407c84a1027604bc0cd8189017e176414c89cf045e064402e831d27c21e1c357419b8a8614fc19b86df18b6034a097c09303de04fc2ec8137034e219409b809303de17640c981a703a204ec09980f9094204bc99e846d0d92062426a8cee8277024c07c84a103de14fc29c85e1027e05c42ec81370a8604ec0d383cf0dbe316c19381ab0c2a112209dc193012603e425081ef0a7e14e42f0813f02e2176409781370a8602fc05e813b10b64cf40d4819b12ae1354158419b817e066c0c8837f0752341a0d4c0f90126064c05e80bf094204dc364867482774d7c2fa813a8327024c07c84a10ce104ee9af872f072503e60e18093094e04ec3418193027e17842ec812f026e14e42a1853f03de0a7c0d481330d76143407c85ed035906a625383c30d0610740b8836718b60cb419f81a908920a0c12b41c38126))))) (q (q (q (ReplayFast.packedGroup 6 0x5260a48b4a832703b403b80030b7616e40c98511034306046f041938b7616e40768e11001236b40c1c3b51bc103b6001850b01da024c03b81930a72044c00186c70ed606f40db87650b7a564c6e581af1bbe001c58981828327025403b85d9030103b604980310a7203b20c0c009006210b421b903280ef000c2858076824f16f42dc81271b4901de04a8077000505ee2ec809482930dbc0c141278b7a16e46ec83b51c1903862858002812b025409381490bf2000c3de80e10ebe144436f80030e520bac3ae414980061ef428886c70ed606f40db87650b7a16e41b08371034214ec2a18e2516be060c706412780120ecc0e1800c812b05243b48003024e1c2c04a8cd88293049c3858009076600c42dd85b90c0a05ec0e1876309d205f40a48f1282f700243028003006213e4ab1817b0e1e1f7c1f883ff0dc61dcc391805f0a461f6c1f6417b8cb238f40108e36824f00c4004800309c612ec3db882d024e0034216870f1cc205c43b488cf09e61dcc37181372b9a117c22641718a061a7434b872506cd049e00484e3097621b444583b3006216ec2dc81c30a121d8a04cc5bb0b7240cc77f864d205d025639280028013000c45681271ffe1e6c018809502e21f3c41c884901323fc432c866f050e09f47e18f57030202240588e79009e3cac00481911fd902c60d9802b016105c67ff87b70006142c27a8ef702e23fe204ac003012a1e6a0b8c4df0975049e001812702735694334972b021b195c08641278f36000c183840a821b140c18186d681ef114402f817081db16ec2de8b5d12aa02ac55e40ad8b4a05ac0f881a6813310bc78b4031800600c474c850b0e3202561b68e1c80ef0db47304031800600c476186590cde0a1c75a82f105ee3aa43168eae806300c400180770a063b4203bc0771d7610ac00640778062141c00140318e32000c01883f51dad00c60188ed100ee3afc04a8ebb09d2019a04ac8ad000501de0188ed1000601dc26f84e91d9a3aec35b852327420f1203bc0951cb200c4768800300ee22b475d407787fe01da04ac0311da216f41e38ebb09d2025449e882710d212ec76685231b95025638c83c71d7616fc2dc842b1d8638542288099013a11ac6fa40778e3216fc6c08d8f085611447614031800600c47708eba806300c42718ecd0e32000c01ac5d90d6e387436b8a590d320c0a018c719000600c475d80351d7e0fd476b806787e2014e05e84f28087195c0e640358e3206e400140319dc2000a011c5bd0b723762004c5bf0b7a2972002c52308a20f9c68a810d0bc6019a001c0052a06000c3cd8043006a01dc75d80231dee00242ec85050b7206cc62286d3189d00267ff842f1e2e212442287b7106a00247fc84dd097100263cd80311fda16fc2de80091e860f5c1ea9353200a014c3048f2b0d3e19141248e78801300c47f68009012a1e6c0188fed0c02195407b814d200a0fe473c40958b7e16f430483dd00a604e2004c1390bf61e6c1fc88532009000e01a8193000a01dc38c8b4700ee1c640218005006a008c74c800309ce3b442ec85b91dae053472c83ff0366309a001c7190b72000c76885d90a0a06cc62240038b7e16ec2de842b0006209c3d8883310d2103c20684b9001217ac76683dd00623afa001c42b0c0e16fc2dd83c1000655ac2078eb510921d444468094806b008ca8180ed000a01dc0218ec31fe23bfc056900f0e1e00d481980330bb22d1c81c817b07fe049a0bdc5bd0b720e047c88da4815b03b43878043000a01dc76195031fe2008c77f8035206616e42ec8b4720720fc46c38c27015a2a3201ac7d3104e1ec401a900f027e049e0a68e80806b139c3e9882710d212e4817803189fa3b02011d50301da001403b80430b7616e40e081d5006a00c40118ff109da06a4807812720661f4c21b81da824f15d408985d9024e194c0bd81b30b7616e46258c4519d2067a093d54308b217642dc956f281a06cc006837310cd008e0218077000a03b4a81803503aa180c0e085bd0b7206ac01184d909ca13ac7fc8fff0bb219c434c86a114b203d40d985251891008e01a808b0b7e16ec0118849082a192c3374023838200d40ea86030356008c42687cb1eae0bf4ae88fc280474df43fd8603035622340468fff0c5616fc2dc8f570ce206cc44e8023051e3cac0278e7901ca049c519408d8b7616e42178508806b07540e08ebb1d8600d442487cb26fa3a9201ac4ed006a06a475f85bb0b7a16e43db884b1d9a19c434c86a103660034011842b1da2156c07a830b0a5a02341f241d5838207545a38ed683ab07f40ea8b472071076e0ed882c83fb13b45a3900483ab0754303805083ab075480241db82fa1ac20eac69f10a65a4432b8b0503aa41620e0c7190e1e1e6c30381ab89da0142076c0052b0102362508c48804716fc2dd85b9187a12846254005aa06001402180230eba0be414385f880a310b478b88431e5900160118043000a0234143800d085a01447d382f91f9901460d5808d000a010c0288287001a10b421b803301da008c0e081db1fc206a43298fc883833ee40d481c083b70be402141ab811a00140218051001a10b421b80ed004641747d9903304761c2432c81ab203611440ed8cd70cd1076e2df85bd0b7237fc6fc85311c11070674e8fa0811b0a1c0218023011a3e6a076c69f005b) (ReplayFast.packedGroup 6 0x465201bc041233600dc34f8048806f468401b80499e364424006842d009100de78d9109006e4204020919b00ae1a4400680e5047a10b44b391971d3a466202bd50300ae44248cf9195086e003202bd40f232a467c020919b006e4204006842b23321afcace919708820fcc02b91a10d3e08fc1a74057806e42043c48691051219c2020c0412a064652024ce61233101060249109001a0104212919905124122024c433001900de01b867d03fe012412480570f7e573c14e81f88093003401b803d232a0214024919a810b4684006803703fe08ac01e9195010a1a4412191770112442421684372332467c72f80f72302465c1478356811300dc0184085806e19c2024c433084a44243769198806f012401e8089232a08ac64a81490d3e015c8cd800d014e10cc0428037221105263968192811302248cd803d232a06840a48249001a109405391990357040c6bc41498112466c01e81a117763a140a4847681131a7c25388fd29ae029c02bc03d232a015c3df81a123360034256969509fe10ac8cc4057807a4654928919707de466c34f864911fa0ac42a186f08093468402b8049232d015e02b805f1efe3c9492881350a72020c04481931f1a029c5bd80dd288e0a04061851f23250226928803d232a020c02b8f250a7204d47bf91a107f6466c0fa84c302a214d400683b70b6a112202bd1a100ae465c01e828904fa46548848b7b014e0fec8cd8191001a10b48cc40578bee4684027827d110a00f4b7d80a6809306cc144804f04fa44248bb80552302022402b803d0ca246548cc83f1026e01220d4c5f504f506868ca83fb07de468424e9196832712b4245919a821b04341fe8eec8307330410c84668303040449080bb12d905ee0cd82ad143505c6b2f82b48293150c324853903e651bc98a893308ca390c209413f8b222fa209dcbcb06ea2e9a093c2d91819016602c846c822f03d4264837a82270b54000410da58a4acc1fb90e481670e0c0598e4a820b1efc07dc7251b321b62076cb8313f103ae5c582c518f503869e493c712ae1352001c0030fc9026600188a0812b07bc0d3893503a213549e740918d0609ba047c11f01850236032822680cf1fd4534848510c5014e34186f718b201fa028c3c500fd010e0218db5167a166c6cd40438b1e27a46d0403589ea0962019c50b06d900c60028fb480471efc321400b888a02ea004c0050011000e78d8002801300dc42d973b0126130c2524007ab56234432180430c01001604780910681000e04a80230bb2001401a8095006200242dd85b9000610dc005800702fa1684446882d127a064427f9020800f025401a800703223bea005c031001210dc01a8007012a026400584ff1e21002e0188009086e00cc2df85bb0b7a16e40be85a11112223c44687b10fb220b478985e707ba002c08b4003800a00d4003809500123c2c02880032036019c27f905c8007025401185e1006a000c228805f193a57c420382910a621b5a028c0071e16001401a80950012000c746805101d6414425d886b106a04fc0c8901a80a33a340038f0b000a00d404a80091f66014482e83ff119e014c07d901b1c823cea028c0031d1a00241d980310b7e1c9413588ff048a190c79d861b01ca113c80d4005806a002404684e909c64144002901b00a2417432c800307e21adc33780a704fa322405ed41324e90146004808d09d2138c828805100050236003800900623c2c21b84db1e0e001477d8099011a3c42002c035000a025204cc0090c0a00c401983f1017a0ef2046c003000e002478584db1e0e014635b84d92b1500d601a8181000e02540188009000616ec2dc805120663bfc0be84e901321684446882d127a40e434f821680a300d40c080950062000c78b8849111a038402887250d3e3ada028c00900620144302800720ba023478840e1812a008c2f18031006a060478b8833104e001c004800309b203b478584db1e0e04147888605036a1f7c72e83f101c23bea082c09507ea000a076c4d9006a0254004800309d2138c82880ed07ea4172076c0950046178c01a81810012000c30281b51cfa3a341f8901b01c3148caf8845905ad00d60bd8023801216ec2dc80231b5a060c2dd85b90046384401185bb0b7216f429a8e1a8047003401a8023001200c400185b901562a341da8503156900d62dc80351696002401a85b90046000c59e83b50a062d5a011c035012a002401885b9004604140708b4b01da2cf2082c095006200242dc8a9d151a03b621b818102761a7c82e40e1806201de055800c8047008c0068181082e19a201ac0350b7616e403b866f06a61964a1d81a080ef025401a8003004612b434083070d42235436e86d90dde2104a1840358006254c0018023012a00242d381271c3a1a84183868102e204340974023894a0252003c09501da129407080ed00ee001c0c08003001257142da8193012a049c01a82ef07be19aa003c0ed0b72064c03b81a9285e345c0708dcf0226000c363876b037a06dc3b28de90292000c00386b701c203b42dc85bf1b8604149dc819302d6008a0d4c003000e1adc07093b9020a03b42df85b91b86064c2ae85b500470ca408f8904800f044c03b80ed032616e40708dcf000e16fc6e18023012a000c2da81b90cd5001e00385b91a2e000c363876b037a06dc3b289071bd2)) (q (ReplayFast.packedGroup 6 0x18c44dd870724f5035604985351aca022c1b085750b4e35dc6b6873901aa0dfc67f81630a82024c6bb80331aea26ec9d286e701de236446988c5101e0d1c17693b281ab024c047c1b31831022e0458033293a05ac0d6857503de54749ff80931ab635dc36988e51ada33fc019808f0a76155c6b284d127e612c4b0d92a0811f356c6bb86d30e7e35d436f93a511b620642aa84af07864f52045c033293a05ac0e381ef27fe06b40498177092623942a085030a0226ec1df892e80eb35dc39f8d75137633749d2863111b22314a9e85351ac901ae2a08d74809707fc33e8d290361011e0ac82f5005100ce9b8814f011601ac02594810116053412880750242011c019816103a500ce02389250066074a035c1430a76346c035408b811e050c035808b014d02c643e8323066233c2047c14d0096094403ad437026a01d2045c14d02421b7c025811f012607bc12883c30286151403a801f0e7a039c045834501fe193c012832707321b4c43e408b8232047c0498905094901d608c811f00d24dbc482808e80d70e9c208404b80ea012c0f78119023e241425e87bf0db601ac0909331049e3aac52790ff014e1b4c086407580960d12035c7bf012612b2025c06b01261efc0e881cf09aa062c0c6812102d605dc115811f031e23ac02580750a9212b415d4075a27e43540158d0500ea1f0c3e680b101162194949406b829a047c06a88eb02d605a40c5818f03a21efc0909331012623944bf806b0aee0a4c2c6897c80d725fc7558143029a185c03580230a76581468d8a4f119a3e8a095c7a519f9049e60f8a27181e299c4d140878f7e021a017c237005d048e09882de822f12240c340d5839e0352082c19315d903ee19b81a881ef00f46308be081bf205c9d540d582ce0592036c1b3180101761dd825e80b3199c78d811719ad00d64998ea102aa041402c805d01ee1504391853b01aa502c01a806d08ca037caf88341038257143dc40f781ee33640aa810500b20174036812b024e140c29a85190ad611943bf85d1174103de0aa805900ba555c218803100da070a02cc05d21da03dc07d869902aa129400a805881f703dc18391be81ef29b425640b5889614ec1f3405d80ba055407b81fd1c2e068c05a40f78bee03ec11340b58dbe14d4a1b8cd9271202d40a281511c2e555c091813f01ee0ee433441238dbe14fc25681790d420d2207dc5fb0d7209ca06ac0fb1c3a0554091820713ba055c33386df0f4e03543fb821282af19bc2008eca824738740aa80fb00aa04ac09181f4827f0b9c006412b80aa048c02b866701522e4409385030db20c1c5cc926c824f336433381450a8a4944297412380ae05140a8814d1d4200f42a0853b1e3604ac26881230d8e07c41b682e68247335c343866712ed01b649980152b99015e74380571195005600a8051aa0601fa00ac659002a108401e805103be1a74082869f029a1dfc3a08e430aca132449188df28aa29aa028c03d0cb20054210866f0d022e440a68151028a0144091845108aa1a8425083cd06824d14473816b02ea01b2091c0150cb219bc210803d172205340a8814500a21a0401d8d6a80db01544fa806d0335014634086910456020c0408289050e09f401382332bd205b41338d0f0bfe117c48089711161005600a813700a103561818cd680db01b433785c91722015406a8e7713ea2d243ce81bb00ae0cac319411b85220b3a075cedb0c1503666ae80d917da03ac0498ae681d7287c0d98b7917ea2f54984868301d603645f6853f039503aea23829f027e2e8a06cc1ff01ab03ac57380d5174605745fa836f0f2e048c50f40d5a6122fd43cb80eb15ce096c5db8bf106ee287ca09941517b607240eb80d901aa12044de83210396046c0ab8bd500da06ea091cd9317a903ae0ff8d5d04422fd450f8bb717aa03ac3418223122e07bc5cc8123026610441168ba303ba049c831422d97aa16442394223976e0dd45fa4221943e12345ea42198f2e53b20e5cbe304322b9c5e480d5001a0ed462f83c30b361b7c3698115259a072c8a842199792287c06e8bdb08fa2f8c0ff8bb717ea0f0c006859701262fb4252847320062e8c62685aa842f27bc1a041fd8d162ab20fcc8590f1507d627e86d683e3285c5e88bd701522f3c0f58739143907862a58a6e83b71b7c7368d9f125d07560ea859d0b3235820eacb350b2e2ca20e6c2b906310346189829501a100ce0198c1c8347084c18141178d3e1c6c3df853b126600f431d87a7022e1c6c31d81a309921e0c09581c3884e003208bc681022e07820e0c6ef0c76266a04ec905004e4cec04e80d080e735fc0398dc508fa2a7a0decedd24b506c60d881b3185630b45148093184e37246098ad50ba616dc55741b183664d84616819f06fa304c1c48ad5037a06c461341bd8a7e03144b486df228506de48b800c81e71e54079875680b3017c02c41b58c36008a003c105000d06be54989ff151a29bc54886cf036106865488db7059634f20c9c2f905ee03ba003ce63000d05262fa8022821b0434b88413f84a623e2094c12904c2008a088ca9115262a34537898d13fd03de427856b0ade07449b58964815302a45e7813f17d5022617086c105c902167e08bef0b2e2f7a02bca5f1d09012651c8a268047008c3234041802e04441ed8717070900de02b803720d6) (q (ReplayFast.packedGroup 6 0x122c030848b08de0062017c667051223a4252802508a21a64350800d00ae1a444a0899713b216c409781b91d9213c44d38547286e1fc40148f3700aa01fc425832110e220040e289f505a20cdc0238bc105e6296c912922123c200bc857405791d23cfc03e89d880a71e84474853901e500d60aa805a8033540c00c805300b60ebc02b8055101600d4a8594131a3637749b48c690a6a4dd436f8208806b32ec01a40578032014c02d86810f4200340a78321109e015c03d806b02a60d8403784972e32418a029c1550033507ca81807100fe235431380b900a600645b6800d014e542c93a93d1016d01c602986a50f5601fc00c86670bee394403880b919764ca434d8197054e0b6c14080758bfe23a2038c07101b22e9c5e28aa7179501c61448287004204446238e8a80a701fc3418cb9006b02e405340199cd2150c00c8d0f183a1ae4456803500a501be5b28ebc80d701d40ff8441064201ac5f78bb3143605ec0f480dd288e01e2035c07503fe0c849fc8a13177207aca1f873b173601bc0f7906306fe0284035406f8f2e01d450981eb0baa225442880c9287e1cdc79a892d15b602bc6c981bb014a1f7421e80f100e201bc106407b83fe029c5e58ba7178a0374a238b9d122d016e02d80618f7e07fc398828700c1016e07c80ff10be003402d80a70d0649d4204950300960a24143827d084e10a427d8add053a08f429a82411ad1016ea81805b01f2003405c83e515e655bc03d8289084d01ee02d80f901724dbc02a8d1b0796053c123807b0f4e03fc2a2885f064215d4281819d162e05ec06c8613112621547cc82fd26a1016e07c80ff10be213c006853500b602e429180852b86571459982b4810b051c0a9884f15b201f458e8f1b05cd01ee0a980f901fe217c00686a5281619fc05489d126de540c1f2807b097e015429a80850ae62caa054c6a50cfa0034a8180a881ff1eac0d294550d4a029c83585392dd202e207cc14f094a024c29c853f0a860f0c00680f907120de407981b081f30db434c86a10cce0a1c1e19543001a03e40798d9f014e4a24952926708564a5207cc5ff1412143c07e890b05060e5437d40f3aa862764012819107ce265ca36894081df3c6c143949c81db0744a3f40e381c6257485a40e387e60ffc91a40d598ba2efa068c79f0662527a065d50b146a560449040b98172032a05fc0bf06bd032ea53873c817f03b458640b9801a02a6054873d009e3c6c0a6827d0d920a1c4518971073202e409c81928173053421381ad026e33b46bc835f2bd20eb424489fa81531cf40278f1b1cd22e84a0f814d04fa0a1c4b880a9272617fc0e3854f09a902a639e963711460a1c4b8814d0325028e0aa81d280c3018438380a306021eac13081b50d3e134c83580930a7e16cc3a487210abe17fc80f82bb0556076c541406182921efc34f80611729028e39887bf01462c045c080171b320c0430c833f14ae04cc0a4869f0c36221c9e8938d10761a740a98c05096a4ffc4d3813e81471a7c34180a30f7e018406540a38f7e07fa04cc7810eea0d9a047d4bb04ba028a046cb970019018634b806081170414100407d961e32dc0fc407580ea01f4049808480fb01f42c8808b1766286c0f4808f0ece0232047c54100fa022c2c8808f1d2e2ecc3cc838b143607a406c8a51117e206c04c86e70a6a2f9a047c76d011601f42c88bb3143607a4046c54111ea0362045c09300e901f603a809300ea02a45108bef091a381c5f98bef1772288401985f1061e0d841598b8d0d0623240ff832117b202fc13f86751d422d3a03ac07513ae2b8c2ce8be480eb14fc2c9406b977200040f5848d0432225c44a8873118a214403a940f174e2ee4000859101260c840358bad209a0ed468f86d309de10ec9668b9b095e10144af406b80d6000203ac093000200cc5dc8321293a06b4ae2806b8a8214d406c96a7175d01961908021806616ba000cf1b012635dc0458001007e0e0c143808a8003024c0458d75036630641bf8cff100a333c00081ef00663d7c049806b072d0006049806b1ab6022c1b0803303de35dc3698001034e4ec40b48d6d052603e467f802100ea0cec6ba80b911b620642aa84af07861a1a010cd7706421b7c19d8021199d0006049806b011607bc0ca80010dbe358c8ba833b067a2ecc0468054804303bc6b64001812635dc0458001067a0cdc6ba8ccf100a33fc1bf808e8003024c0358d5b1aee1b4c04581950aea0c841b081ef176603546a48001067604cc6ba802100fa019467f873b0172236446287110c6234e2032c06506fe270404b80d12b9501f66ba832106c20c7c37083a08043022c010837f03fd008606a800105a6024c19d8d75011606542ba806b1ab635dc369832106c207bc67f873b0172236440180e28003024c0358d5b1aee1b4c04581ef199e0cfc01f8cff05aa000417083d105c61a1401085fb00fa107c230820e81ab024c03585aa80eb333c1a6811280d7024c2f88d6d01aa022c1b08d771a7201ac667833b066e2ecc0ff837f00ea33fa035c093011603546bb85f11ada1ce41908361006607bc0358cff007e05a46ba89bb034e1ba42ba80f280d7024c402806a80eb278c03a40ef8a76204c6b240d581aa140c01981ef034e0254a0f93ce81ab00cc0f7809301aa069c04a93cf0a822ecc6ba8d390666) (ReplayFast.packedGroup 6 0x534c03c406180c2019c03b82cb03d2057c6dc87990e7235bc2a08a2c80f314ec6d340618596029c3a794b91b2a0dfc3828c4d04ca1d1c2118daf001a129c030965680ef0684053874f04b60b1c16581e9002252ec66d8cd11b71014e19b82c680072024001404b99e60b2c6864039807206cc60980a70f7e012c0d88dc908de0044b56821118120c8c2a18a488073029c34187bf00ee1e8493a8011019a42ac4588053001a00e404981fb0a7e0e1406083c5092901de0538011019a42ac4588053001a01e403b899480a70034053821f28ea1a841bf805280f3217ca5c8071091a265203bc8b1190e01e40db807719e501e64648d3e80ef331c4028d3c80eb004433382a71aa23a22038ca531522298c4028a9280df0e142ff802880db01b411c823b21ed01b6860823d24dd01ae035801124a60a1c94082f905ee4b1406391b480d707fc035824321ba01b4008925303663c6c8a480e5144e0e641c4928080db004403581ff0cfa19c4694803303de494c0ff81b304863c6c86e8f5f229203943e8406b83fe01ac0ff80112d5901ae3df824f2b9e43748f8867d241e0a74147938b03661c0c8a440638bfe0a94164405b80660252015c435089219646f8805b006e00ac201896080b7112432c8669006e016c224843500fe1a643508e41014e196410a927518461804a098517052e09f4136405b889210d40ff82c70d3209f405e80a6806f112402d8449086a1144031802d006e01ac23c843715664982035c063086a112422a845300d61d3c23f80a680d7112432c8435026e108403184ad1cce05340bf8067967e27fc1658b2480c711240278014806f016c22a845324ae12b42f185e1026e19c432c8421283e44a40a68037015a05f405f81ab215652e410a82e9023606f202dc1372b9900ae2248435225242ec0158e6100fe1a6472080e5003e016c93a80a680b742ec92c844108a2493c00f823d08f5015e12d89c0804f009c04b8c06809334ec2418a6e808f07a40f28a06805f2b6c15789fc803b0c6c14f401b8c3a1efc7284017a60e048a009c033277900460088049002600bc32d809b02e1004e008804909fa55bc02b94811e3608141a98887002e004c350801b01ea06b418880b28037015c00986a108de0124102801706a6011c01787bf062a0c4400d87a1064206cc35a806d024a2324093401baa86004e024962500ae3c6c009956f008e1efc00d83e9003900be0248af1005d0126144804700260044019828703f605b200dc0110036534413180dd02d20ca200dc05700365204102801700ae011c3df884f002213f433786590202153c19b89e68037196c04f965f0201004e009801b0409007605c804a8037006c00880570cce007402b8047067a016c73980db01da0ad200ec01100ae011c00d806904fa01bc00e82870112243c031934500260f1433387bf06420cf40498033146e016c00680a7035a488c09e85752712060423781bf12820714632812b1192173c53f86cb1501006e00e801b0c22011a01ac4a5097d00be01a80568023053c023833d005e004402b8049008e0c840748067097e1eac029815500d612242428a7b159e28145088acc80d701240088057008e0c840748067097e014c0ce87ab0f7e213ca8180b915b2013403584c5098e235402d83e303f603aa035d4e32bb601d2033c057008e1efc9ca8d29075e14cc05396e900bb540c05c40538f7e39b40538091272a06943c981af0c7e014c1d5805d1a7a34e410d8d3e80bb0e7c410889b00ba12342ea405d9b6a24646d94053964a2cf424693f8805f015c35080490d320d240088047066e014c29f84a52a06145415f81550a6a054c9aa88d500ba029c02b86990d42012402387bf04fa0a1c01789eb0bfd017610a94d680a741ac023801100ae012433387bf02aa14fc29a814702a6550c278839d1b12269c49580a70bfe00ba008c05700ce0db40088f3f008e015c34c86a107861efc343815502a6017407c80dd08b201ac0534011808e0cf4006832100a600446d08b391a66367c35340539576280c53a8ab92e121a9a008c06700ae1a8402480fd001a0f0c02387bf00e201f40ea82b30022087c1c2824b00a501c603380570d42012407e800d008e0c8403c8077014202ac042807b01a20044353807081432d6c594855303d2118a042c2b300f70c846b083371a4e332c46c86e92ce901e602b8049001a011c5ac8d5f1c32078c055879911ba0acc690821f002101de02b8049001a011c3678d6116b602ac15980d1002201c60ae821f1a45019e02480570786011c3df833d0dbe055402d87a10b6a019c34385450a46542c051406780fa16d403380fd050e4a5a024c1552c4a015c023824104524d9c038805706f20e2406280470f7e0c840d980a700da067c4a08077009101c6023824100ae0e2411493672c4a0de43df800d00a6029a037c337008d01ae3a680e7129613b4275946701ce27344a54061822e01ca02bcb2d0ce1011e03080570a7e011a02bc0571b390186338805780c207fc00c941f008e128407c4047808e2cb40ff405580be0fb2023c1ff02aa015c038804700aa053c252950304fa0a1c10194130d36004c11280a727fa0bfc2fb833b0db1011e038814f094a05e4023832105120a1c006807b00d6125c03781410a9e1432038c01900af0184803404783fe)))) (q (q (ReplayFast.packedGroup 6 0x3cfc03e836d006e25ac01a4043802a006432c8455005e010cac0401f8cb219bc00c80152a0600bc22a86590d3e00240088001003e010e0fd8081042d00bea0f8019002a1a7c004950300020034008801f03fe128424d828704fa1f9c0128065282605ec1cc8ae5015e00dc11c823b1d924f740178b06802b00640048011124200e4043801480730004004805c803b0e3400e83f1156e10b48aa401d871a10dc21583f122a5006600c94a700320024008800103fe1efc00e8f1b2a061f9c0d9954300b6067c01b817d2902252a01bc4b72d9a0ffca33401d801207fc3df896e803300643338009002209f4a81807f006e000401c873d0f7e1a5c34e81290c3a037c71d877f124e007201cc28700ca540c004869f004a0e64aa182892a0600243f38287004a09f42ff95e90a42282407284b6806f540c00c8009002200dca5a8000806f0044004869f003e000200cc011007a006414480392a8600dc00640398d321a8402780430022199c5c884a5007a01240258297029a550c29f80388097199c34f8011094a0a1c0278b910d321a84021809304fa002446a8ba10df21dfc1c885ff029a550c29f806f13da03dc1934049852246fa021c009002207040298058806b22c4019c01101f6327a00cc03d0012000405c87bf283d0026008800900324dbca81803300fe14ac291905300be507c0a68c711efe00ec143828902da14e42e880b502a216d401a84a50f9204fa00cc01100124dbc02888e3001300640278019283e017c34080430d42064422c84a1001200f40228083028a0d04061856303b2158402683850bfe0232022c0f50a520152021c6810032017c01d8151028a02740218f2904aa0422021c043003200ec008814d15ae00540804043803200eca0f87bf0022017c0a2868102a2027442787a1007a0534087810b020e117c6d596ad1e3603bc722813e8033004400c87bf04a2010ca4080190022010c0228627281a01a4340827d11aa2c641d1807505ba1a840a5809c80870064313940d00d21efc340801100860a1c13e88d52a062c64a5d83a300ea4c7435080490bfe321c03289c6808750dc29480430d420c52021d625003200440218627281a1efc02493bd06f1012647480008087189ca0680110bf90066340801900221a7409481b50cae0aa40e6932900a1006600880191976014200cc6810022346ca6b83df265200643508466803300640ff403f93560e0a01cc687064d00ceaf883e72afe01fa010c0b90001000e2a083c280030044000800300721df49c6807e800700040538683007207fc01087ab0126150c29f800d0c5e271401980190bb2507c33380031726309415e40338a864f92010c049000200e401085410c5e1e9c053868303fe189402b80430066012c50a8ba70fde2f1409d81e90696163439a815a8067000401c81ff014e00843d385410c4a015c7288033007d012e3d3832f064a29bc69c8cc703d616341a5873512a2056c1d895488093000401c804b1795010e00080390c5e018406a403f8086000401c862f009200fc030c6d30095015e341805385222352025cd3f058a2a4a024c5b524f100fe5d38bcb2c962f12010c0010072008409a85350c5e2db40198e6d007e285406c8bcb0ba62f12019c0010072507c0094021800200e45b680010072507c000803903fe029c6b4803f0066008436a8279282900fe08882c52d4634f2001c21d1aa5000600081a10096014c6638a6f000634e40fb81eb29de34fa001c04b0002014c4588a6f0126019c4dc8d3f00c2000c008853f145a1b7c2cd96968007123c0064001809600fc6798a6f0006024c0008d3f03ee07ac39d800d2a925102001c04b007e33cc038820700a6331c32f8a6f014e019c0f1815d00920b540014049809629bc033803f19e6094c02b8d3e8007504c29d8d311a6a033c375812d00060c3201fc04b014e1d3ca5c8d31009200fc2a08067145a34fc3698635041501c602580a729ae34c402482c70e9e07ec1528cf30a8634e469f85411a3e28b2030c04b1a75015e47c800c80971d3c16380a700c2012c03c807104b60ce452981e115260dd4aa6881f104220243f0803f0a8214ec0338a2d15124dfca698a8b05a6015a038c04b00f22a3c03082c7014e298c1b180710672294c0f087a3103e2024b64853b151101c60258a6304a601c4529807700f307b40f28a8d012627fa03bc04b00ee2a4a038c0a700c22ed4163404b80c20b1c05381e905960214025807104a62ed466d8db900ef0b5419183631af65532038c08500960b2c0f48061058e029c19c8cdb1b72551c03c40618e9e0b1c053807100f6084403b825b00c20a6c14e836103a251ca03bc0a7058e01ec1088071059606846dc80771c9e5ccc6d3407783420cc403881e9059636e4367804b06c61cec26085752dea206c407874f014e0b1c03d82110206172c169930d00ee4d6cb288b3f1b5e094c4838317053901ee03882cb0342336c03d8071010b0b2c03083751b7101c60d083312dbe1d3c053807115260dd404281dd00ae019c545824d2d01021600881a10e9e01c454994d51fc60dfc508806680e301c4029c2c70e9e029c02990aa80f7012c4028db880ef0b4c1b2815d2a6a20543f08185001901863a782c7059607a4053825b00ee0ce466d80611b5e015c1698db906461e641cf881f1012) (q (ReplayFast.packedGroup 5 0x7c05c4019804200240088649283e00040038d5d0032122ca81800d017201b44e3806b1a360cc41da901c8043000c010871b0e5600241c340218022006c0008009091612b4a81800d017201ac4ad83b521fe007e13e8b7a803b004400d8183286d006e002825080330024256400780120ac2001c0090562002400c80070012000a00cc53b1a360584a8540038a8614ec0018d1b09520082003c00915a6001c00c94d70a82002406986d30e0e14ec22e80010012000c253810c803300244a6400b801200b2002c03b0e0e507c040800520d6002400584ad00760534383941f01020014835800b000200240aa804f0172126400c85350a76148c3d68bc7008a026400e8a730cca013c002906b0e0e000405c80190a762f1c00d401da1fe006e259829c8033507c002906b0e0e000405c8081028a05440aa814d00760f9c1f5861f0bee02ec04e840b08be042408380410115002e00085390bb2176c05c83e707da0fac0b9800a800b0024a53814500760544027941f0102006c01388ef02aa023ca6b8019029a001416680010e0e00f4259828705360a744428b7b03a21de453c80b912d612ac031853f1b0a05bc19382fb16d1006ea0f8019007605340408005059a055405f811521fe14fc565828702fe0bec17b81e7149d0066004803b040a507c0a6803b01020014166804f00760a1c0318028800b00c4002941f02aa053401d828501c2030200ac0e3245a48a41fc90b0802719c4004c01308de002400880150cce540c00c87bf0d2e1a740038129283e1dfc03f826b010e037c30e8f1b0552237c393885f09920c6c14b853d282a0a0400e830512fe321c00d94af0332274a00ec2bb05561b1200ac0150f56006434b835302510066009846f00710056004801308de032c42f40139e36007400c86810012007c23680d70022005434f84a12a060004009941f0c2205340e480db03ae4cf42a78309050e0044b5682c1070600fc2a8401d80321a04004801f08da035c00880150d3e1284a8180010026507c308814d001a5cec00e8e7b1d72269c49585ff00de361417d892e803b006400a86810012007c23680d700221a7c25095030002004cb9d941f0c22053400686a1003a00ac01985411b2e0d24026802e8067006400a86810012007c23680d700221a7c25095030002004cb9d800d005600740a6836d00fa00beb6782fb2371004e0eb80130daa2434764807d006d007e01a8019002a5604008802f0086007c14380650cb2540c350869f0d02002401985350a8222c42b383490162039c3678b1a806b560400f801500860044017828700ca196400c950309421a8434f86810012) (ReplayFast.packedGroup 3 0x7c0048b67008e14fc29c800f11062b442448dea801f38a471886e70662003cad8401f802a0024b858a7c802b121c00640038006002400a401b8126006200ac07308e20002001c01f0005002e00a82eb0049000e0059503000a00640048011000614c4000811d017209447514003804e001400480110002000c08e801a804f1b7c0138005001200449b88251023a0002013c019002207cc00280090daa4f3c0c48355017222c45d88a2c8043150c00c401f8012129a00cc013001212b400c401d8022006c00e95548033000400c80090022122ca81800d00d60ed400f90ff0016006c28d80b8803f00840048caf2a06))) (q (ReplayFast.packedGroup 2 0xaa007c0210012566400380210026000c0048011001e000400d86650a7e024c29c81f301f6005c164802307d60a1c1e18970803714e4131400f8042003c004801124e21b4400180091cc211a2003c0092b4a56ac001800701ba23ca00ac00300123984a9d823508da074413b400f803600642a18001002a) (q (ReplayFast.packedGroup 1 0x4c00180090022003c6b985e32b56540c011800d2a76001414386692e560944a098657003a0054493800b0001003600795030bb2004c008800d0512) (ReplayFast.packedGroup 0 0xc80070042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34932 : (runProg 6 (evenMask 217) (s34932,get4 s34932 0) p34932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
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
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h82 h88 h90 h96 h100 h102 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,Z6556,(R u1 Z3 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R Z4759 u72 72) u102 102),Z7424,(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z1837,Z5323,Z1837,Z1837⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z5827 u126 126),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩⟩,⟨⟨(R u76 Z175 76),Z3733,Z6736,(R u76 Z175 76)⟩,⟨(R u118 Z1111 118),(R (R (R Z4858 u72 72) u96 96) u126 126),Z7690,(R u118 Z1111 118)⟩,⟨Z2039,(R Z5466 u100 100),Z2039,Z2039⟩,⟨(R u127 Z2840 127),Z5999,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4024 u72 72),Z6878,(R u65 Z437 65)⟩,⟨(R u26 (R Z1312 u18 18) 26),Z5086,Z7837,(R u26 (R Z1312 u18 18) 26)⟩,⟨(R u108 Z2173 108),(R Z5660 u96 96),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3071,Z6140,Z3071,Z3071⟩⟩,⟨⟨Z691,Z4500,Z7070,Z691⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5212 u100 100),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2354,(R (R Z5754 u100 100) u102 102),Z2354,Z2354⟩,⟨(R u127 Z3254 127),Z6416,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,Z6591,(R u65 Z28 65)⟩,⟨(R Z964 u81 81),(R (R Z4783 u72 72) u126 126),Z7578,(R Z964 u81 81)⟩,⟨(R Z1922 u102 102),(R (R Z5373 u100 100) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2633 113),Z5857,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3765,Z6776,Z247⟩,⟨(R Z1180 u88 88),(R (R Z4874 u72 72) u102 102),Z7722,(R Z1180 u88 88)⟩,⟨Z2064,(R Z5487 u126 126),Z2064,Z2064⟩,⟨(R u118 Z2899 118),Z6040,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u76 Z498 76),Z4172,Z6937,(R u76 Z498 76)⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨(R Z2214 u44 44),Z5691,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3108,Z6246,Z3108,Z3108⟩⟩,⟨⟨Z716,(R Z4560 u100 100),Z7115,Z716⟩,⟨Z1659,Z5254,Z1659,Z1659⟩,⟨Z2370,(R (R Z5773 u100 100) u126 126),Z2370,Z2370⟩,⟨(R u63 Z3272 63),Z6459,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3656,Z6631,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z998 82),(R (R Z4803 u72 72) u100 100),Z7631,(R u82 Z998 82)⟩,⟨Z1977,Z5395,Z1977,Z1977⟩,⟨Z2691,Z5903,Z2691,Z2691⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3858,Z6822,(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1197 24),(R Z4891 u72 72),Z7750,(R u24 Z1197 24)⟩,⟨Z2109,(R Z5508 u126 126),Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6068,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4252 u126 126),Z6989,(R u76 Z594 76)⟩,⟨Z1447,(R Z5155 u100 100),Z1447,Z1447⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5717 u96 96) u102 102),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3162 127),Z6284,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4628,Z7139,(R u15 Z739 15)⟩,⟨Z1737,(R Z5271 u100 100),Z1737,Z1737⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5791 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,Z6494,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,Z6697,(R u65 Z126 65)⟩,⟨Z1057,(R (R Z4838 u72 72) u96 96),Z7656,Z1057⟩,⟨Z2019,(R Z5442 u126 126),Z2019,Z2019⟩,⟨(R u113 Z2743 113),Z5966,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z354,Z3881,Z6844,Z354⟩,⟨(R (R Z1282 u81 81) u90 90),Z5065,Z7793,(R (R Z1282 u81 81) u90 90)⟩,⟨Z2144,(R Z5622 u102 102),Z2144,Z2144⟩,⟨Z3018,Z6106,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z631 15),(R Z4432 u100 100),Z7013,(R u15 Z631 15)⟩,⟨Z1500,Z5183,Z1500,Z1500⟩,⟨Z2330,(R (R Z5737 u96 96) u126 126),Z2330,Z2330⟩,⟨(R u63 Z3233 63),Z6323,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4696,Z7321,(R u79 Z757 79)⟩,⟨Z1809,Z5295,Z1809,Z1809⟩,⟨(R u108 Z2497 108),(R Z5807 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3456,Z6523,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z6566,(R u1 Z8 1)⟩,⟨Z934,(R (R Z4767 u72 72) u126 126),Z7441,Z934⟩,⟨Z1879,(R Z5342 u100 100),Z1879,Z1879⟩,⟨Z2594,Z5833,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z200 1),Z3742,Z6741,(R u1 Z200 1)⟩,⟨(R u118 (R u82 Z1121 82) 118),(R (R Z4862 u72 72) u100 100),Z7696,(R u118 (R u82 Z1121 82) 118)⟩,⟨Z2043,(R Z5471 u100 100),Z2043,Z2043⟩,⟨(R u127 Z2849 127),Z6007,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4040 u72 72),Z6889,(R u65 Z447 65)⟩,⟨Z1364,(R Z5093 u102 102),Z1364,Z1364⟩,⟨(R u108 Z2177 108),(R Z5665 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3086,Z6148,Z3086,Z3086⟩⟩,⟨⟨Z697,(R (R Z4513 u96 96) u100 100),Z7095,Z697⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z5219,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨Z2358,(R (R Z5758 u100 100) u102 102),Z2358,Z2358⟩,⟨(R u127 Z3258 127),Z6428,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6602,Z35⟩,⟨(R Z969 u81 81),(R (R Z4789 u72 72) u100 100),Z7588,(R Z969 u81 81)⟩,⟨Z1928,(R Z5379 u100 100),Z1928,Z1928⟩,⟨Z2645,(R Z5861 u126 126),Z2645,Z2645⟩⟩,⟨⟨Z261,Z3794,Z6784,Z261⟩,⟨(R u24 Z1185 24),(R Z4879 u72 72),Z7733,(R u24 Z1185 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5492,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u49 Z2914 49),Z6051,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z512,Z4204,Z6972,Z512⟩,⟨Z1399,(R Z5141 u96 96),Z1399,Z1399⟩,⟨(R u108 Z2223 108),Z5696,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3113 108),Z6254,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z720,(R Z4580 u100 100),Z7120,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5259 u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2387,(R Z5777 u100 100),Z2387,Z2387⟩,⟨(R u127 Z3296 127),Z6464,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3666,Z6644,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1006,(R Z4809 u72 72),Z7639,Z1006⟩,⟨Z1999,Z5404,Z1999,Z1999⟩,⟨(R (R Z2699 u100 100) u114 114),Z5915,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3862,Z6828,(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1201 24),(R (R Z4897 u72 72) u126 126),Z7758,(R u24 Z1201 24)⟩,⟨Z2121,(R (R Z5599 u96 96) u102 102),Z2121,Z2121⟩,⟨(R u26 Z2969 26),Z6076,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u76 Z602 76),Z4324,Z6994,(R u76 Z602 76)⟩,⟨Z1471,(R Z5160 u102 102),Z1471,Z1471⟩,⟨Z2300,(R (R Z5721 u96 96) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6298,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4644,Z7145,(R u79 Z744 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5275 u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2454,(R (R Z5795 u102 102) u126 126),Z2454,Z2454⟩,⟨Z3372,Z6499,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3697,Z6707,(R u65 Z130 65)⟩,⟨(R Z1071 u81 81),(R Z4845 u72 72),Z7663,(R Z1071 u81 81)⟩,⟨Z2027,Z5452,Z2027,Z2027⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),Z5978,(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u24 Z369 24),Z3886,Z6850,(R u24 Z369 24)⟩,⟨(R Z1287 u81 81),(R Z5072 u126 126),Z7800,(R Z1287 u81 81)⟩,⟨Z2154,Z5636,Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z6120,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4448,Z7019,(R u79 Z647 79)⟩,⟨(R u26 Z1505 26),(R Z5192 u126 126),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2340,(R Z5741 u96 96),Z2340,Z2340⟩,⟨(R u63 Z3238 63),Z6339,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4712,Z7336,(R u15 Z766 15)⟩,⟨(R Z1814 u100 100),Z5303,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2510 49),(R (R Z5813 u102 102) u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,Z6532,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z6572,(R u1 Z18 1)⟩,⟨Z948,(R Z4772 u72 72),Z7450,Z948⟩,⟨Z1894,(R Z5362 u126 126),Z1894,Z1894⟩,⟨(R u49 Z2598 49),Z5843,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,Z6764,(R u65 Z225 65)⟩,⟨(R u24 Z1133 24),(R (R Z4866 u72 72) u100 100),Z7705,(R u24 Z1133 24)⟩,⟨Z2047,(R Z5475 u102 102),Z2047,Z2047⟩,⟨Z2859,Z6018,Z2859,Z2859⟩⟩,⟨⟨Z455,Z4140,Z6895,Z455⟩,⟨Z1371,(R Z5101 u126 126),Z1371,Z1371⟩,⟨Z2181,(R (R Z5671 u100 100) u126 126),Z2181,Z2181⟩,⟨(R Z3095 u44 44),Z6159,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z705,(R Z4528 u96 96),Z7106,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5237 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2362,(R Z5762 u100 100),Z2362,Z2362⟩,⟨(R u127 Z3263 127),Z6447,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z6608,(R u1 Z40 1)⟩,⟨(R u24 Z977 24),(R Z4793 u72 72),Z7597,(R u24 Z977 24)⟩,⟨Z1935,(R Z5386 u102 102),Z1935,Z1935⟩,⟨Z2667,(R Z5872 u126 126),Z2667,Z2667⟩⟩,⟨⟨Z268,Z3823,Z6808,Z268⟩,⟨(R u24 Z1189 24),(R Z4883 u72 72),Z7738,(R u24 Z1189 24)⟩,⟨Z2084,Z5497,Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6056,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4216 u100 100),Z6978,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1407 26),(R Z5145 u96 96),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u108 Z2269 108),(R (R Z5709 u96 96) u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3117 108),Z6264,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4593 u102 102),Z7127,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5263 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z5783 u100 100),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3318,Z6472,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z6659,(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),(R (R Z4827 u72 72) u96 96),Z7644,(R Z1021 u88 88)⟩,⟨Z2004,Z5431,Z2004,Z2004⟩,⟨(R u49 Z2719 49),Z5939,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,Z6832,(R u15 Z315 15)⟩,⟨(R u24 Z1208 24),(R Z4901 u72 72),Z7772,(R u24 Z1208 24)⟩,⟨Z2131,(R Z5605 u96 96),Z2131,Z2131⟩,⟨(R u26 Z2981 26),Z6087,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4344,Z7000,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1481,Z5166,Z1481,Z1481⟩,⟨Z2312,(R Z5728 u96 96),Z2312,Z2312⟩,⟨Z3196,Z6306,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),Z4660,Z7154,(R u79 Z748 79)⟩,⟨Z1782,(R Z5281 u102 102),Z1782,Z1782⟩,⟨(R Z2476 u44 44),(R Z5799 u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3380,Z6506,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z154,Z3706,Z6719,Z154⟩,⟨Z1076,(R (R (R Z4850 u72 72) u96 96) u102 102),Z7672,Z1076⟩,⟨Z2031,(R Z5456 u96 96),Z2031,Z2031⟩,⟨(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),Z5986,(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3984 u72 72),Z6856,(R u1 Z411 1)⟩,⟨(R u26 Z1294 26),(R Z5077 u96 96),Z7807,(R u26 Z1294 26)⟩,⟨(R u108 Z2163 108),(R Z5652 u126 126),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),Z6127,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4464,Z7031,(R u79 Z658 79)⟩,⟨(R u26 Z1511 26),(R Z5198 u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2345,(R (R Z5746 u96 96) u126 126),Z2345,Z2345⟩,⟨(R u63 Z3244 63),Z6404,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4728 u126 126),Z7355,(R u79 Z788 79)⟩,⟨Z1821,Z5310,Z1821,Z1821⟩,⟨(R u49 Z2520 49),Z5817,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3501,Z6539,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z6580,(R u65 Z23 65)⟩,⟨Z952,(R Z4777 u72 72),Z7567,Z952⟩,⟨Z1912,(R Z5369 u96 96),Z1912,Z1912⟩,⟨(R u113 Z2622 113),(R Z5852 u126 126),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z6771,(R u65 Z233 65)⟩,⟨Z1171,(R (R Z4870 u72 72) u102 102),Z7715,Z1171⟩,⟨Z2051,(R (R Z5480 u102 102) u126 126),Z2051,Z2051⟩,⟨(R u118 Z2888 118),Z6031,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u76 Z486 76),Z4160,Z6920,(R u76 Z486 76)⟩,⟨Z1389,(R Z5127 u96 96),Z1389,Z1389⟩,⟨Z2203,(R Z5678 u102 102),Z2203,Z2203⟩,⟨(R u108 Z3100 108),Z6168,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z710,(R Z4544 u96 96),Z7110,Z710⟩,⟨(R u24 Z1617 24),Z5245,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2366,(R Z5769 u100 100),Z2366,Z2366⟩,⟨(R u63 Z3268 63),Z6454,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z6619,(R u65 Z63 65)⟩,⟨(R u24 Z987 24),(R (R Z4798 u72 72) u126 126),Z7611,(R u24 Z987 24)⟩,⟨(R Z1945 u54 54),Z5390,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2671,Z5882,Z2671,Z2671⟩⟩,⟨⟨Z272,Z3831,Z6818,Z272⟩,⟨(R u24 Z1193 24),(R Z4887 u72 72),Z7744,(R u24 Z1193 24)⟩,⟨Z2104,Z5504,Z2104,Z2104⟩,⟨(R u113 Z2947 113),Z6062,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4232,Z6983,(R u79 Z551 79)⟩,⟨Z1429,(R Z5150 u100 100),Z1429,Z1429⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5713 u96 96) u100 100),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3127 63),Z6278,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4608 u102 102),Z7133,(R u15 Z731 15)⟩,⟨Z1733,(R (R Z5267 u96 96) u126 126),Z1733,Z1733⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5787 u100 100) u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,Z6483,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,Z6671,(R u65 Z115 65)⟩,⟨Z1048,(R Z4832 u72 72),Z7649,Z1048⟩,⟨Z2010,Z5437,Z2010,Z2010⟩,⟨(R u118 (R u113 Z2732 113) 118),Z5955,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,Z6838,(R u79 Z343 79)⟩,⟨Z1273,Z5060,Z7783,Z1273⟩,⟨Z2136,(R Z5613 u100 100),Z2136,Z2136⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z6092,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨Z618,Z4360,Z7008,Z618⟩,⟨Z1495,Z5176,Z1495,Z1495⟩,⟨Z2326,(R Z5733 u96 96),Z2326,Z2326⟩,⟨(R Z3201 u54 54),Z6312,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z752 79),Z4676,Z7162,(R u79 Z752 79)⟩,⟨Z1788,Z5285,Z1788,Z1788⟩,⟨(R u108 Z2491 108),(R Z5803 u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3420,Z6518,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z164,Z3719,Z6724,Z164⟩,⟨(R u82 Z1107 82),(R (R Z4854 u72 72) u96 96),Z7684,(R u82 Z1107 82)⟩,⟨Z2035,(R Z5461 u96 96),Z2035,Z2035⟩,⟨(R u63 Z2820 63),Z5991,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4008 u72 72) u96 96),Z6868,(R u1 Z423 1)⟩,⟨(R u26 Z1301 26),Z5082,Z7822,(R u26 Z1301 26)⟩,⟨Z2168,(R Z5656 u96 96),Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z6132,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z686,(R Z4480 u102 102),Z7057,Z686⟩,⟨(R u26 Z1517 26),Z5206,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2350,(R Z5750 u96 96),Z2350,Z2350⟩,⟨(R u127 Z3250 127),Z6410,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4753 u72 72),Z7392,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1828,(R Z5316 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2532 113),Z5821,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,Z6547,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,Z6558,(R u1 Z4 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z4761 u72 72),Z7434,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1843 u44 44),Z5324,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2543 49),Z5828,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3735,Z6737,(R u76 Z181 76)⟩,⟨(R u118 Z1112 118),(R (R (R Z4859 u72 72) u100 100) u102 102),Z7691,(R u118 Z1112 118)⟩,⟨Z2040,(R Z5467 u100 100),Z2040,Z2040⟩,⟨(R u127 Z2841 127),Z6000,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4028 u72 72),Z6880,(R u65 Z440 65)⟩,⟨Z1341,(R Z5087 u126 126),Z7839,Z1341⟩,⟨(R u108 Z2174 108),(R Z5661 u96 96),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3073,Z6143,Z3073,Z3073⟩⟩,⟨⟨Z694,Z4504,Z7071,Z694⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z5213 u102 102),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2355,(R (R Z5755 u100 100) u102 102),Z2355,Z2355⟩,⟨(R u127 Z3255 127),Z6419,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z6592,(R u65 Z30 65)⟩,⟨(R Z965 u81 81),(R Z4784 u72 72),Z7581,(R Z965 u81 81)⟩,⟨Z1923,(R Z5375 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2634 113),Z5858,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z251,Z3773,Z6778,Z251⟩,⟨Z1181,(R (R (R Z4875 u72 72) u102 102) u126 126),Z7727,Z1181⟩,⟨(R (R Z2077 u100 100) u102 102),Z5488,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2902,Z6042,Z2902,Z2902⟩⟩,⟨⟨(R u76 Z500 76),Z4176,Z6943,(R u76 Z500 76)⟩,⟨(R u26 Z1395 26),(R Z5137 u126 126),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u108 Z2217 108),(R Z5692 u126 126),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3109 108),Z6248,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z717,(R Z4568 u100 100),Z7117,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5256,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2375,(R Z5774 u100 100),Z2375,Z2375⟩,⟨(R u63 Z3273 63),Z6460,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,Z6639,(R u65 Z68 65)⟩,⟨(R u82 Z999 82),(R (R Z4804 u72 72) u102 102),Z7633,(R u82 Z999 82)⟩,⟨Z1978,(R Z5396 u126 126),Z1978,Z1978⟩,⟨(R (R Z2694 u100 100) u114 114),Z5907,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3859,Z6823,(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1198 24),(R Z4892 u72 72),Z7751,(R u24 Z1198 24)⟩,⟨Z2110,(R Z5587 u96 96),Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z6071,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4272 u96 96),Z6991,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1452,(R (R Z5156 u100 100) u126 126),Z1452,Z1452⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5718 u96 96) u102 102),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3163 127),Z6290,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4632,Z7141,(R u15 Z741 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5272 u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5792 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,Z6495,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,Z6698,(R u65 Z127 65)⟩,⟨Z1058,(R (R Z4839 u72 72) u100 100),Z7657,Z1058⟩,⟨Z2022,(R Z5443 u96 96),Z2022,Z2022⟩,⟨(R u113 Z2744 113),Z5968,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z364,Z3882,Z6845,Z364⟩,⟨(R (R Z1283 u81 81) u90 90),Z5066,Z7795,(R (R Z1283 u81 81) u90 90)⟩,⟨Z2145,(R Z5623 u102 102),Z2145,Z2145⟩,⟨(R u63 Z3019 63),Z6108,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4436 u102 102),Z7015,(R u15 Z634 15)⟩,⟨(R u26 Z1501 26),(R Z5186 u126 126),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2331,(R Z5738 u96 96),Z2331,Z2331⟩,⟨(R u63 Z3234 63),Z6327,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4700,Z7331,(R u15 Z760 15)⟩,⟨Z1810,Z5296,Z1810,Z1810⟩,⟨(R u108 Z2498 108),(R (R Z5810 u102 102) u126 126),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3458,Z6524,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z6567,(R u1 Z9 1)⟩,⟨Z935,(R Z4768 u72 72),Z7443,Z935⟩,⟨Z1885,(R Z5343 u102 102),Z1885,Z1885⟩,⟨(R u49 Z2595 49),(R Z5834 u126 126),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3745,Z6742,(R u1 Z201 1)⟩,⟨(R u118 Z1122 118),(R (R Z4863 u72 72) u100 100),Z7698,(R u118 Z1122 118)⟩,⟨Z2044,(R (R Z5472 u100 100) u126 126),Z2044,Z2044⟩,⟨(R u127 Z2850 127),Z6008,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4044 u72 72),Z6890,(R u65 Z449 65)⟩,⟨Z1366,Z5098,Z1366,Z1366⟩,⟨(R u108 Z2178 108),(R Z5668 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3092 u44 44),Z6155,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z702,(R (R Z4516 u96 96) u100 100),Z7096,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5220,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2359,(R (R Z5759 u100 100) u102 102),Z2359,Z2359⟩,⟨(R u127 Z3259 127),Z6438,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z6603,(R u1 Z36 1)⟩,⟨Z970,(R (R Z4790 u72 72) u102 102),Z7590,Z970⟩,⟨Z1929,(R Z5380 u100 100),Z1929,Z1929⟩,⟨Z2647,Z5863,Z2647,Z2647⟩⟩,⟨⟨Z262,Z3799,Z6786,Z262⟩,⟨(R u24 Z1186 24),(R Z4880 u72 72),Z7734,(R u24 Z1186 24)⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5493 u126 126),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u49 Z2920 49),Z6052,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z525 15),Z4208,Z6973,(R u15 Z525 15)⟩,⟨Z1401,(R Z5142 u96 96),Z1401,Z1401⟩,⟨(R u108 Z2224 108),(R Z5701 u126 126),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3114 108),Z6255,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z721,(R Z4584 u100 100),Z7121,Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5260 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z5778 u100 100) u126 126),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3298 127),Z6466,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z6649,Z88⟩,⟨(R u82 Z1010 82),(R Z4810 u72 72),Z7640,(R u82 Z1010 82)⟩,⟨Z2001,Z5408,Z2001,Z2001⟩,⟨Z2700,Z5918,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3863,Z6829,Z300⟩,⟨(R u24 Z1202 24),(R Z4898 u72 72),Z7763,(R u24 Z1202 24)⟩,⟨Z2122,(R Z5601 u96 96),Z2122,Z2122⟩,⟨Z2971,Z6078,Z2971,Z2971⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4328 u96 96),Z6995,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1478,(R Z5161 u102 102),Z1478,Z1478⟩,⟨Z2301,(R (R Z5722 u96 96) u102 102),Z2301,Z2301⟩,⟨(R Z3175 u126 126),Z6300,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4648 u126 126),Z7146,(R u79 Z745 79)⟩,⟨Z1765,(R (R Z5276 u100 100) u126 126),Z1765,Z1765⟩,⟨Z2469,(R Z5796 u102 102),Z2469,Z2469⟩,⟨Z3373,Z6500,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3699,Z6708,Z139⟩,⟨(R Z1072 u81 81),(R Z4846 u72 72),Z7667,(R Z1072 u81 81)⟩,⟨Z2028,(R Z5453 u126 126),Z2028,Z2028⟩,⟨(R (R u118 (R Z2801 u114 114) 118) u126 126),Z5980,(R (R u118 (R Z2801 u114 114) 118) u126 126),(R (R u118 (R Z2801 u114 114) 118) u126 126)⟩⟩,⟨⟨(R u24 Z372 24),(R Z3930 u96 96),Z6852,(R u24 Z372 24)⟩,⟨(R u26 Z1289 26),Z5073,Z7802,(R u26 Z1289 26)⟩,⟨Z2155,Z5638,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6122,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4452,Z7021,(R u79 Z648 79)⟩,⟨(R u26 Z1506 26),Z5193,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2342,(R (R Z5742 u96 96) u126 126),Z2342,Z2342⟩,⟨(R u63 Z3239 63),Z6347,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4716,Z7340,(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),(R Z5306 u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2514 49),(R Z5814 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,Z6534,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z6575,(R u65 Z19 65)⟩,⟨Z949,(R (R Z4773 u72 72) u96 96),Z7458,Z949⟩,⟨Z1896,(R (R Z5363 u96 96) u100 100),Z1896,Z1896⟩,⟨(R u49 Z2606 49),Z5847,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z6767,(R u65 Z226 65)⟩,⟨(R u24 Z1136 24),(R (R (R Z4867 u72 72) u100 100) u126 126),Z7708,(R u24 Z1136 24)⟩,⟨Z2048,(R Z5477 u102 102),Z2048,Z2048⟩,⟨(R u24 Z2878 24),Z6027,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z459,(R Z4148 u96 96),Z6897,Z459⟩,⟨Z1375,(R Z5116 u96 96),Z1375,Z1375⟩,⟨Z2182,(R Z5674 u102 102),Z2182,Z2182⟩,⟨(R Z3096 u44 44),Z6160,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z706,(R Z4532 u96 96),Z7107,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5238 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2363,(R Z5764 u100 100),Z2363,Z2363⟩,⟨Z3264,Z6448,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z6615,(R u1 Z42 1)⟩,⟨Z978,(R Z4795 u72 72),Z7598,Z978⟩,⟨Z1937,(R Z5387 u102 102),Z1937,Z1937⟩,⟨Z2668,Z5874,Z2668,Z2668⟩⟩,⟨⟨Z269,Z3828,Z6809,Z269⟩,⟨(R u24 Z1190 24),(R Z4884 u72 72),Z7740,(R u24 Z1190 24)⟩,⟨Z2087,(R Z5498 u126 126),Z2087,Z2087⟩,⟨(R u113 Z2940 113),Z6058,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4224,Z6979,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1409 26),(R Z5146 u96 96),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u108 Z2271 108),(R (R Z5710 u96 96) u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3119,Z6266,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z727 15),(R Z4596 u102 102),Z7128,(R u15 Z727 15)⟩,⟨Z1712,(R Z5264 u96 96),Z1712,Z1712⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z5784 u100 100),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3319,Z6479,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,Z6660,(R u1 Z92 1)⟩,⟨Z1023,(R (R Z4828 u72 72) u100 100),Z7645,Z1023⟩,⟨Z2006,(R Z5432 u96 96),Z2006,Z2006⟩,⟨(R Z2724 u54 54),Z5943,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,Z6833,(R u15 Z320 15)⟩,⟨Z1235,(R (R Z4902 u72 72) u126 126),Z7775,Z1235⟩,⟨Z2133,(R Z5606 u96 96),Z2133,Z2133⟩,⟨(R u26 Z2984 26),Z6088,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4348,Z7001,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1482,Z5167,Z1482,Z1482⟩,⟨Z2316,(R Z5730 u96 96),Z2316,Z2316⟩,⟨(R Z3198 u54 54),Z6308,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z749 79),Z4664,Z7155,(R u79 Z749 79)⟩,⟨Z1783,(R Z5282 u102 102),Z1783,Z1783⟩,⟨(R Z2477 u44 44),(R Z5800 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3395,Z6507,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z160,Z3710,Z6720,Z160⟩,⟨(R u24 Z1078 24),(R (R Z4851 u72 72) u96 96),Z7675,(R u24 Z1078 24)⟩,⟨Z2032,(R Z5457 u96 96),Z2032,Z2032⟩,⟨Z2806,Z5987,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),(R Z3992 u72 72),Z6860,(R u1 Z414 1)⟩,⟨(R u26 Z1295 26),(R Z5078 u100 100),Z7812,(R u26 Z1295 26)⟩,⟨(R u108 Z2164 108),(R (R Z5653 u96 96) u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3051 127),Z6128,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4468 u126 126),Z7033,(R u79 Z659 79)⟩,⟨(R u26 Z1512 26),(R Z5199 u102 102),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2347,(R Z5747 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z6406,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4732 u126 126),Z7358,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1822,(R Z5311 u126 126),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z5818,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,Z6540,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z6587,(R u65 Z24 65)⟩,⟨Z960,(R Z4780 u72 72),Z7568,Z960⟩,⟨(R Z1918 u102 102),(R Z5370 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2623 113),Z5853,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,Z6772,(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R Z4871 u72 72) u102 102),Z7717,(R Z1176 u88 88)⟩,⟨Z2052,Z5481,Z2052,Z2052⟩,⟨Z2891,Z6032,Z2891,Z2891⟩⟩,⟨⟨(R u76 Z489 76),Z4164,Z6929,(R u76 Z489 76)⟩,⟨Z1390,(R Z5129 u102 102),Z1390,Z1390⟩,⟨Z2204,(R (R Z5679 u102 102) u126 126),Z2204,Z2204⟩,⟨(R u108 Z3105 108),Z6234,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z711,(R Z4548 u96 96),Z7111,Z711⟩,⟨(R u24 Z1623 24),(R Z5247 u96 96),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2367,(R Z5770 u100 100),Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z6455,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3649,Z6620,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u24 Z988 24),(R Z4800 u72 72),Z7615,(R u24 Z988 24)⟩,⟨Z1946,Z5391,Z1946,Z1946⟩,⟨Z2678,Z5883,Z2678,Z2678⟩⟩,⟨⟨Z273,Z3842,Z6819,Z273⟩,⟨(R u24 Z1194 24),(R (R Z4888 u72 72) u126 126),Z7745,(R u24 Z1194 24)⟩,⟨Z2105,(R Z5505 u126 126),Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z6063,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4236,Z6984,(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),(R Z5152 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5714 u96 96) u100 100),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3128 63),Z6279,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4616 u102 102),Z7134,(R u15 Z732 15)⟩,⟨Z1734,(R (R Z5268 u100 100) u102 102),Z1734,Z1734⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5788 u100 100) u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,Z6490,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,Z6672,(R u65 Z116 65)⟩,⟨Z1051,(R Z4834 u72 72),Z7651,Z1051⟩,⟨Z2013,Z5439,Z2013,Z2013⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5956,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3878,Z6839,(R u79 Z344 79)⟩,⟨Z1274,(R Z5062 u96 96),Z7784,Z1274⟩,⟨Z2141,(R Z5614 u100 100),Z2141,Z2141⟩,⟨(R (R Z3015 u90 90) u114 114),Z6098,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u15 Z620 15),Z4364,Z7009,(R u15 Z620 15)⟩,⟨Z1496,(R Z5177 u126 126),Z1496,Z1496⟩,⟨Z2327,(R Z5734 u96 96),Z2327,Z2327⟩,⟨(R Z3202 u54 54),Z6314,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z753 79),Z4680,Z7167,(R u79 Z753 79)⟩,⟨Z1789,Z5290,Z1789,Z1789⟩,⟨(R u108 Z2492 108),(R Z5804 u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3451,Z6519,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3721,Z6728,(R Z165 u12 12)⟩,⟨(R u82 Z1108 82),(R (R Z4855 u72 72) u96 96),Z7686,(R u82 Z1108 82)⟩,⟨Z2036,(R Z5462 u96 96),Z2036,Z2036⟩,⟨(R u63 Z2826 63),Z5992,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4012 u72 72) u100 100),Z6870,(R u1 Z424 1)⟩,⟨(R u26 Z1304 26),Z5083,Z7827,(R u26 Z1304 26)⟩,⟨Z2170,(R Z5657 u96 96),Z2170,Z2170⟩,⟨(R u127 Z3062 127),Z6135,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,Z4484,Z7061,Z688⟩,⟨(R u26 Z1518 26),(R Z5207 u126 126),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2351,(R (R Z5751 u96 96) u126 126),Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z6411,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u82 Z902 82),(R Z4756 u72 72),Z7396,(R u82 Z902 82)⟩,⟨Z1830,(R Z5317 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2534 113),Z5823,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3525,Z6548,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z6559,(R u1 Z5 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R Z4764 u72 72),Z7435,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z1871,Z5325,Z1871,Z1871⟩,⟨(R u49 Z2544 49),Z5830,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3738,Z6738,(R (R Z190 u72 72) u100 100)⟩,⟨(R u82 Z1119 82),(R (R Z4860 u72 72) u100 100),Z7693,(R u82 Z1119 82)⟩,⟨Z2041,(R Z5469 u100 100),Z2041,Z2041⟩,⟨(R u127 Z2846 127),Z6003,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4032 u72 72),Z6882,(R u65 Z441 65)⟩,⟨Z1343,Z5090,Z7850,Z1343⟩,⟨(R u108 Z2175 108),(R (R Z5662 u96 96) u126 126),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3080,Z6144,Z3080,Z3080⟩⟩,⟨⟨Z695,Z4508,Z7075,Z695⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),Z5215,(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨Z2356,(R (R Z5756 u100 100) u102 102),Z2356,Z2356⟩,⟨(R u127 Z3256 127),Z6420,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z6599,(R u65 Z32 65)⟩,⟨(R Z966 u81 81),(R Z4786 u72 72),Z7585,(R Z966 u81 81)⟩,⟨Z1925,(R Z5376 u100 100),Z1925,Z1925⟩,⟨(R u113 Z2635 113),(R Z5859 u126 126),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z256,Z3774,Z6782,Z256⟩,⟨(R u24 Z1183 24),(R Z4876 u72 72),Z7729,(R u24 Z1183 24)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5490,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R Z2910 u88 88),Z6043,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z503,Z4184,Z6970,Z503⟩,⟨(R u26 Z1396 26),(R (R Z5138 u96 96) u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u108 Z2218 108),Z5693,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3111 108),Z6250,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z718,(R Z4572 u100 100),Z7118,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5257 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2378,(R Z5775 u100 100),Z2378,Z2378⟩,⟨(R u63 Z3274 63),Z6462,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3663,Z6640,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1000 82),(R Z4806 u72 72),Z7634,(R u82 Z1000 82)⟩,⟨Z1989,Z5399,Z1989,Z1989⟩,⟨(R (R Z2696 u100 100) u114 114),Z5911,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3860,Z6825,(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1199 24),(R (R Z4893 u72 72) u126 126),Z7753,(R u24 Z1199 24)⟩,⟨Z2115,(R Z5589 u102 102),Z2115,Z2115⟩,⟨Z2961,Z6072,Z2961,Z2961⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4308,Z6992,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1469,(R Z5158 u102 102),Z1469,Z1469⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5719 u96 96) u102 102),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3164 127),Z6291,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4636,Z7142,(R u79 Z742 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5273 u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5793 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z6496,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,Z6699,(R u65 Z128 65)⟩,⟨Z1063,(R (R Z4840 u72 72) u102 102),Z7659,Z1063⟩,⟨Z2024,Z5447,Z2024,Z2024⟩,⟨(R u113 Z2745 113),Z5970,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3883,Z6847,(R u24 Z365 24)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5069,Z7797,(R (R Z1285 u81 81) u90 90)⟩,⟨Z2146,(R (R Z5624 u102 102) u126 126),Z2146,Z2146⟩,⟨(R u63 Z3023 63),Z6112,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4440,Z7016,(R u79 Z645 79)⟩,⟨Z1503,(R Z5189 u126 126),Z1503,Z1503⟩,⟨Z2338,(R Z5739 u96 96),Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z6336,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4704,Z7332,(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),(R Z5297 u126 126),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2504,(R Z5811 u102 102),Z2504,Z2504⟩,⟨Z3460,Z6530,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z6568,(R u1 Z12 1)⟩,⟨Z940,(R Z4769 u72 72),Z7444,Z940⟩,⟨Z1892,Z5350,Z1892,Z1892⟩,⟨(R u49 Z2596 49),Z5839,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3746,Z6745,(R u1 Z213 1)⟩,⟨Z1129,(R (R Z4864 u72 72) u100 100),Z7701,Z1129⟩,⟨Z2045,(R Z5473 u102 102),Z2045,Z2045⟩,⟨(R u127 Z2852 127),Z6015,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4048 u72 72) u126 126),Z6891,(R u65 Z450 65)⟩,⟨Z1367,Z5099,Z1367,Z1367⟩,⟨Z2179,(R Z5669 u100 100),Z2179,Z2179⟩,⟨Z3093,Z6156,Z3093,Z3093⟩⟩,⟨⟨Z703,(R (R Z4520 u96 96) u102 102),Z7097,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5221 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2360,(R (R (R Z5760 u100 100) u102 102) u126 126),Z2360,Z2360⟩,⟨(R u127 Z3260 127),Z6439,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z6604,(R u1 Z37 1)⟩,⟨(R u24 Z975 24),(R Z4791 u72 72),Z7594,(R u24 Z975 24)⟩,⟨Z1931,(R (R Z5381 u100 100) u126 126),Z1931,Z1931⟩,⟨Z2656,Z5864,Z2656,Z2656⟩⟩,⟨⟨Z263,Z3800,Z6790,Z263⟩,⟨(R u24 Z1187 24),(R Z4881 u72 72),Z7735,(R u24 Z1187 24)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5495,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2921 49),Z6054,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4209 u96 96),Z6974,(R u15 Z531 15)⟩,⟨Z1403,(R Z5143 u96 96),Z1403,Z1403⟩,⟨Z2229,(R Z5704 u126 126),Z2229,Z2229⟩,⟨Z3115,Z6256,Z3115,Z3115⟩⟩,⟨⟨Z722,(R (R Z4588 u100 100) u126 126),Z7124,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5261 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2396 u102 102),(R Z5779 u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6467,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,Z6650,(R u1 Z89 1)⟩,⟨(R u82 Z1011 82),(R Z4811 u72 72),Z7642,(R u82 Z1011 82)⟩,⟨Z2002,(R Z5411 u126 126),Z2002,Z2002⟩,⟨(R u49 Z2712 49),Z5922,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3864,Z6830,(R u15 Z308 15)⟩,⟨(R u24 Z1203 24),(R Z4899 u72 72),Z7765,(R u24 Z1203 24)⟩,⟨Z2128,(R Z5602 u96 96),Z2128,Z2128⟩,⟨Z2977,Z6079,Z2977,Z2977⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4332 u100 100),Z6997,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1479,(R Z5163 u102 102),Z1479,Z1479⟩,⟨Z2302,(R (R Z5723 u96 96) u102 102),Z2302,Z2302⟩,⟨Z3183,Z6302,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z746 79),Z4652,Z7151,(R u79 Z746 79)⟩,⟨Z1770,(R Z5278 u102 102),Z1770,Z1770⟩,⟨Z2470,(R Z5797 u102 102),Z2470,Z2470⟩,⟨Z3375,Z6503,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3701,Z6715,Z141⟩,⟨(R Z1074 u81 81),(R (R Z4848 u72 72) u126 126),Z7669,(R Z1074 u81 81)⟩,⟨Z2029,(R (R Z5454 u96 96) u100 100),Z2029,Z2029⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z5982,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨Z375,Z3950,Z6853,Z375⟩,⟨(R u26 Z1291 26),Z5075,Z7804,(R u26 Z1291 26)⟩,⟨Z2156,Z5639,Z2156,Z2156⟩,⟨(R u127 Z3045 127),Z6124,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4456,Z7023,(R u79 Z656 79)⟩,⟨(R u26 Z1507 26),Z5195,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2343,(R Z5743 u96 96),Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z6348,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4720 u126 126),Z7350,(R u15 Z768 15)⟩,⟨Z1817,Z5308,Z1817,Z1817⟩,⟨(R u49 Z2515 49),(R (R Z5815 u102 102) u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,Z6535,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z6576,(R u65 Z20 65)⟩,⟨Z950,(R (R Z4774 u72 72) u100 100),Z7471,Z950⟩,⟨Z1897,(R (R Z5364 u96 96) u102 102),Z1897,Z1897⟩,⟨(R u49 Z2610 49),(R Z5849 u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,Z6768,(R u65 Z227 65)⟩,⟨Z1167,(R (R Z4868 u72 72) u102 102),Z7711,Z1167⟩,⟨Z2049,(R Z5478 u102 102),Z2049,Z2049⟩,⟨(R Z2880 u54 54),Z6028,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4152 u100 100),Z6900,(R u26 Z478 26)⟩,⟨Z1382,(R Z5118 u102 102),Z1382,Z1382⟩,⟨Z2187,(R Z5675 u102 102),Z2187,Z2187⟩,⟨(R Z3097 u44 44),Z6166,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z707,(R Z4536 u96 96),Z7108,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5240,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2364,(R Z5765 u100 100),Z2364,Z2364⟩,⟨(R u63 Z3265 63),Z6450,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z6616,(R u1 Z44 1)⟩,⟨Z979,(R Z4796 u72 72),Z7602,Z979⟩,⟨Z1939,(R Z5388 u102 102),Z1939,Z1939⟩,⟨Z2669,Z5875,Z2669,Z2669⟩⟩,⟨⟨Z270,Z3829,Z6815,Z270⟩,⟨(R u24 Z1191 24),(R Z4885 u72 72),Z7741,(R u24 Z1191 24)⟩,⟨Z2095,Z5499,Z2095,Z2095⟩,⟨(R u113 Z2943 113),Z6059,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4225,Z6981,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1412,(R (R Z5147 u96 96) u126 126),Z1412,Z1412⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5711 u96 96) u100 100),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3124,Z6268,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),(R Z4600 u102 102),Z7130,(R u15 Z728 15)⟩,⟨Z1723,(R Z5265 u96 96),Z1723,Z1723⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R Z5785 u100 100) u126 126),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3320,Z6480,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,Z6663,(R u1 Z103 1)⟩,⟨Z1044,(R (R Z4829 u72 72) u102 102),Z7646,Z1044⟩,⟨Z2007,(R Z5434 u102 102),Z2007,Z2007⟩,⟨(R u118 (R u113 Z2727 113) 118),Z5951,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,Z6835,(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),(R (R Z4903 u72 72) u126 126),Z7779,(R u26 Z1236 26)⟩,⟨Z2134,(R (R Z5607 u96 96) u126 126),Z2134,Z2134⟩,⟨Z2986,Z6090,Z2986,Z2986⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4352,Z7005,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1491,Z5173,Z1491,Z1491⟩,⟨Z2318,(R (R Z5731 u96 96) u126 126),Z2318,Z2318⟩,⟨(R Z3199 u54 54),Z6310,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z750 79),Z4668,Z7157,(R u79 Z750 79)⟩,⟨Z1786,(R Z5283 u102 102),Z1786,Z1786⟩,⟨Z2478,(R (R Z5801 u102 102) u126 126),Z2478,Z2478⟩,⟨Z3397,Z6511,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3716,Z6721,(R Z162 u12 12)⟩,⟨(R u24 Z1079 24),(R (R Z4852 u72 72) u96 96),Z7677,(R u24 Z1079 24)⟩,⟨Z2033,(R Z5458 u96 96),Z2033,Z2033⟩,⟨(R u63 Z2814 63),Z5988,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4000 u72 72),Z6865,(R u1 Z415 1)⟩,⟨(R u26 Z1298 26),(R Z5079 u102 102),Z7814,(R u26 Z1298 26)⟩,⟨(R u108 Z2165 108),(R (R Z5654 u96 96) u102 102),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3056 127),Z6130,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4472 u96 96),Z7035,(R u79 Z660 79)⟩,⟨(R u26 Z1513 26),Z5201,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2348,(R Z5748 u96 96),Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z6407,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4751 u72 72),Z7359,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1824,(R Z5312 u126 126),Z1824,Z1824⟩,⟨(R u113 Z2530 113),Z5819,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,Z6543,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z6588,(R u65 Z25 65)⟩,⟨Z961,(R Z4781 u72 72),Z7571,Z961⟩,⟨(R Z1919 u102 102),(R Z5371 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2624 113),Z5855,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,Z6773,(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R (R Z4872 u72 72) u102 102),Z7719,(R Z1177 u88 88)⟩,⟨Z2054,Z5484,Z2054,Z2054⟩,⟨(R u118 Z2896 118),Z6038,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z492,Z4168,Z6934,Z492⟩,⟨Z1392,Z5133,Z1392,Z1392⟩,⟨(R Z2210 u44 44),Z5681,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3106,Z6242,Z3106,Z3106⟩⟩,⟨⟨Z713,(R (R Z4552 u96 96) u126 126),Z7112,Z713⟩,⟨(R u24 Z1624 24),(R Z5248 u100 100),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2368,(R Z5771 u100 100),Z2368,Z2368⟩,⟨(R u63 Z3270 63),Z6456,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z6627,(R u65 Z65 65)⟩,⟨(R u24 Z989 24),(R Z4801 u72 72),Z7617,(R u24 Z989 24)⟩,⟨(R Z1948 u54 54),Z5392,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2680,Z5890,Z2680,Z2680⟩⟩,⟨⟨Z281,Z3847,Z6820,Z281⟩,⟨(R u24 Z1195 24),(R Z4889 u72 72),Z7747,(R u24 Z1195 24)⟩,⟨Z2107,Z5506,Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z6064,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4240,Z6985,(R u79 Z556 79)⟩,⟨(R u76 Z1440 76),(R Z5153 u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u108 Z2280 108),(R (R Z5715 u96 96) u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3138 63),Z6280,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4620 u102 102) u126 126),Z7136,(R u15 Z734 15)⟩,⟨Z1735,(R Z5269 u100 100),Z1735,Z1735⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5789 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,Z6491,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,Z6691,(R u65 Z117 65)⟩,⟨Z1052,(R Z4835 u72 72),Z7653,Z1052⟩,⟨Z2015,Z5440,Z2015,Z2015⟩,⟨(R u113 Z2738 113),Z5959,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,Z6841,(R u79 Z346 79)⟩,⟨Z1277,(R Z5063 u100 100),Z7786,Z1277⟩,⟨Z2142,(R Z5615 u100 100),Z2142,Z2142⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),Z6099,(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4368 u126 126),Z7010,(R u15 Z621 15)⟩,⟨Z1497,Z5178,Z1497,Z1497⟩,⟨Z2328,(R Z5735 u96 96),Z2328,Z2328⟩,⟨(R Z3203 u54 54),Z6319,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z754 79),Z4684,Z7169,(R u79 Z754 79)⟩,⟨Z1791,Z5292,Z1791,Z1791⟩,⟨(R u108 Z2493 108),(R Z5805 u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3452,Z6520,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3722,Z6732,(R Z166 u12 12)⟩,⟨(R u118 (R u82 Z1109 82) 118),(R (R Z4856 u72 72) u96 96),Z7688,(R u118 (R u82 Z1109 82) 118)⟩,⟨Z2037,(R (R Z5463 u96 96) u126 126),Z2037,Z2037⟩,⟨(R u127 Z2834 127),Z5994,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4016 u72 72) u102 102),Z6871,(R u1 Z426 1)⟩,⟨(R u26 Z1307 26),Z5084,Z7829,(R u26 Z1307 26)⟩,⟨Z2171,(R Z5658 u96 96),Z2171,Z2171⟩,⟨(R u127 Z3063 127),Z6136,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,Z4488,Z7065,Z689⟩,⟨(R u26 Z1519 26),Z5209,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2352,(R (R Z5752 u96 96) u126 126),Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z6412,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z4757 u72 72) u96 96),Z7422,(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1831,(R Z5318 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2535 113),Z5824,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3545,Z6553,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z6560,(R u1 Z7 1)⟩,⟨Z917,(R Z4765 u72 72),Z7437,Z917⟩,⟨Z1873,(R Z5341 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2549 49),(R Z5831 u126 126),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z194,Z3739,Z6739,Z194⟩,⟨(R u118 (R u82 Z1120 82) 118),(R (R Z4861 u72 72) u100 100),Z7694,(R u118 (R u82 Z1120 82) 118)⟩,⟨Z2042,(R Z5470 u100 100),Z2042,Z2042⟩,⟨(R u127 Z2847 127),Z6004,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4036 u72 72),Z6886,(R u65 Z446 65)⟩,⟨Z1363,(R Z5091 u96 96),Z1363,Z1363⟩,⟨(R u108 Z2176 108),(R (R Z5663 u100 100) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3082,Z6147,Z3082,Z3082⟩⟩,⟨⟨Z696,(R Z4512 u126 126),Z7081,Z696⟩,⟨(R (R Z1551 u90 90) u126 126),Z5218,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z2357,(R (R Z5757 u100 100) u102 102),Z2357,Z2357⟩,⟨(R u127 Z3257 127),Z6423,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3632,Z6600,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z967 u81 81),(R (R Z4788 u72 72) u96 96),Z7587,(R Z967 u81 81)⟩,⟨Z1926,(R Z5378 u100 100),Z1926,Z1926⟩,⟨(R u113 Z2636 113),Z5860,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z260,Z3793,Z6783,Z260⟩,⟨(R u24 Z1184 24),(R Z4877 u72 72),Z7731,(R u24 Z1184 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5491,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2912,Z6050,Z2912,Z2912⟩⟩,⟨⟨(R Z510 u90 90),(R Z4188 u126 126),Z6971,(R Z510 u90 90)⟩,⟨(R u26 Z1398 26),(R (R Z5139 u96 96) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u108 Z2219 108),Z5694,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3112,Z6252,Z3112,Z3112⟩⟩,⟨⟨Z719,(R Z4576 u100 100),Z7119,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5258 u96 96) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2381,(R Z5776 u100 100),Z2381,Z2381⟩,⟨(R u127 Z3295 127),Z6463,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z6643,(R u65 Z70 65)⟩,⟨Z1005,(R Z4807 u72 72),Z7636,Z1005⟩,⟨Z1990,Z5401,Z1990,Z1990⟩,⟨(R (R Z2697 u100 100) u114 114),Z5914,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R Z298 u102 102),Z3861,Z6826,(R Z298 u102 102)⟩,⟨(R u24 Z1200 24),(R Z4894 u72 72),Z7755,(R u24 Z1200 24)⟩,⟨Z2116,(R (R Z5598 u96 96) u100 100),Z2116,Z2116⟩,⟨Z2965,Z6075,Z2965,Z2965⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4320,Z6993,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1470,(R Z5159 u102 102),Z1470,Z1470⟩,⟨Z2295,(R (R Z5720 u96 96) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z6292,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4640,Z7144,(R u79 Z743 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5274 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5794 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,Z6498,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,Z6700,(R u65 Z129 65)⟩,⟨(R Z1070 u81 81),(R Z4842 u72 72),Z7660,(R Z1070 u81 81)⟩,⟨Z2025,Z5450,Z2025,Z2025⟩,⟨(R u118 Z2783 118),Z5972,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z366,Z3885,Z6849,Z366⟩,⟨(R (R Z1286 u81 81) u90 90),Z5071,Z7799,(R (R Z1286 u81 81) u90 90)⟩,⟨Z2153,Z5634,Z2153,Z2153⟩,⟨(R u63 Z3024 63),Z6118,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4444,Z7018,(R u79 Z646 79)⟩,⟨Z1504,(R Z5191 u126 126),Z1504,Z1504⟩,⟨Z2339,(R Z5740 u96 96),Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z6338,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4708 u126 126),Z7333,(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),Z5299,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2509 49),(R Z5812 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,Z6531,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z6571,(R u1 Z15 1)⟩,⟨Z941,(R Z4771 u72 72),Z7446,Z941⟩,⟨Z1893,(R Z5352 u96 96),Z1893,Z1893⟩,⟨(R u49 Z2597 49),Z5840,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3749,Z6747,(R u65 Z221 65)⟩,⟨(R u24 Z1130 24),(R (R Z4865 u72 72) u100 100),Z7702,(R u24 Z1130 24)⟩,⟨Z2046,(R Z5474 u102 102),Z2046,Z2046⟩,⟨Z2855,Z6016,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z4132,Z6894,(R u65 Z452 65)⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2180,(R Z5670 u100 100),Z2180,Z2180⟩,⟨(R Z3094 u44 44),Z6158,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z704,(R Z4524 u96 96),Z7104,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5236 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2361,(R Z5761 u100 100),Z2361,Z2361⟩,⟨(R u127 Z3261 127),Z6440,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z6607,(R u1 Z39 1)⟩,⟨(R u24 Z976 24),(R Z4792 u72 72),Z7596,(R u24 Z976 24)⟩,⟨Z1933,(R Z5385 u102 102),Z1933,Z1933⟩,⟨Z2664,(R Z5865 u126 126),Z2664,Z2664⟩⟩,⟨⟨Z267,Z3803,Z6807,Z267⟩,⟨(R u24 Z1188 24),(R (R Z4882 u72 72) u126 126),Z7737,(R u24 Z1188 24)⟩,⟨Z2083,Z5496,Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z6055,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4212 u96 96),Z6975,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1405 26),(R Z5144 u96 96),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2241,(R (R (R Z5708 u96 96) u100 100) u102 102),Z2241,Z2241⟩,⟨(R u108 Z3116 108),Z6260,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z723,(R Z4592 u102 102),Z7125,Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5262 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2397 u126 126),(R Z5780 u100 100),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3317,Z6470,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,Z6651,(R u1 Z90 1)⟩,⟨(R u82 Z1012 82),(R (R Z4812 u72 72) u126 126),Z7643,(R u82 Z1012 82)⟩,⟨Z2003,(R Z5414 u126 126),Z2003,Z2003⟩,⟨(R u49 Z2717 49),Z5931,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,Z6831,(R u15 Z309 15)⟩,⟨(R u24 Z1205 24),(R (R Z4900 u72 72) u126 126),Z7767,(R u24 Z1205 24)⟩,⟨Z2130,(R Z5604 u96 96),Z2130,Z2130⟩,⟨(R u26 Z2978 26),Z6080,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4336 u102 102),Z6998,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1480,(R (R Z5164 u102 102) u126 126),Z1480,Z1480⟩,⟨Z2303,(R (R (R Z5724 u96 96) u102 102) u126 126),Z2303,Z2303⟩,⟨Z3189,Z6304,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z747 79),Z4656,Z7152,(R u79 Z747 79)⟩,⟨Z1772,(R Z5280 u102 102),Z1772,Z1772⟩,⟨(R Z2475 u44 44),(R Z5798 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3376,Z6504,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z148,Z3703,Z6716,Z148⟩,⟨(R Z1075 u81 81),(R (R (R Z4849 u72 72) u96 96) u100 100),Z7670,(R Z1075 u81 81)⟩,⟨Z2030,(R (R Z5455 u96 96) u102 102),Z2030,Z2030⟩,⟨(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),Z5984,(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126)⟩⟩,⟨⟨Z406,(R Z3980 u72 72),Z6855,Z406⟩,⟨(R u26 Z1292 26),Z5076,Z7805,(R u26 Z1292 26)⟩,⟨(R Z2157 u44 44),Z5643,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3049 127),Z6126,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4460,Z7026,(R u79 Z657 79)⟩,⟨Z1510,(R Z5197 u96 96),Z1510,Z1510⟩,⟨Z2344,(R Z5745 u96 96),Z2344,Z2344⟩,⟨(R u63 Z3242 63),Z6402,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4724,Z7352,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1819,(R Z5309 u126 126),Z1819,Z1819⟩,⟨(R u49 Z2518 49),(R (R Z5816 u102 102) u126 126),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,Z6536,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z6579,(R u65 Z21 65)⟩,⟨Z951,(R (R Z4775 u72 72) u102 102),Z7485,Z951⟩,⟨Z1911,(R Z5366 u96 96),Z1911,Z1911⟩,⟨(R u113 Z2621 113),(R Z5851 u126 126),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z6769,(R u65 Z232 65)⟩,⟨Z1168,(R (R Z4869 u72 72) u102 102),Z7714,Z1168⟩,⟨Z2050,(R Z5479 u102 102),Z2050,Z2050⟩,⟨(R u118 Z2886 118),Z6030,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4156 u102 102),Z6917,(R Z481 u12 12)⟩,⟨Z1388,Z5125,Z1388,Z1388⟩,⟨Z2189,(R Z5676 u102 102),Z2189,Z2189⟩,⟨Z3099,Z6167,Z3099,Z3099⟩⟩,⟨⟨Z708,(R Z4540 u96 96),Z7109,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5243,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2365,(R Z5768 u100 100),Z2365,Z2365⟩,⟨(R u63 Z3267 63),Z6452,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z6618,(R u65 Z62 65)⟩,⟨Z980,(R Z4797 u72 72),Z7604,Z980⟩,⟨Z1942,(R (R Z5389 u102 102) u126 126),Z1942,Z1942⟩,⟨Z2670,Z5879,Z2670,Z2670⟩⟩,⟨⟨Z271,Z3830,Z6817,Z271⟩,⟨(R u24 Z1192 24),(R Z4886 u72 72),Z7742,(R u24 Z1192 24)⟩,⟨Z2096,Z5503,Z2096,Z2096⟩,⟨(R u113 Z2946 113),Z6060,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4228,Z6982,(R u79 Z550 79)⟩,⟨(R u76 Z1428 76),(R (R Z5148 u100 100) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u108 Z2274 108),(R (R Z5712 u96 96) u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3126 63),Z6272,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4604 u102 102),Z7131,(R u15 Z730 15)⟩,⟨Z1729,(R Z5266 u96 96),Z1729,Z1729⟩,⟨Z2401,(R Z5786 u100 100),Z2401,Z2401⟩,⟨Z3324,Z6482,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,Z6664,(R u1 Z104 1)⟩,⟨Z1046,(R Z4831 u72 72),Z7648,Z1046⟩,⟨Z2009,Z5436,Z2009,Z2009⟩,⟨(R u118 (R u113 Z2731 113) 118),Z5954,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3875,Z6836,(R u79 Z341 79)⟩,⟨Z1254,Z5057,Z7781,Z1254⟩,⟨Z2135,(R (R Z5608 u100 100) u102 102),Z2135,Z2135⟩,⟨(R (R Z3012 u114 114) u126 126),Z6091,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R u76 Z612 76),Z4356,Z7006,(R u76 Z612 76)⟩,⟨Z1494,Z5174,Z1494,Z1494⟩,⟨Z2319,(R Z5732 u96 96),Z2319,Z2319⟩,⟨Z3200,Z6311,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),(R Z4672 u126 126),Z7159,(R u79 Z751 79)⟩,⟨Z1787,(R (R Z5284 u102 102) u126 126),Z1787,Z1787⟩,⟨(R Z2479 u44 44),(R Z5802 u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3412,Z6512,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3718,Z6722,(R Z163 u12 12)⟩,⟨(R u24 Z1090 24),(R (R Z4853 u72 72) u96 96),Z7682,(R u24 Z1090 24)⟩,⟨Z2034,(R Z5460 u96 96),Z2034,Z2034⟩,⟨(R u63 Z2815 63),Z5990,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4004 u72 72),Z6866,(R u1 Z421 1)⟩,⟨(R u26 Z1300 26),Z5081,Z7819,(R u26 Z1300 26)⟩,⟨(R u108 Z2166 108),(R Z5655 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3057 127),Z6131,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4476 u100 100),Z7056,Z671⟩,⟨Z1516,Z5205,Z1516,Z1516⟩,⟨Z2349,(R (R Z5749 u96 96) u126 126),Z2349,Z2349⟩,⟨(R u127 Z3249 127),Z6408,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4752 u72 72),Z7385,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1825,Z5315,Z1825,Z1825⟩,⟨(R u113 Z2531 113),Z5820,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3519,Z6544,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z6590,(R u65 Z27 65)⟩,⟨Z962,(R Z4782 u72 72),Z7577,Z962⟩,⟨(R Z1920 u102 102),(R (R Z5372 u96 96) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2632 113),(R Z5856 u126 126),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z6775,(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R (R Z4873 u72 72) u102 102),Z7720,(R Z1179 u88 88)⟩,⟨Z2055,Z5486,Z2055,Z2055⟩,⟨(R u118 Z2897 118),Z6039,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4169,Z6936,(R u76 Z496 76)⟩,⟨Z1393,Z5134,Z1393,Z1393⟩,⟨(R Z2212 u44 44),Z5689,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3107 108),Z6244,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z715,(R (R Z4556 u100 100) u102 102),Z7114,Z715⟩,⟨Z1629,(R Z5249 u102 102),Z1629,Z1629⟩,⟨Z2369,(R Z5772 u100 100),Z2369,Z2369⟩,⟨(R u63 Z3271 63),Z6458,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,Z6628,(R u65 Z66 65)⟩,⟨Z990,(R (R Z4802 u72 72) u96 96),Z7629,Z990⟩,⟨(R Z1950 u54 54),Z5393,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2682,Z5895,Z2682,Z2682⟩⟩,⟨⟨Z290,Z3854,Z6821,Z290⟩,⟨(R u24 Z1196 24),(R Z4890 u72 72),Z7748,(R u24 Z1196 24)⟩,⟨Z2108,(R Z5507 u126 126),Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z6067,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4248,Z6988,(R u79 Z557 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5154 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R (R Z5716 u96 96) u100 100) u126 126),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u63 Z3140 63),Z6282,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4624,Z7138,(R u15 Z737 15)⟩,⟨Z1736,(R Z5270 u100 100),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5790 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,Z6492,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,Z6692,(R u65 Z118 65)⟩,⟨Z1053,(R Z4836 u72 72),Z7654,Z1053⟩,⟨Z2016,Z5441,Z2016,Z2016⟩,⟨(R u113 Z2739 113),Z5960,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3880,Z6842,(R Z349 u72 72)⟩,⟨Z1280,(R Z5064 u102 102),Z7791,Z1280⟩,⟨Z2143,(R Z5621 u102 102),Z2143,Z2143⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),Z6100,(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4428 u96 96),Z7012,(R u15 Z622 15)⟩,⟨Z1499,Z5179,Z1499,Z1499⟩,⟨Z2329,(R Z5736 u96 96),Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z6320,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4692 u126 126),Z7171,(R u79 Z755 79)⟩,⟨Z1808,Z5294,Z1808,Z1808⟩,⟨Z2494,(R (R Z5806 u102 102) u126 126),Z2494,Z2494⟩,⟨Z3455,Z6522,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3724,Z6735,(R Z167 u12 12)⟩,⟨Z1110,(R (R Z4857 u72 72) u96 96),Z7689,Z1110⟩,⟨Z2038,(R (R Z5464 u100 100) u102 102),Z2038,Z2038⟩,⟨(R u127 Z2837 127),Z5996,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4020 u72 72),Z6873,(R u65 Z434 65)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5085,Z7831,(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2172,(R Z5659 u96 96),Z2172,Z2172⟩,⟨Z3068,Z6139,Z3068,Z3068⟩⟩,⟨⟨Z690,Z4496,Z7067,Z690⟩,⟨Z1534,(R Z5211 u96 96),Z1534,Z1534⟩,⟨Z2353,(R (R Z5753 u100 100) u102 102),Z2353,Z2353⟩,⟨(R u127 Z3253 127),Z6414,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R Z4758 u72 72) u100 100),Z7423,(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1834,Z5320,Z1834,Z1834⟩,⟨(R u113 Z2537 113),Z5826,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3547,Z6555,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34932 ok34932)
