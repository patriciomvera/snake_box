import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s17056 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 92369177608216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816619585683) (lf 108864469598278) (lf 102816619585683) (lf 102816619585683)) (lf 1908965) (lf 3391835)) (node (node (lf 44533509398537) (lf 117659019165736) (lf 44533509398537) (lf 44533509398537)) (node (lf 516155) (lf 134148203610124) (lf 516155) (lf 516155)) (lf 16175194345) (lf 1116982327450206224)) (node (node (lf 85837127537679366701088780) (lf 123158187999296) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 999912930287337614) (lf 101160438923300) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846250171) (lf 14362632278)) (node (node (lf 127005338443943) (lf 122608834625548) (lf 127005338443943) (lf 127005338443943)) (node (lf 53332555816989) (lf 8117477227315245695044) (lf 53332555816989) (lf 53332555816989)) (lf 3293461) (lf 1080987066810892384))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (node (lf 135801968418983) (lf 990873288056143880) (lf 135801968418983) (lf 135801968418983)) (lf 16577781927) (lf 3285391)) (node (node (lf 5570453523) (lf 9298023796645367906344) (lf 5570453523) (lf 5570453523)) (node (lf 1597507) (lf 1098989367538040844) (lf 1597507) (lf 1597507)) (lf 68727597867109) (lf 1116999920173121560)) (node (node (lf 1319063) (lf 136353804124246) (lf 1319063) (lf 1319063)) (node (lf 102158438002440724053245970) (lf 990883183661023270) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1007727) (lf 981891933365026870)) (node (node (lf 31338833174537) (lf 1004423673115541524) (lf 31338833174537) (lf 31338833174537)) (node (lf 8389369885) (lf 9003002010946742485066) (lf 8389369885) (lf 8389369885)) (lf 3195173) (lf 9297843639466133225488))) (node (node (node (lf 13745036271623) (lf 8264898035527627112476) (lf 13745036271623) (lf 13745036271623)) (node (lf 66524279021593) (lf 101158828245000) (lf 66524279021593) (lf 66524279021593)) (lf 1958123) (lf 3391869)) (node (node (lf 85772108734596) (lf 131953073193006) (lf 85772108734596) (lf 85772108734596)) (node (lf 12027736550504384708614) (lf 9002758786880050085908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712130743) (lf 981891931620196380)) (node (node (lf 6509830173) (lf 9298276011418640646208) (lf 6509830173) (lf 6509830173)) (node (lf 64327672045589) (lf 882806686598234160) (lf 64327672045589) (lf 64327672045589)) (lf 8658067553) (lf 107215269298240)) (node (node (lf 127555698237606) (lf 91265840840742) (lf 127555698237606) (lf 127555698237606)) (lf 1827023) (lf 3424567) (lf 9297915697060171284496))) (node (node (node (lf 5301739535) (lf 1008892084881096732) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 1098993765584617480) (lf 1531963) (lf 1531963)) (lf 7449731119) (lf 878294295977984016)) (node (node (lf 12416393367) (lf 131953610063926) (lf 12416393367) (lf 12416393367)) (node (lf 6241787979) (lf 8560235087493820203028) (lf 6241787979) (lf 6241787979)) (lf 17249018089) (lf 107214061338670)) (node (node (lf 15101075617) (lf 107764957872136) (lf 15101075617) (lf 15101075617)) (node (lf 1794139) (lf 1098999263142838320) (lf 1794139) (lf 1794139)) (lf 3162371) (lf 1008919579315667022)) (node (node (lf 26941189333009) (lf 107764957872176) (lf 26941189333009) (lf 26941189333009)) (lf 1876131) (lf 3293509) (lf 7084387473004291375120)))) (node (node (node (node (lf 1335429) (lf 95667712540696) (lf 1335429) (lf 1335429)) (node (lf 837769598262853778) (lf 122609103142986) (lf 837769598262853778) (lf 837769598262853778)) (lf 1892455) (lf 3375457)) (node (node (lf 82209907429036952849055752) (lf 138549740404776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564859) (lf 990893079265738764) (lf 1564859) (lf 1564859)) (lf 7718199347) (lf 783715955561054232)) (node (node (lf 10478164982626875768844) (lf 13825114190) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6510223439) (lf 1098986069003108388) (lf 6510223439) (lf 6510223439)) (lf 14020102025499227619420) (lf 15033720928)) (node (node (lf 8486322024707362447522) (lf 122610311200780) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389369947) (lf 8117513256112264724548) (lf 8389369947) (lf 8389369947)) (lf 3490073) (lf 1135030262339436640))) (node (node (node (lf 4630814725) (lf 7084369463003828371480) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651826838) (lf 101158828146696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13282160193960349040680) (lf 3506545)) (node (node (lf 14161436819) (lf 8855446054063609479208) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 134148203872268) (lf 680003) (lf 680003)) (lf 1135043461982863588) (lf 10469269532)) (node (node (lf 1269911) (lf 138553095848026) (lf 1269911) (lf 1269911)) (node (lf 981902380672499858) (lf 828753596270444582) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105583) (lf 1135014320695902262)) (node (node (lf 26940786647049) (lf 105015306240036) (lf 26940786647049) (lf 26940786647049)) (node (lf 139103322218653) (lf 1098999263142838352) (lf 139103322218653) (lf 139103322218653)) (lf 3326245) (lf 8264843985735028801552))) (node (node (node (lf 9740061023700435124228) (lf 95667980976156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 136902151184567) (lf 882806686598234120) (lf 136902151184567) (lf 136902151184567)) (lf 16980517099) (lf 3539325)) (node (node (lf 3691175943) (lf 864786791604420654) (lf 3691175943) (lf 3691175943)) (node (lf 8486466157489704943750) (lf 945837291111579668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9150697582724241866934) (lf 1134996726765027356)) (node (node (lf 4362346513) (lf 1135030259721961556) (lf 4362346513) (lf 4362346513)) (node (lf 12618104422856248573974) (lf 107757508788272) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658034753) (lf 981891934036115520)) (node (node (lf 10994736881380117200906) (lf 1004403883113906214) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 12987084341976450695200) (lf 3359035) (lf 8855220860888101011472))) (node (node (node (lf 13892722831) (lf 9298167905236374257692) (lf 13892722831) (lf 13892722831)) (node (lf 16845856947) (lf 945837291111350284) (lf 16845856947) (lf 16845856947)) (lf 16175194287) (lf 878301992559493136)) (node (node (lf 1946378251) (lf 113262180548666) (lf 1946378251) (lf 1946378251)) (node (lf 6241738765) (lf 91262686642212) (lf 6241738765) (lf 6241738765)) (lf 9445854497302812360888) (lf 1080971124630487086)) (node (node (lf 352291) (lf 12818448392) (lf 352291) (lf 352291)) (node (lf 104576584825608357357895706) (lf 7748515317645549535288) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3285391) (lf 119859854393428)) (node (node (lf 62125695688721) (lf 120959097602096) (lf 62125695688721) (lf 62125695688721)) (lf 1990891) (lf 3293511) (lf 8043645186436697161744)))) (node (node (node (node (lf 1597575) (lf 8264925054926368129048) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 127558314950736) (lf 1499191) (lf 1499191)) (lf 7047274535) (lf 3490145)) (node (node (lf 10738606222) (lf 9297978760649094119464) (lf 10738606222) (lf 10738606222)) (node (lf 11806208975238511067168) (lf 107757508788236) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16443662515) (lf 878301993096364056)) (node (node (lf 990879889489084564) (lf 138552290541646) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 53331750412305) (lf 134148203872292) (lf 53331750412305) (lf 53331750412305)) (lf 2072827) (lf 16644333688)) (node (node (lf 1384489) (lf 860278798225293332) (lf 1384489) (lf 1384489)) (node (lf 68725987057749) (lf 9003056050843736145988) (lf 68725987057749) (lf 68725987057749)) (lf 3440925) (lf 6198790635077291409424))) (node (node (node (lf 2617319431) (lf 8265006119719660945432) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558553) (lf 134148203511816) (lf 35737953558553) (lf 35737953558553)) (lf 15638257833) (lf 3252619)) (node (node (lf 10182981044251920580612) (lf 100067235512366) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1728707) (lf 81367081975828) (lf 1728707) (lf 1728707)) (lf 138554908754148) (lf 878301993364799516)) (node (node (lf 1564823) (lf 136355548954736) (lf 1564823) (lf 1564823)) (node (lf 51132995625029) (lf 9002893904764476096550) (lf 51132995625029) (lf 51132995625029)) (lf 2056431) (lf 107214866645050)) (node (node (lf 57727112224777) (lf 122608834625572) (lf 57727112224777) (lf 57727112224777)) (lf 1826911) (lf 3178801) (lf 6715371526736136437776))) (node (node (node (lf 5033271307) (lf 113260167282716) (lf 5033271307) (lf 5033271307)) (node (lf 136902151184553) (lf 945863679390810120) (lf 136902151184553) (lf 136902151184553)) (lf 1974501) (lf 3441023)) (node (node (lf 14429905047) (lf 9150566940944269787182) (lf 14429905047) (lf 14429905047)) (node (lf 1908933) (lf 7748515297854340235284) (lf 1908933) (lf 1908933)) (lf 13872528070710259515448) (lf 13087604776)) (node (node (lf 10805813393) (lf 122608834625599) (lf 10805813393) (lf 10805813393)) (node (lf 15101255833) (lf 108857020432432) (lf 15101255833) (lf 15101255833)) (lf 17249050865) (lf 1116998271643877440)) (node (node (lf 91277957943850287122137102) (lf 945860936248999974) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1153045214564941984) (lf 3375425) (lf 113259361976336))) (node (node (node (lf 13892706439) (lf 783718699776720936) (lf 13892706439) (lf 13892706439)) (node (lf 1532061) (lf 5369004044) (lf 1532061) (lf 1532061)) (lf 16040911023) (lf 927848735286345744)) (node (node (lf 85232590957988797898440714) (lf 123157785346106) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 6241689613) (lf 1044926379994693668) (lf 6241689613) (lf 6241689613)) (lf 8389615675) (lf 12483584058)) (node (node (lf 1315073083908046852) (lf 122605478772748) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8191345281055680184474) (lf 909828285167910968) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260681) (lf 981902379597906006)) (node (node (lf 62126769446929) (lf 882810542673657912) (lf 62126769446929) (lf 62126769446929)) (lf 1990819) (lf 3457359) (lf 927820693713305616)))) (node (node (node (node (lf 7158066364012550996100) (lf 102264782405656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104730988573316399126) (lf 81366276538376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15638257831) (lf 3309923)) (node (node (lf 3422724115) (lf 864783493069537320) (lf 3422724115) (lf 3422724115)) (node (lf 96718788228421268019740704) (lf 1098987168514752524) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16846315699) (lf 963859940656201752)) (node (node (lf 221207) (lf 16107044948) (lf 221207) (lf 221207)) (node (lf 7583965201) (lf 801731996492890150) (lf 7583965201) (lf 7583965201)) (lf 16980549853) (lf 864791194952532022)) (node (node (lf 57727112241189) (lf 1004411578487455764) (lf 57727112241189) (lf 57727112241189)) (node (lf 68725987057693) (lf 990902974870585418) (lf 68725987057693) (lf 68725987057693)) (lf 3440927) (lf 7600743184681767469072))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136281) (lf 1044926379994693640) (lf 66524279136281) (lf 66524279136281)) (lf 16175145129) (lf 3539321)) (node (node (lf 702645114753925252) (lf 11677630510) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 125357547602052) (lf 1044916484390027284) (lf 125357547602052) (lf 125357547602052)) (lf 8121147447) (lf 927848736091652124)) (node (node (lf 1318945) (lf 9150512907644345892928) (lf 1318945) (lf 1318945)) (node (lf 46734814781461) (lf 5369102378) (lf 46734814781461) (lf 46734814781461)) (lf 9445859000902036996286) (lf 1008913531397734458)) (node (node (lf 57728185999369) (lf 115461539381284) (lf 57728185999369) (lf 57728185999369)) (lf 778319) (lf 3162419) (lf 756683907872915472))) (node (node (node (lf 9887580933094851559428) (lf 131951865233436) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1116998273120780456) (lf 1098989367538040840) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1957999) (lf 1335363)) (node (node (lf 84626873552489231146975240) (lf 105565330604086) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1053962173398212802) (lf 9002920916466635718676) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16712130745) (lf 11678277678)) (node (node (lf 12953329817) (lf 105014500835336) (lf 12953329817) (lf 12953329817)) (node (lf 2040033) (lf 127550328799280) (lf 2040033) (lf 2040033)) (lf 17248952545) (lf 113262784577614)) (node (node (lf 130854635823270) (lf 1099000915765919782) (lf 130854635823270) (lf 130854635823270)) (lf 1892581) (lf 3506497) (lf 123154966773776))) (node (node (node (lf 26939175854089) (lf 100066832859176) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980123805) (lf 107756703318028) (lf 16980123805) (lf 16980123805)) (lf 62129856913457) (lf 1008895936393117712)) (node (node (lf 14698111115) (lf 113262583201856) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644900102929465358) (lf 120952453464100) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980599003) (lf 13825761358)) (node (node (lf 1368103) (lf 105015306240012) (lf 1368103) (lf 1368103)) (node (lf 1810525) (lf 9002956965054864048184) (lf 1810525) (lf 1810525)) (lf 3457297) (lf 1008926174237950042)) (node (node (lf 1466419) (lf 1004411581708681284) (lf 1466419) (lf 1466419)) (lf 7047258149) (lf 3408215) (lf 9150593946049359642640))))) (node (node (node (node (node (lf 1106053) (lf 6715371531134182948888) (lf 1106053) (lf 1106053)) (node (lf 133603213631667) (lf 122608834707526) (lf 133603213631667) (lf 133603213631667)) (lf 16443580645) (lf 3473755)) (node (node (lf 82209907356971112272592904) (lf 123156577386536) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 516151) (lf 882806686598234124) (lf 516151) (lf 516151)) (lf 17248952553) (lf 1116999919636250640)) (node (node (lf 10478164982626875818004) (lf 131954281152576) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1071978770998050958) (lf 1044936275599491108) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846119099) (lf 14362894422)) (node (node (lf 127005875314855) (lf 111063492804620) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241869909) (lf 9002920942854914785348) (lf 6241869909) (lf 6241869909)) (lf 3326229) (lf 1080987068958376032))) (node (node (node (lf 2483134469) (lf 131951596797976) (lf 2483134469) (lf 2483134469)) (node (lf 7010591510958326464662) (lf 1098959680723648520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15503777959) (lf 3408241)) (node (node (lf 14161191059) (lf 1008898681950863400) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 115454224498700) (lf 565315) (lf 565315)) (lf 68727597867093) (lf 1135014318682636312)) (node (node (lf 1319055) (lf 138552827412566) (lf 1319055) (lf 1319055)) (node (lf 102158438020455122562727954) (lf 1044926379994775590) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 115457138689183988937637950) (lf 1008913531129298998)) (node (node (lf 57728185999399) (lf 105014500835364) (lf 57728185999399) (lf 57728185999399)) (node (lf 139103322218715) (lf 990907372917112912) (lf 139103322218715) (lf 139103322218715)) (lf 3227941) (lf 6198808649475800924176))) (node (node (node (lf 13745036271621) (lf 8855193845887406506012) (lf 13745036271621) (lf 13745036271621)) (node (lf 11511308769138242289688) (lf 5369102344) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 2056427) (lf 3416479)) (node (node (lf 1237015) (lf 136351119769646) (lf 1237015) (lf 1237015)) (node (lf 14430101703) (lf 828743699055116308) (lf 14430101703) (lf 14430101703)) (lf 16577880247) (lf 1008895937198424092)) (node (node (lf 2214797329) (lf 1080977167783460942) (lf 2214797329) (lf 2214797329)) (node (lf 64327135043605) (lf 101160438923312) (lf 64327135043605) (lf 64327135043605)) (lf 8658067521) (lf 963875884313002048)) (node (node (lf 15570763945) (lf 860285396503117862) (lf 15570763945) (lf 15570763945)) (lf 1843297) (lf 3506487) (lf 95667175669776))) (node (node (node (lf 5301985295) (lf 1134992876326518812) (lf 5301985295) (lf 5301985295)) (node (lf 32439015923739) (lf 1098999263142838280) (lf 32439015923739) (lf 32439015923739)) (lf 16175194347) (lf 878297594512916496)) (node (node (lf 12416393365) (lf 136351656640566) (lf 12416393365) (lf 12416393365)) (node (lf 5436432397) (lf 9002956945263654748180) (lf 5436432397) (lf 5436432397)) (lf 141303956185273) (lf 963877534318641198)) (node (node (lf 1335331) (lf 122608834625544) (lf 1335331) (lf 1335331)) (node (lf 51133398278219) (lf 9003001997752602951730) (lf 51133398278219) (lf 51133398278219)) (lf 3187075) (lf 1080977171206242382)) (node (node (lf 62125695688745) (lf 122608834625584) (lf 62125695688745) (lf 62125695688745)) (lf 1925351) (lf 3342661) (lf 9150422809263519252496)))) (node (node (node (node (lf 1597573) (lf 7084333434206809341976) (lf 1597573) (lf 1597573)) (node (lf 1089971177395601554) (lf 1004423676739420234) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7449944167) (lf 3408225)) (node (node (lf 10738606222) (lf 7084369471799921393704) (lf 10738606222) (lf 10738606222)) (node (lf 1564855) (lf 1044936275599491084) (lf 1564855) (lf 1564855)) (lf 16577896691) (lf 878297595049787416)) (node (node (lf 14832345243) (lf 123159127523406) (lf 14832345243) (lf 14832345243)) (node (lf 7583965263) (lf 1098989367538040868) (lf 7583965263) (lf 7583965263)) (lf 1711438235534573660) (lf 15033983072)) (node (node (lf 8486285992611741450374) (lf 127556167467020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241869853) (lf 8560235113882099269700) (lf 6241869853) (lf 6241869853)) (lf 3326235) (lf 1135030264486920288))) (node (node (node (lf 13221666949) (lf 9150404799263056248856) (lf 13221666949) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 5369004040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13282196222757368004648) (lf 3539313)) (node (node (lf 1220629) (lf 9150593959243499175976) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 1098993765584617484) (lf 1614019) (lf 1614019)) (lf 1135043461982863588) (lf 10940022812)) (node (node (lf 1269903) (lf 131956428636256) (lf 1269903) (lf 1269903)) (node (lf 1089988771729391762) (lf 8560118003799113007142) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2105567) (lf 864793393975787578)) (node (node (lf 57727649128485) (lf 105015708942372) (lf 57727649128485) (lf 57727649128485)) (node (lf 138553499295962) (lf 9003002015344788996178) (lf 138553499295962) (lf 138553499295962)) (lf 3162407) (lf 9150287701274697891856))) (node (node (node (lf 9740061028098481635332) (lf 100066027552796) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101717107875993) (lf 101160438923272) (lf 101717107875993) (lf 101717107875993)) (lf 1974507) (lf 3359103)) (node (node (lf 5838921751) (lf 8855301942174068244526) (lf 5838921751) (lf 5838921751)) (node (lf 1630405) (lf 990873288056373268) (lf 1630405) (lf 1630405)) (lf 2039929) (lf 1135014318951071772)) (node (node (lf 6509830161) (lf 9298167939321234718810) (lf 6509830161) (lf 6509830161)) (node (lf 14430134471) (lf 945863679390810160) (lf 14430134471) (lf 14430134471)) (lf 8657969249) (lf 1008911880586788928)) (node (node (lf 1433647) (lf 882810541465698342) (lf 1433647) (lf 1433647)) (lf 106390194929471084095471648) (lf 3506491) (lf 100065222246416))) (node (node (node (lf 11745222795) (lf 95668786282536) (lf 11745222795) (lf 11745222795)) (node (lf 1126004372998078618) (lf 990873288056143884) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040943823) (lf 864780748316999696)) (node (node (lf 3959660571) (lf 12482936890) (lf 3959660571) (lf 3959660571)) (node (lf 6241787973) (lf 828753594659684388) (lf 6241787973) (lf 6241787973)) (lf 2056315) (lf 1116999921649516590)) (node (node (lf 417827) (lf 120959097602056) (lf 417827) (lf 417827)) (node (lf 121510733439179) (lf 8117450199120411656248) (lf 121510733439179) (lf 121510733439179)) (lf 3293443) (lf 123158389325908)) (node (node (lf 35737416572945) (lf 1004411580500721714) (lf 35737416572945) (lf 35737416572945)) (lf 1925315) (lf 3457357) (lf 8855301925681393827856)))) (node (node (node (node (lf 1335435) (lf 9150368770466037219352) (lf 1335435) (lf 1335435)) (node (lf 31339772796951) (lf 101158827950088) (lf 31339772796951) (lf 31339772796951)) (lf 6912794663) (lf 3514795)) (node (node (lf 10738606222) (lf 7084387486198430908456) (lf 10738606222) (lf 10738606222)) (node (lf 11806492703664705568816) (lf 945863679390810124) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 16577880275) (lf 864780748853870616)) (node (node (lf 270363) (lf 14362001492) (lf 270363) (lf 270363)) (node (lf 62127843434513) (lf 1098993765584617508) (lf 62127843434513) (lf 62127843434513)) (lf 17249050845) (lf 16644595832)) (node (node (lf 26940786663461) (lf 1004393986301149204) (lf 26940786663461) (lf 26940786663461)) (node (lf 53332555767837) (lf 990900775847329862) (lf 53332555767837) (lf 53332555767837)) (lf 3490077) (lf 6420151563962208682000))) (node (node (node (lf 4764803079) (lf 9150449835259330035736) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023607) (lf 91262686642184) (lf 66524816023607) (lf 66524816023607)) (lf 16175145189) (lf 3424633)) (node (node (lf 86321931657363) (lf 102266258800686) (lf 86321931657363) (lf 86321931657363)) (node (lf 6778691653) (lf 828743699055018004) (lf 6778691653) (lf 6778691653)) (lf 138555110105316) (lf 837759151358033948)) (node (node (lf 1826967) (lf 138554572243056) (lf 1826967) (lf 1826967)) (node (lf 64327672045651) (lf 990883183661285414) (lf 64327672045651) (lf 64327672045651)) (lf 2023663) (lf 981886984287633466)) (node (node (lf 31339370061833) (lf 111063492804644) (lf 31339370061833) (lf 31339370061833)) (lf 794719) (lf 3211569) (lf 6862945479326081286160))) (node (node (node (lf 5033385995) (lf 10469670940) (lf 5033385995) (lf 5033385995)) (node (lf 136902151184537) (lf 990899676335603720) (lf 136902151184537) (lf 136902151184537)) (lf 2072817) (lf 3473791)) (node (node (lf 1253401) (lf 9150593962542034059310) (lf 1253401) (lf 1253401)) (node (lf 15570878660) (lf 8117450179329202356244) (lf 15570878660) (lf 15570878660)) (lf 13872528070710259417144) (lf 864783498371137576)) (node (node (lf 12953329821) (lf 12817891336) (lf 12953329821) (lf 12953329821)) (node (lf 2040023) (lf 111056043720752) (lf 2040023) (lf 2040023)) (lf 17249050849) (lf 1116999922857476160)) (node (node (lf 91277957943849737030778894) (lf 1004418176765280294) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 843877) (lf 3408193) (lf 9664364560))) (node (node (node (lf 13892968591) (lf 8264925063722461151272) (lf 13892968591) (lf 13892968591)) (node (lf 2072763) (lf 828753594659684364) (lf 2072763) (lf 2072763)) (lf 16040714415) (lf 107212048072720)) (node (node (lf 10537361547) (lf 131953878499386) (lf 10537361547) (lf 10537361547)) (node (lf 1495245659191197764) (lf 3221569572) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 8255135803) (lf 13087752250)) (node (node (lf 10773348921001831055364) (lf 12818087948) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9224371956933029675162) (lf 990893079265935416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449) (lf 1008923977362178134)) (node (node (lf 11216124835161333678120) (lf 1004411580903374904) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 8929278100447367282850) (lf 3490127) (lf 9150512881256066826256)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 101717107957927) (lf 882786895388639240) (lf 101717107957927) (lf 101717107957927)) (lf 16040911047) (lf 3342691)) (node (node (lf 5570207763) (lf 8265006128515753967656) (lf 5570207763) (lf 5570207763)) (node (lf 12953526433) (lf 111056043720716) (lf 12953526433) (lf 12953526433)) (lf 16309182643) (lf 963877532842246168)) (node (node (lf 188431) (lf 16643981396) (lf 188431) (lf 188431)) (node (lf 62128917192721) (lf 828753594659766310) (lf 62128917192721) (lf 62128917192721)) (lf 2072797) (lf 878307492667850806)) (node (node (lf 31339370061863) (lf 909832138022010900) (lf 31339370061863) (lf 31339370061863)) (node (lf 8389369941) (lf 1098989367538090058) (lf 8389369941) (lf 8389369941)) (lf 3490079) (lf 8043465042451602014224))) (node (node (node (lf 11208417415) (lf 6715371533333206204444) (lf 11208417415) (lf 11208417415)) (node (lf 35737953443865) (lf 3221569544) (lf 35737953443865) (lf 35737953443865)) (lf 16712016041) (lf 3187075)) (node (node (lf 85772108734610) (lf 117659421818926) (lf 85772108734610) (lf 85772108734610)) (node (lf 1630279) (lf 1098959680723779604) (lf 1630279) (lf 1630279)) (lf 7986667575) (lf 107212853379100)) (node (node (lf 2214830105) (lf 1080969471202066496) (lf 2214830105) (lf 2214830105)) (node (lf 64327135158293) (lf 120952453726250) (lf 64327135158293) (lf 64327135158293)) (lf 2105473) (lf 1135014320964337722)) (node (node (lf 128105521160359) (lf 120959097602084) (lf 128105521160359) (lf 128105521160359)) (lf 1843423) (lf 3277107) (lf 8264898028930557345808))) (node (node (node (lf 1171471) (lf 136349911810076) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780440) (lf 120952453726216) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 7584211023) (lf 734170311808974864)) (node (node (lf 10330320810210796666888) (lf 12214501430) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1053955576127045770) (lf 990873288056635412) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712114409) (lf 13087653934)) (node (node (lf 15100813465) (lf 122606686879752) (lf 15100813465) (lf 15100813465)) (node (lf 1843353) (lf 134148203872304) (lf 1843353) (lf 1843353)) (lf 17248952513) (lf 963883583041880142)) (node (node (lf 130854635823246) (lf 107764957872170) (lf 130854635823246) (lf 130854635823246)) (lf 1925349) (lf 3522881) (lf 131951059927056))) (node (node (node (lf 26939175837705) (lf 102265856147496) (lf 26939175837705) (lf 26939175837705)) (node (lf 2072733) (lf 111055640854540) (lf 2072733) (lf 2072733)) (lf 62129454063665) (lf 1008913528579162128)) (node (node (lf 14698373275) (lf 12885590080) (lf 14698373275) (lf 14698373275)) (node (lf 100949364644900102929432590) (lf 127550328537124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315739) (lf 13826023502)) (node (node (lf 30239724216359) (lf 105015708942348) (lf 30239724216359) (lf 30239724216359)) (node (lf 53332555817045) (lf 9002902928456405270596) (lf 53332555817045) (lf 53332555817045)) (lf 3490065) (lf 1008926176385433690)) (node (node (lf 63225878470707) (lf 1004413780731969604) (lf 63225878470707) (lf 63225878470707)) (lf 7852564549) (lf 3424599) (lf 9298275985030361579536))))) (node (node (node (node (node (lf 1138821) (lf 7084306412609045069848) (lf 1138821) (lf 1138821)) (node (lf 133602945163411) (lf 1004418178912763974) (lf 133602945163411) (lf 133602945163411)) (lf 2007269) (lf 3490139)) (node (node (lf 82209907429036952849072140) (lf 131952670539816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516143) (lf 909828284765110284) (lf 516143) (lf 516143)) (lf 140753663541480) (lf 1135014318145765392)) (node (node (lf 10478164982626875817996) (lf 136352327729216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1071978770998018190) (lf 945863679390810148) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2072701) (lf 14631067738)) (node (node (lf 100617059360903) (lf 14965932044) (lf 100617059360903) (lf 100617059360903)) (node (lf 68725718605909) (lf 990899676335702084) (lf 68725718605909) (lf 68725718605909)) (lf 3408153) (lf 1117015863829921888))) (node (node (node (lf 2483200005) (lf 136349643374616) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925158) (lf 91262015537160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1908841) (lf 3457393)) (node (node (lf 12013723795) (lf 1080956277062533160) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 120952453726220) (lf 581699) (lf 581699)) (lf 13724918087124272316500) (lf 878294296783290396)) (node (node (lf 1564833) (lf 123159932829786) (lf 1564833) (lf 1564833)) (node (lf 133605361377491) (lf 1098969576328527910) (lf 133605361377491) (lf 133605361377491)) (lf 2105595) (lf 1080971125167358006)) (node (node (lf 57727112241161) (lf 122606686879780) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709890977949) (lf 1098993765584617552) (lf 123709890977949) (lf 123709890977949)) (lf 3260709) (lf 85771570872336))) (node (node (node (lf 22541666230281) (lf 9150341751067296202780) (lf 22541666230281) (lf 22541666230281)) (node (lf 106115288719529) (lf 120952453464072) (lf 106115288719529) (lf 106115288719529)) (lf 1925323) (lf 3441021)) (node (node (lf 3691192343) (lf 138550143057966) (lf 3691192343) (lf 3691192343)) (node (lf 13893165191) (lf 882786895388868628) (lf 13893165191) (lf 13893165191)) (lf 16577781943) (lf 1008913529384468508)) (node (node (lf 4362346521) (lf 9150593980134220103758) (lf 4362346521) (lf 4362346521)) (node (lf 1761367) (lf 1044936275599491120) (lf 1761367) (lf 1761367)) (lf 8658034801) (lf 963877535526600768)) (node (node (lf 58827831894059) (lf 1004400584578973734) (lf 58827831894059) (lf 58827831894059)) (lf 12987084341976450695248) (lf 3522871) (lf 7084333429808762830864))) (node (node (node (lf 9731956871) (lf 8265123215508996046876) (lf 9731956871) (lf 9731956871)) (node (lf 11585104751532957909018) (lf 882786895388639244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16175194343) (lf 10939924496)) (node (node (lf 828750302635278484) (lf 138550679928886) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6241738821) (lf 9003001981259928535060) (lf 6241738821) (lf 6241738821)) (lf 17249018041) (lf 981891932828155950)) (node (node (lf 303139) (lf 111063492804616) (lf 303139) (lf 303139)) (node (lf 104576584825608357357961290) (lf 7453367412465659838520) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3219847) (lf 1080977173353726030)) (node (node (lf 35737416622097) (lf 122609103093808) (lf 35737416622097) (lf 35737416622097)) (lf 1990887) (lf 3162439) (lf 7600923328666862616592)))) (node (node (node (node (lf 1138823) (lf 7600842268271616311320) (lf 1138823) (lf 1138823)) (node (lf 1089973376418857106) (lf 1044957722653294666) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7986815079) (lf 3440993)) (node (node (lf 10738606222) (lf 8264961092519480180776) (lf 10738606222) (lf 10738606222)) (node (lf 1564847) (lf 1098979471933243404) (lf 1564847) (lf 1564847)) (lf 16846332147) (lf 10939990040)) (node (node (lf 14832378013) (lf 131955220676686) (lf 14832378013) (lf 14832378013)) (node (lf 5436465169) (lf 120952453726244) (lf 5436465169) (lf 5436465169)) (lf 1711438235534524508) (lf 16107462768)) (node (node (lf 8486322021408760414342) (lf 127558314950668) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 68725718605853) (lf 9002956971651933814852) (lf 68725718605853) (lf 68725718605853)) (lf 3375389) (lf 1117024662070427760))) (node (node (node (lf 13154549893) (lf 7600923333064909127704) (lf 13154549893) (lf 13154549893)) (node (lf 1515577) (lf 120952453365768) (lf 1515577) (lf 1515577)) (lf 13282196226605860028456) (lf 3277173)) (node (node (lf 46731190542357) (lf 9298239969427482083368) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630403) (lf 1098999263142838284) (lf 1630403) (lf 1630403)) (lf 138555110105330) (lf 10469531676)) (node (node (lf 1564827) (lf 136354475212896) (lf 1564827) (lf 1564827)) (node (lf 1089990970752647314) (lf 7748515307749944885286) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2105535) (lf 878307492936286266)) (node (node (lf 31338833158153) (lf 107764957872164) (lf 31338833158153) (lf 31338833158153)) (node (lf 138553297944732) (lf 9003056058540317540434) (lf 138553297944732) (lf 138553297944732)) (lf 3162411) (lf 6420223621556246741008))) (node (node (node (lf 9740061028098951421956) (lf 102265050841116) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 136901614297257) (lf 1044936275599491080) (lf 136901614297257) (lf 136901614297257)) (lf 2072811) (lf 3383707)) (node (node (lf 12282175639) (lf 8265069182209072152622) (lf 12282175639) (lf 12282175639)) (node (lf 15637995717) (lf 1098959680723877908) (lf 15637995717) (lf 15637995717)) (lf 70926621122665) (lf 878297596123529256)) (node (node (lf 6510092321) (lf 9298240000213807661152) (lf 6510092321) (lf 6510092321)) (node (lf 9076798001593970114710) (lf 990899676335603760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657969217) (lf 1008913531800387648)) (node (node (lf 26941189349415) (lf 1004410480183771174) (lf 26941189349415) (lf 26941189349415)) (lf 12987084341976450596896) (lf 3522875) (lf 102264245534736))) (node (node (node (lf 13892706443) (lf 6862972514117985091624) (lf 13892706443) (lf 13892706443)) (node (lf 1581243) (lf 1098959680723648524) (lf 1581243) (lf 1581243)) (lf 16040943791) (lf 878307490117713936)) (node (node (lf 6107144219) (lf 117660227125306) (lf 6107144219) (lf 6107144219)) (node (lf 5436383245) (lf 882796790993436708) (lf 5436383245) (lf 5436383245)) (lf 8389615723) (lf 12215148598)) (node (node (lf 1368227) (lf 134153237331976) (lf 1368227) (lf 1368227)) (node (lf 138003542139035) (lf 8560172056890246201400) (lf 138003542139035) (lf 138003542139035)) (lf 3482023) (lf 131954482479188)) (node (node (lf 62126769446953) (lf 909832140035276850) (lf 62126769446953) (lf 62126769446953)) (lf 1925283) (lf 3359055) (lf 9150449830861283524624)))) (node (node (node (node (lf 1335443) (lf 9297942723055982067736) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407855638) (lf 107756703023112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040927463) (lf 3539297)) (node (node (lf 1310865) (lf 837761895305265192) (lf 1310865) (lf 1310865)) (node (lf 11806492703664705568800) (lf 990899676335603724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16577880243) (lf 878307490654584856)) (node (node (lf 270359) (lf 14630469716) (lf 270359) (lf 270359)) (node (lf 7584096337) (lf 1099005860212703268) (lf 7584096337) (lf 7584096337)) (lf 2105597) (lf 16912769148)) (node (node (lf 31338833174565) (lf 105013292957716) (lf 31338833174565) (lf 31338833174565)) (node (lf 8389402717) (lf 9003002008747719229510) (lf 8389402717) (lf 8389402717)) (lf 3522845) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 9298023787849274884120) (lf 4765048839) (lf 4765048839)) (node (lf 31339772715033) (lf 828753594659684360) (lf 31339772715033) (lf 31339772715033)) (lf 16712081641) (lf 3449251)) (node (node (lf 86321931657349) (lf 105564793733166) (lf 86321931657349) (lf 86321931657349)) (node (lf 5704818693) (lf 882786895388770324) (lf 5704818693) (lf 5704818693)) (lf 2023543) (lf 864780749122306076)) (node (node (lf 1564815) (lf 138555109113976) (lf 1564815) (lf 1564815)) (node (lf 51132995624981) (lf 9002956955159259398182) (lf 51132995624981) (lf 51132995624981)) (lf 1958111) (lf 981891933633462330)) (node (node (lf 57728186064937) (lf 122609103093796) (lf 57728186064937) (lf 57728186064937)) (lf 778331) (lf 3244337) (lf 7084306408210998558736))) (node (node (node (lf 5033517067) (lf 117658213859356) (lf 5033517067) (lf 5033517067)) (node (lf 136901614182553) (lf 1098986069003108360) (lf 136901614182553) (lf 136901614182553)) (lf 2072805) (lf 3506559)) (node (node (lf 13745439023113) (lf 9298276001523035996206) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663051) (lf 8560172037099036901396) (lf 1663051) (lf 1663051)) (lf 16712130793) (lf 1008898686447255592)) (node (node (lf 15100813469) (lf 105013292728328) (lf 15100813469) (lf 15100813469)) (node (lf 1761433) (lf 115454224498736) (lf 1761433) (lf 1761433)) (lf 17249018097) (lf 1135012670153392192)) (node (node (lf 131403384938639) (lf 1044940128051331110) (lf 131403384938639) (lf 131403384938639)) (lf 942183) (lf 3440961) (lf 117657408552976))) (node (node (node (lf 7600842263877932630150) (lf 8855220874082240544808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581213) (lf 5369053196) (lf 1581213) (lf 1581213)) (lf 8855513644349823500462) (lf 963877532305375248)) (node (node (lf 14698127515) (lf 136351925076026) (lf 14698127515) (lf 14698127515)) (node (lf 1695823) (lf 101158828245028) (lf 1695823) (lf 1695823)) (lf 16980599027) (lf 12886237248)) (node (node (lf 10773348921001831055364) (lf 122606686879756) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9224371956933029609626) (lf 1044936275599687736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293453) (lf 1080981571400237142)) (node (node (lf 11216124826914795094032) (lf 105015709139000) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 7852597349) (lf 3162451) (lf 9298086833846011674640)))) (node (node (node (node (lf 1409359877) (lf 113259898847256) (lf 1409359877) (lf 1409359877)) (node (lf 101717107859607) (lf 81369229328392) (lf 101717107859607) (lf 101717107859607)) (lf 16040911015) (lf 3211625)) (node (node (lf 3422740499) (lf 8855301938875533361192) (lf 3422740499) (lf 3422740499)) (node (lf 17248559289) (lf 945866977925742604) (lf 17248559289) (lf 17248559289)) (lf 9224480056519836713138) (lf 981891931351760920)) (node (node (lf 86441664369572614215221262) (lf 16912449620) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 891803990382477350) (lf 1728595) (lf 1728595)) (lf 1056879) (lf 927848737836482614)) (node (node (lf 26940786663433) (lf 1004413777510744084) (lf 26940786663433) (lf 26940786663433)) (node (lf 6241820701) (lf 8117513259410799607882) (lf 6241820701) (lf 6241820701)) (lf 3522847) (lf 8264825971336519286800))) (node (node (node (lf 13355901063) (lf 7084306414808068325404) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023593) (lf 5369053192) (lf 66524816023593) (lf 66524816023593)) (lf 9150666052579048063144) (lf 3219847)) (node (node (lf 83572884127876) (lf 119858445107246) (lf 83572884127876) (lf 83572884127876)) (node (lf 47834057990151) (lf 7231871355800711905300) (lf 47834057990151) (lf 47834057990151)) (lf 16712130803) (lf 963877533110681628)) (node (node (lf 2214830097) (lf 9150593972437638709312) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045637) (lf 1098999263142838314) (lf 64327672045637) (lf 64327672045637)) (lf 8658067577) (lf 927847087293972544)) (node (node (lf 12349415590) (lf 134153237332004) (lf 12349415590) (lf 12349415590)) (lf 1827035) (lf 3326259) (lf 8855193839290336739344))) (node (node (node (lf 1140973575) (lf 138548935098396) (lf 1140973575) (lf 1140973575)) (node (lf 1116994424628641944) (lf 127550328799240) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 7584210991) (lf 878285499884830736)) (node (node (lf 10330428900450345598996) (lf 117659958689846) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1053962173196812426) (lf 1098959680724140052) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 136905641238713) (lf 878301994572759086)) (node (node (lf 12953329809) (lf 12818186248) (lf 12953329809) (lf 12953329809)) (node (lf 2039961) (lf 990907372917112880) (lf 2039961) (lf 2039961)) (lf 17248821441) (lf 981897981551394894)) (node (node (lf 1071961176664227982) (lf 111063492804650) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990885) (lf 3547567) (lf 136349106503696))) (node (node (node (lf 44531361882121) (lf 105564391079976) (lf 44531361882121) (lf 44531361882121)) (node (lf 138551351525532) (lf 5369102348) (lf 138551351525532) (lf 138551351525532)) (lf 13577380161132323209296) (lf 1080953530431176720)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (node (lf 113813078204559) (lf 134148203610148) (lf 113813078204559) (lf 113813078204559)) (lf 16846315707) (lf 1335380)) (node (node (lf 88859811120682653817520134) (lf 107764957872140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510321755) (lf 909834882237677636) (lf 6510321755) (lf 6510321755)) (lf 3522833) (lf 1080983770423492698)) (node (node (lf 11289920813158002606098) (lf 1004423676336767044) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7852564517) (lf 3490135) (lf 85772107743256))))) (node (node (node (node (node (lf 1204357) (lf 9150341748868272947224) (lf 1204357) (lf 1204357)) (node (lf 133603213598867) (lf 1099000917913403462) (lf 133603213598867) (lf 133603213598867)) (lf 1876165) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 136350717116456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1581247) (lf 101160438923276) (lf 1581247) (lf 1581247)) (lf 7852679219) (lf 878287699444989976)) (node (node (lf 10478164980977407000588) (lf 138551351017536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8781650092016033906830) (lf 1044942872669356068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14020102025499227619420) (lf 14631329882)) (node (node (lf 6715398561535624495238) (lf 120959097602060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51133398294557) (lf 1098986069003206724) (lf 51133398294557) (lf 51133398294557)) (lf 3424537) (lf 1117015865977405536))) (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 3221520392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66527500754985) (lf 3482023)) (node (node (lf 12013756563) (lf 1134999473396285480) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 127550328799244) (lf 614467) (lf 614467)) (lf 13724936101522781798484) (lf 878297595318222876)) (node (node (lf 1826977) (lf 136354072559706) (lf 1826977) (lf 1826977)) (node (lf 1089990970954113218) (lf 7231952430489609371686) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2105591) (lf 1116999922186387510)) (node (node (lf 31339370061861) (lf 12818186276) (lf 31339370061861) (lf 31339370061861)) (node (lf 139103053766813) (lf 1044956066809086032) (lf 139103053766813) (lf 139103053766813)) (lf 3309861) (lf 7600761199080276983824))) (node (node (node (lf 79790579942186610048679940) (lf 9297915703657241051164) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 106115288719513) (lf 127550328537096) (lf 106115288719513) (lf 106115288719513)) (lf 16040943819) (lf 3506557)) (node (node (lf 5838675991) (lf 9150422825756193669166) (lf 5838675991) (lf 5838675991)) (node (lf 14430036103) (lf 81369229557780) (lf 14430036103) (lf 14430036103)) (lf 16577650871) (lf 1080971123422527516)) (node (node (lf 6509830169) (lf 1008926169741606996) (lf 6509830169) (lf 6509830169)) (node (lf 12618104422856248672278) (lf 909834881834975280) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658034785) (lf 981890282822516800)) (node (node (lf 10994736874783047434250) (lf 860288695038050342) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 12986944728738600452128) (lf 3277113) (lf 783705505637187600))) (node (node (node (lf 11745239183) (lf 9298140883638609985564) (lf 11745239183) (lf 11745239183)) (node (lf 11585104751532957843482) (lf 81369229328396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16175194319) (lf 13087408144)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (node (lf 5033730061) (lf 9003056024455457079316) (lf 5033730061) (lf 5033730061)) (lf 16712016057) (lf 1008913530592428078)) (node (node (lf 319523) (lf 122609103093768) (lf 319523) (lf 319523)) (node (lf 104576584825608357357961242) (lf 882806687403638840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260675) (lf 1135020368882270286)) (node (node (lf 62126769446959) (lf 12818448432) (lf 62126769446959) (lf 62126769446959)) (lf 1892547) (lf 3211591) (lf 864770298930003984)))) (node (node (node (node (lf 1204359) (lf 8043564126041450856472) (lf 1204359) (lf 1204359)) (node (lf 8929061901273685835922) (lf 122610311200848) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7047274567) (lf 3473761)) (node (node (lf 1187982) (lf 9150404808059149271080) (lf 1187982) (lf 1187982)) (node (lf 1581121) (lf 909834881834975244) (lf 1581121) (lf 1581121)) (lf 16443662547) (lf 13087473688)) (node (node (lf 14832345237) (lf 136353267253326) (lf 14832345237) (lf 14832345237)) (node (lf 62128917192783) (lf 127550328799268) (lf 62128917192783) (lf 62128917192783)) (lf 16980599005) (lf 16107724912)) (node (node (lf 8486322024707295297670) (lf 105013292859412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510321749) (lf 9003002007648207601732) (lf 6510321749) (lf 6510321749)) (lf 3391773) (lf 5756068777307456864272))) (node (node (node (lf 1105927) (lf 8043645190834743672856) (lf 1105927) (lf 1105927)) (node (lf 35737953558569) (lf 127550328438792) (lf 35737953558569) (lf 35737953558569)) (lf 16175145191) (lf 3309941)) (node (node (lf 10182728842672787832836) (lf 9298275998224501112872) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1663171) (lf 747678904554389524) (lf 1663171) (lf 1663171)) (lf 136355885498596) (lf 13087506460)) (node (node (lf 1237135) (lf 138553498501216) (lf 1237135) (lf 1237135)) (node (lf 8929206034056095482002) (lf 8560172046994641551398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056439) (lf 927848738104918074)) (node (node (lf 57728185999397) (lf 108864469516324) (lf 57728185999397) (lf 57728185999397)) (lf 138553499295900) (lf 3359023) (lf 92368640737296))) (node (node (node (lf 2885787659) (lf 105563585773596) (lf 2885787659) (lf 2885787659)) (node (lf 106115288604825) (lf 107757508788232) (lf 106115288604825) (lf 106115288604825)) (lf 16980517093) (lf 3408255)) (node (node (lf 12282159239) (lf 9150512897748741242926) (lf 12282159239) (lf 12282159239)) (node (lf 1908935) (lf 828743700665794580) (lf 1908935) (lf 1908935)) (lf 66528306077753) (lf 11275624488)) (node (node (lf 10805813401) (lf 122606687084582) (lf 10805813401) (lf 10805813401)) (node (lf 1843415) (lf 1098986069003108400) (lf 1843415) (lf 1843415)) (lf 8657838145) (lf 1080971125838446656)) (node (node (lf 61026049810471) (lf 1004411579695415334) (lf 61026049810471) (lf 61026049810471)) (lf 17248821469) (lf 3350935) (lf 105562780467216))) (node (node (node (lf 11745222791) (lf 7084333443002902364200) (lf 11745222791) (lf 11745222791)) (node (lf 16980123835) (lf 101158828146700) (lf 16980123835) (lf 16980123835)) (lf 16040911055) (lf 927831143100301328)) (node (node (lf 6107389979) (lf 119859250413626) (lf 6107389979) (lf 6107389979)) (node (lf 6241787917) (lf 990883183660941348) (lf 6241787917) (lf 6241787917)) (lf 8389615707) (lf 13087719478)) (node (node (lf 1466531) (lf 105013292728332) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675210) (lf 9002893914660080746552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529) (lf 138551552344148)) (node (node (lf 62125695639569) (lf 945860937054306354) (lf 62125695639569) (lf 62125695639569)) (lf 1990851) (lf 3408207) (lf 9298023783451228373008)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407757334) (lf 120952453169160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16577798375) (lf 3195235)) (node (node (lf 1204243) (lf 8855274917277769089064) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705503264) (lf 1098986069003108364) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 16846315731) (lf 927848735823216664)) (node (node (lf 270351) (lf 15033172052) (lf 270351) (lf 270351)) (node (lf 6510223377) (lf 91262686674982) (lf 6510223377) (lf 6510223377)) (lf 2072821) (lf 16913031292)) (node (node (lf 22542605918217) (lf 882810540257738772) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510321693) (lf 945866977925791818) (lf 6510321693) (lf 6510321693)) (lf 3359007) (lf 7084234350616960499728))) (node (node (node (lf 11208351879) (lf 6420223628153316507676) (lf 11208351879) (lf 11208351879)) (node (lf 66524279136297) (lf 990883183660941320) (lf 66524279136297) (lf 66524279136297)) (lf 136905372803241) (lf 3506553)) (node (node (lf 702645114753925252) (lf 113261375242286) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11953940565910645915652) (lf 945837291111481364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8121147479) (lf 878307490923020316)) (node (node (lf 8191210140627507527822) (lf 9150449851752004452406) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327135158341) (lf 9003001991155533185062) (lf 64327135158341) (lf 64327135158341)) (lf 1958079) (lf 1008908582051905594)) (node (node (lf 57727649128457) (lf 12818448420) (lf 57727649128457) (lf 57727649128457)) (lf 778327) (lf 3309873) (lf 7600815242275805528080))) (node (node (node (lf 1946296333) (lf 123155772080156) (lf 1946296333) (lf 1946296333)) (node (lf 864792845495894168) (lf 111056043720712) (lf 864792845495894168) (lf 864792845495894168)) (lf 138554573144292) (lf 3539327)) (node (node (lf 31337759285257) (lf 102266795671606) (lf 31337759285257) (lf 31337759285257)) (node (lf 6107553867) (lf 9002893894868871446548) (lf 6107553867) (lf 6107553867)) (lf 136905775456441) (lf 1080956280485314600)) (node (node (lf 10805780625) (lf 12818087944) (lf 10805780625) (lf 10805780625)) (node (lf 16711868569) (lf 120952453726256) (lf 16711868569) (lf 16711868569)) (lf 17249018049) (lf 1135014321366990912)) (node (node (lf 104465350049934) (lf 1098983323579875366) (lf 104465350049934) (lf 104465350049934)) (lf 106994141370981130044981282) (lf 3473729) (lf 119856431841296))) (node (node (node (lf 26939175854093) (lf 9297942731852075089960) (lf 26939175854093) (lf 26939175854093)) (node (lf 2072769) (lf 101158828245004) (lf 2072769) (lf 2072769)) (lf 1974385) (lf 981891930814890000)) (node (node (lf 12550627475) (lf 138550948364346) (lf 12550627475) (lf 12550627475)) (node (lf 44535523139655) (lf 5369102372) (lf 44535523139655) (lf 44535523139655)) (lf 16980599019) (lf 13087801408)) (node (node (lf 1315106069256880132) (lf 12818137100) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 9224371956382669815962) (lf 1098979471933440056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408145) (lf 1135024766928781398)) (node (node (lf 11216124835161333628944) (lf 891820491177246788) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 7047258181) (lf 3277139) (lf 1080943082922999824)))) (node (node (node (node (lf 2483101701) (lf 10201235480) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669479) (lf 945837291111350280) (lf 135802102669479) (lf 135802102669479)) (lf 16577781959) (lf 3309929)) (node (node (lf 3422773267) (lf 9150449844055423057960) (lf 3422773267) (lf 3422773267)) (node (lf 1153027620231119008) (lf 990902974870536204) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2007157) (lf 1080971123154092056)) (node (node (lf 1319067) (lf 123159664394326) (lf 1319067) (lf 1319067)) (node (lf 50033618231379) (lf 91264834207782) (lf 50033618231379) (lf 50033618231379)) (lf 1007735) (lf 963877534855512118)) (node (node (lf 57727649128487) (lf 105013293219860) (lf 57727649128487) (lf 57727649128487)) (node (lf 68725718556701) (lf 9002956974950468698186) (lf 68725718556701) (lf 68725718556701)) (lf 3178789) (lf 9150269686876188377104))) (node (node (node (lf 13356032135) (lf 756690504942682140) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023577) (lf 97859890708488) (lf 66524816023577) (lf 66524816023577)) (lf 7181262891) (lf 3375485)) (node (node (lf 85771907383428) (lf 123156980039726) (lf 85771907383428) (lf 85771907383428)) (node (lf 12027736546106338197510) (lf 7748380189865518874644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712130791) (lf 981874339434151964)) (node (node (lf 4362346525) (lf 9298239982621621616704) (lf 4362346525) (lf 4362346525)) (node (lf 51132995510293) (lf 97861903990832) (lf 51132995510293) (lf 51132995510293)) (lf 8658067569) (lf 927848738507571264)) (node (node (lf 15570641062) (lf 105014500917286) (lf 15570641062) (lf 15570641062)) (lf 1827031) (lf 3359031) (lf 9150341744470226436112))) (node (node (node (lf 3154255887) (lf 981870486714220572) (lf 3154255887) (lf 3154255887)) (node (lf 1116998273120665752) (lf 134148203872264) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 7449927727) (lf 878287698908119056)) (node (node (lf 10330428900450345598984) (lf 123157516910646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 5436432453) (lf 8117513229723985657876) (lf 5436432453) (lf 5436432453)) (lf 16712114361) (lf 927848737299611694)) (node (node (lf 15100813457) (lf 105015708942344) (lf 15100813457) (lf 15100813457)) (node (lf 136354475983000) (lf 1098993765584617520) (lf 136354475983000) (lf 136354475983000)) (lf 9482761497348356702400) (lf 1008919577168183374)) (node (node (lf 35737416622121) (lf 105015708942384) (lf 35737416622121) (lf 35737416622121)) (lf 1876163) (lf 3195205) (lf 138548129792016))) (node (node (node (lf 44533509398541) (lf 11274977320) (lf 44533509398541) (lf 44533509398541)) (node (lf 532543) (lf 120952453464076) (lf 532543) (lf 532543)) (lf 13577380161132323012656) (lf 1080971122617221136)) (node (node (lf 10477894764999764770828) (lf 119859653066816) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1071978770998051014) (lf 882806686598234148) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16846250203) (lf 1597524)) (node (node (lf 100617059377319) (lf 108864469516300) (lf 100617059377319) (lf 100617059377319)) (node (lf 68725987057755) (lf 7748542345840383574084) (lf 68725987057755) (lf 68725987057755)) (lf 3277077) (lf 1135026965952036954)) (node (node (lf 11289920815357025861650) (lf 909835989198389318) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 6778560549) (lf 3359067) (lf 7084252369413516525592))))))
set_option maxRecDepth 524288 in
private def p17056 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17ee31a85fa8c5b190c32046018c8618022cec64d0b3915ae326856a8bff19342ff45ed8c9a17b22e4c64d0b9116fe32685be8c43188431645c78c42171a2dac6310b6916ce31e85b28ac318ec2b045f58c7617d2291c6530a45192e32b85228c37193c29146198caa148a30bc6510a451676325852287af185c1eb459b8c360f5a2ccc61907ad04762cd811c8b2f167408e458b8b3204722b5c597023903c62c580f0800315ac00045678ace00022b0c56100012fae01582b884cb0a0413242678502099a1b3c3b506cd0d1e1db834686930edc1a442fb87720bea191c2a906452f961d983c8878b0ecc1e243c787660f1a07cc2ab01f103061de80c0965b05345964bd582c22fe25e6c42317c92f1e0a58bea9787153c5ea41c9887e0722197c49b065d2ee60b78bc297170a945e643a7874e2ee20ecc28d03b10c1e1e0830686df0ef41b742b985560ae216cc2af05b10c061e0830085ff0f0417f430587820c12112c28b044908a6145822884570a2c115432785620c9a135c28904d506360b6818c831305b40c4418f82da063a104c16f0411082e0b7820a86530ac4194418782da061a1a6c3bf0699089e1458226841f05bc107420d82de0832164c2ad05910b6e15782da85bb0abc16e432d85620cb21bbc3bd06ed0dce1de837286e30ef41b84375877a0dd21e8c3bb07a12ace1568b8a955f0ac4600429f85162f1a0edc4030955054e0ed8287180e20946098aaf15662ae442d8153053d2abe0ed8c071826209414d8aaf15723032602c46909092ae6056891a955f221c5578a19180a2ac450c81b7157210645e78093006e062a609c2750175303e06e8c098c1a161e31a8586980f076c1438159053e076c12388e3181e24d20edc905110e301c12f89ab15ea07b40f581df12621f74461846900ce076a603c887120a301c6048934982307840f788c3126211a40ed4c0f85060d6c1aa891b125a24842a084bb0196085c2df864d0c122014606c27510b5302e6038c0986b6246c4968391111d17f6201843d07ca12aa2e1c5c30c2617f22e0c6350b81301e0f581df0fba230c55ec0670c5f055c04945e1894a0a8c2f0862e926f2af449b4c05808a1f7207cc4070571030607c80c083ab14e40ea8136971700fc21182c8856f01bc035801885470a8c15b4b5f87ce00440c54b2d8766153c1e44abf8a9e0e4c05688050b1e2d7a195c2b106552af655e8abf06862cb255ec33b066e2af25c4c393111d2d7e09f80eb02052cd619d8b888bf30d0c19d8b8a822b151c1db8b31063e17fc300864d0c8618242fc83c9022a0d1a2cac5dd0b29223e0a6888e966303bc279831f06cd0f361d983cc9117119423183f284470a2c066822290531834319c6350c6520161d9814107260f22401c829111620141198802911708fc11c888a9053090411b823d10512b0620c843c900f2b945c783391755160e15180270162160c15b432b89360caa099c133100d24de5608b3506722cc244fcb4f159a0ce45af432b81520caa447c3b30a9e0f245eb82969057047c09480e4826704cc11d8231111d04ce44f8235126d049e093813301c9201e4158807045e20ca601c3bf07760d7a600c3bd077e0c9a5ffc421083a14e20fec16b03f92ff60a780e495330ac4195461f881e00cc215804b0c3e15ce303857285ef2a6455082f715512dee5bd8b8305ee2e1a5fdc16d083206220a8c05f03a102460a8809083bb0a340ee447183b211b6238846d07e52fe62ae829e8c4724c4493862312692fde17782ed05c62e025facbf5148201f453b4bf580fe02045094bf397e62fd446c823f11c52fd6118823912092fce41288170466206a0e4c16900aa07222f0c6070bc12efe04d802506762f045df80b08b03181c2c04bf1880a145c2554bef8a3212b22c1c5e30b9e160a5dac4231769188e29f84ef0712142c23f86410c86188a5f6c54305292fae1d9854b06360f2a5f1c5ad0b3d16e615683c1077e0b22271c15f17c5135e26b84e30a71071e02a81c6812b18ec2dc408f812a048c04747c583c607b43e24be980d20232197c0a9065d085614182148bbf15bc2ef4bd584fe2f525f3c2ad007201cc1644be584362ed22d7c64d0b5d163e30584f78c86163a27ac4f709ea0fca5f1c06701252c7e57b8b1f032e290a0c5c16d03152ed60b68bb497c30a1c2ab8249053d2f7e143829e97bb057404a4bdb88ba05ec0e84303878201cc1814bd9876605345ea83cb17af1764308c6130c212f560a6829897a70a2428084630a712f460b0829e979f019c045c15d011505d61fc8174979b104c01a82c0979716842b7c63d0add2f260d88172978f131c0688226978b120c240853897871264281820c97830ff40bb4bbf8b4a15fe310857e8c6f031c25b80df09a616262c486130c6d2ef6091812103ba14cc11440c189f20dca05dc0c1000e02ea181c4730605187614681da8bef0f0423983068bd30f0418145e58c0e17a22b1c5630bc917ae31385ea8b5b18ec2d645698ad217da2b2c5650c3916ee2b485ba8bcf15942f341d7851a075a2d5c63b0b552eee30785798c4e15e25dcc4f901ea0dca5dbc40109092ed601f818c852f09fc14b4bb388ba0c542a583b502960f2c2b6c60f096715b4312847e895b12cc1ee84ac9763086c12d417382ca05ca01dc037007604da5d7c14d0529) (q (ReplayFast.packedGroup 6 0xc2c3ee890f02a7057c5f440898c46175c5df80890c4615440a98585125a221c0a0839717b624142a78c1b0796069c30a85db06412f6e13b8622977f161449683170c9d188e5df8585125a188c482814d126a221c1ca8c0718352f560618136977f2efc2c28bd512590246033809097ab0c5c18487dd121e01a40484bbf8b0a24b4311893510b60e642c2892d120a221c603888e95870334114462384ea161449689350c4616144968bb30b0a24b40ae830918452ac65ea83ca8c470e542a0885b0282304a2c2c0890ab2161413786228b0b02242ac88870b0a24143118bbf06b62092311c585120a221c6038905110e0d6c12f885b06b6209411d80bb123602b4561458584ea216c044855902c20f441bc888706b60d3c412891b124204ec06380ad011e1f7402b80450212161406d453b81ea0dd2046c12b01190d96277836881130224498888706ca24b418a853b182a0ea42ebc27b10b514ee498892d062a14ec49a855f072a14b65ed83cb028230321b2c0890a7624c444385530aba24d448281ed06ca1f740a483190a570a5c2e985d70c5a189423f85211562142a1b2c8871262022429d85290a5614b42a9855d185630944988887120a07b449a836506b6209412f891b04760e6c5b94365926224d41d2862308b6243c03485e9060a0b541618365124130964438931011214ec294852b0a5a154c2ae8c2b02aa30921b2c379074a249c48d84ef063e142c1b28c2d8b9e191a615c90503da24d442d827d0742078c2ea85d30bae17ec31686250a16147c29084ef08fe249c18c830b01f61f74487815f00d20c1409b82bb0586030c1a489209817302c23f4c29815a2b1a60fc0fb0a060dd260bc0ad0205304e5ed83ca83c704fc61340899262054c4438089125a152c18a81e3126a30541d4885b04f224140a6857b983e15de2ec861107990ea60a083971825078e18a854b072a0f14305860f0c5a1894285852108fe06ac23e40899262221c0f1857b0112216c137c3a902aa0f42044cc110fba04f402b8319011215dc2bc84f70bae309c482826f11ea305c60c4c278a9a0a5a044c35b011201144124c1186b6305c60888248af7221c2bd835b104a2efc314c275120915ee49889350a7e078c443885b07420d6c412813b184e1f7402b8319008a02242bb857b0c5a18a4285852108fd309e42d835b104a24c40f1815f0176246c0568931158e30961858c2397d2243a0f1c88703de078c3ee8c2189c6230a148c57b0bb1054e0a9827b0521307e2a782969827304c60dc54f052e2f5c1e54c1981d60412148c291125a216c1cb8c1918362be260ecb4d05da29fa60dc153110e305422989309833146c0a9458f820a163c1e5429186b60a42315c5db0c550a4642d8291182f0e7448d4c1583da304a2c2c4f70b090a460a98887104a216c60887dd008a02ec48d80ad14421f7442d813b0746249c02b80ed020a13dc2e98291182709dc4824291847607ac1484c118276057c1e8834f0746246c4908927015a031c076831f020616442c685fb0bfe0d1c28f836698170f343088628980f07b40f581df12621f744618c0180ce2fe6234861c97db11cc30e4bdb8c1618b413688f517b313c42854bd58a162f46316860a810f2eec0434bbd834a2bea5d7c28717a9054e49a888702a624145d78bbc978317643088b2c975f2ebc0a98905110e2efc49689350a86051411d82950bb218441ca8b2c977f24d42a1814504760a542ec85cf0baa161c0aa8ab1069e246c49080c701be01143ee83d1074a2fa4493890f09de0c7c16b8364975f054c482885b126a221c5d78bbd981620925d9c3170fb92ebe09f8543110e08ec14a85d50b0e2ebc496834f1236248405680c701b92ebe2a1813f110e08ec14a85d90c220e645964b318b3a182257ec56b0c112ac61cd891a8b3300042cc4803880210f20a9c153100628c60ac8bde9433047430c457d810a11fc2be862a90072094443815310062f7c0ae87dd008a289a401c28717be048c0ae8c110fb9054e49a888702a62414605825e8f8b119c242415384ea054a32ac5410ca70e645f2415390b6054c49a88870ca6038c1aa835b048e248449688e3095a246c06584bb0a8205041cc8be50c1a17ec32a83468caf0cdc56246558caa0674558833b15f9195650c833b1461194e42d8887104a02ec3298ab91561194e0ce8ab91431194618b83ca8c9f023c3ee464d88d207622e6c5cd0c29190e054849b0419054e116815283ab0a340ea464186fa2eca08ac4b7022911c614684708793151c1e4463d83c62f6a31dc27f17b118d61da8b3082a30a140a84133900604ca318c1ef0f89189e13f8bec8c2705945df41c7887e071a303c125177918162ac8bd08bbb00945e0417582ca05d20b8c16502e10a6613f829887970ecc1e542c1854a0b0210bc283042d05f60b3817c83a30a140e84219850608620e9c28503a505de0b2817683ff05ac0ff432184fe2eba14ac27f05290a4e13f8292852309fc14842a985520c8215fc2a5057d0da61da836885f30ee417c4365876a0d922cbc5dd0b2d176e2ee85da8b9b17742e645c58bba17122bec5dd0af90476309811c8b27184c2c945f38c2617ca2e7c6130c0915ee309857a81e3173c07845a98b9e16a22dec5cf0b79000630380008aeb181c2ba46258c4e18922f8c6270be1) (ReplayFast.packedGroup 6 0x85c30f8959003e06441ff81730b4e1604145828709ce096c06980e31322025c0588339068627444eb848f080612ba30fc1bf042d170e265825a8977103c01982c086af06f410bc21705160a3414388d910f226fc458425785a2272a04bc2890516025c04c82091385085e1458287138e095c069822d1346310c26580e309ce0d5c4c889d512b200941fc81b10c3e220425d80cb042e170c1a449c7850e271c622835d18853116622822f046a206a622c801046221f2621c28b050e022412c89c7046608dc43e49bf83be26fa620c28109e2167261fc16d03b1126618f82d707062e7224ac499092930f63e78317120130ee01281708c8307a4320410580ae04f40824c398ab230de0af83d08fbb018c3ee4c0d8296018460683cc9797012c5e58172986b1094169437381f6140c1b94c078a82301a2aec0eb09e209920b0c1610ab930ce1be82d706122e6210bc4bb0196085a615c251185530c606384b7068d30be0d68afa9857155c5ef4c29985230ac58181a9168930ae0db81b115e930a65208a4d035628a22e2c3cd1846171430a4c25871a0e1c4a44afd84722bf2611c239018a12e410b4c2181a20d3260dc4ef15612eee25b84d095fb03144a24ab9872a0e5c1c78862928b151c0a38ab88b230a2c12286048b17162c3fc83090fe5162e18b830d128903fe23980730609036609e853f00ae15f2042cbbb010901e61d980c715fa0f3203bc0eb050204f403c80ff00ee01ec2c5858701b101e62c8858d0b0e15ac03c80d882fb00c40be4c1583ae04bc1154c1389de142a608c0570f892ee62978bb9044d303617c8c098be2183a603cbe517db2f442844ab18a822ac25edc2b703b90dc615882af06e1037e5ed80de8abb15741e84931848a2f7c293852912611f1607584f10f8a04125edc5870b152f5607180ba9767188c2844935850217242b58265018607e4113493182fe0774097822882ab01cc5f640db82aa036a496cbd117c9249e0a68c1a92371804305490f852e04142c985d882af055c15149058c120f322ddc5bb0acd17be30085ee91eb0b5c3eec46105f1125624a85388c5315942d045858ac2167c0bb457d80be11742be4367827a1c44133c3990a820f2a0f1c0eb09e2099a06dc55907a1022604781e301121f7406d8367125a15642c245518a86230a1b3cbb301b509be2ad848481b71f740f180db0aa215640aa8629120a0f441378379074a043c5f78935124e0d9c48d48c3852e142c31685d286cf13bc2a1814903c6036c13888f501de0d9c0f288c308d2142c30e864700e6173c1d4890e86cf2b1c14b8b5b067617642e783668c9f0c842ec8611072a0f2a2a8c0db0fba24b4314890504f624d413888f509e2153c0a58395156114ae05a80b30031078e49881e30aa214aa30bc6170bf60d22296c55304dd14ae327893101b614b406d827b126224d429f8629120a0524295462984ea036a296c1f10c51078e49880db125a0c5413d8935125a24c41ca852d120a053428f81e30fb914b61ca854b0a59078e482814d0a96022460d83cb03ce185446185db00ce078c3134ab9879a302406f4921820a13dc30583c690b705cc0abc5a90bc5036e0ab845301b50ea627982d706d1036e0ab885b01b60ea44968553182120960bf81bc875324c418a80db1262055c13b885b072e0ea22ebc06305f50ea6482854d027e02241e58c1b0c2a079c2ed88c30642019c0f1c62f17e605fc0eb40db9262216c0ab827311ea03ac13b8905027e1f740f881e30baa17642c385930752154c2eb8ab907a2056c1a788251236248405680c701fe01f406d4ab983e22ae22ebc3790bad2ae642d83d102b6209448d80bb18510ea6498885b02ae09dc48287dd03e224b418d83a891c7140c1bb471382b2093c5ef4157811e055a328c45107e507561d7837482af055c498885b126a075449683990a82050404487dd0ca2241418b805707960a443058615118613dc2ed84690212189c0ec861d015608b40bf8123025e03945f94651873215040a0826d11ea1944388c0eb0732050430584f70baf015c082415790b624d40ea81571259147e18d81f118350866066822682af0e642a0814101120c541e5860d0c16183c30a85c10c5a18942ed850b0a3e13ac29084ef09e211fc49388f5077a03ec144826d120a303431381f111861f74033826b03ae07e40bc817f11c62fcc10c815717a907565ed855910b624d41d085d70776022438987111572241413e8543027e023c3ee80570522230c234861d02460752148c1e500be0a420eac4690c3a04bc09581d90302112c22883f309fa075424a826a85230a5c1488084840f13f41034be980ca024a103c0f7040e09aa55cc089050e1814136822d049e091447a882511c603ac09d80c517ba1f7402b81050b22161c55c80dc97b7175c49a885b126214fc5f485290aba241460688c3180e18743ee807303e2243c22d8bda981b11740f38bda980f019c30e4be9926224d42eb885b17d2241460387dd00ae07c453e4c0797d224140af8c230a7e116c5ed81e718412fa629f83a1011205845ef826d049e23d441280eb09e204ec28586470b26041402b864e97b7078c5dfc62b08fd221e29f83a101da13bc16b850b185a0da23e2c50b0c47165432445d7811215444988559011e1f742c2c30d121e10e43e245518632))) (q (q (ReplayFast.packedGroup 6 0x159c208802509be0b2c5018c0301a6243c02681b112e1009e2078411005e009c1a1833912d6123c02e4027805e009c1e98025081e1044015896b09be0a8c2f185a90112109c0b989708157084410d89eb013207f2015c02f004e00ac4b840a3877e0f044a88ab3129d00ae1e983d5005500be2078411004a0f4c1ea864b12e2028c4b7802900ba25ac19b802b8bc20a8c213885a804b1044207897307a60094197890f037200bc06b805d0056159c1658a03009b0b2c208840f121e00741e9897102e626042d3807d0ae60132015c09b067200aa02ec3bf0782274c5598a04805f10442078362804b10442078973015625b40178025003a258a012c02512e100be20883d308120efc1de83c1156616e44e2895b0596003c04c80d70ace160c19c832913a50096055896d0822103c4b983d308120efc1e081af02e6169c2b980251566256c06b802e804b10442078973035e0f4c0b985a10aca16942e385a70ae616042cf80950156049c4b683d5076225444f5809903fe07f4109890f01ae02bc60180eb099610b4121804d004a153409f805d03e205dc14b402f8b7200bc025490f877e0f044b18ab312b502ae208840f01560d8e1b1890e92e70efc1e089f3156627220bac1b102e9243e1df83c1121d25c61df83c112e525be26f896e8c9725c41b1c8c306c516562ca864a92e7104420789a5156626c24b0c14d0a9e2f0414c43638c7225841b1496d877e0f04208840f13262acc4cc496192c20ba44b6496f81c6300a4b6c2ef1411159e1df83c10822103c4e68ab313f102f615380bd0142159a4b5c3bf078227645598a0692c3282c4aa82e713f90d8e4ce82e9134102f61b180bc92bf145c258456994222634171895e8acf15a42b348299052134a4afc8c314192576120863692ab101c5f5495388b6018450c432f877e0ef419740a3877e0ef4051448f891e2aba051c0a306510cbe158832e921f2604559897491870ef41e08863888a0b6231cc3bb077a146c1d5461f8a8214322efc86306fe217a2edc54309de230a2dec15904a62f7a1e4c3b30722128c1e4882909a1023608f808c8aff0b440e1457589f20dba2b8c44505b515be1d580f5075d158607a837682fb10440be44db881e10aa152c4c71841061e011801f1429013e198804e82ef15ac2e8417189be2fba098c13f121d04961ff802902ed02f605084890645006e00d86188153176c31c40978b7a166a027c363122900ae06b8582804300040cb819312b9000604b8001030e00ac02780a9005200844ab40a985160a3420c818f001e000c05480bf021e25cc17889ba81530ffc145828d17f606440b985a70ae60a2c1468419031e00bc5fd81910152012c145828d0832063c0078003017e043c4a982f112d502a614580d3051a1064152818e809f00ac145828d0832063c007800317f6064430f89f7135a258400f81710b4e15cc2b080d3017900ae027895f05160a3420c818f005e2fec0c8802b135a25844cb801f01ae012c02cc56f0b4205c2015c28b051a2fec0dd8419031e00bc0c8802b07fe00a402c8955132a05cc2d3857312ed01661ff802502620494072828b050e25b426d8bf280570a2c1468bfb0322187c4d78957131e26f401080d7080615842b8857f00b202c419f8339137626e426d848f0055016604c809b135202a44dc404f92be0a2c1468419031e00bc5fd81910c3e013c02c83fb0aea26bc4ab898f0042035c1a185610bbe0a8a2bac3fb005205cc2d3857312de15d406b899512ef0124040899e92df0fec01481730b4e15cc025857592aa0d0c4bc4059935a25844f0899707fa007c06b81730b4e15cc023807b12f9013e145828d0832063c5fd819112de26b41fe8961003e05cc2d385750ae62784007802f000625f403d804701a6013c02c80fd0171013e02789da92df0a2c1468419031e00bc5fd819107f625bc4bb833d137625ac4f4802902e6169c2b9804900f6261a4bbc3fb12f2008415189770bc616a40b989a700f625ca4bcc3fb12f125be145828d0832063c007800312dd25e60ab895692ef008415185df0091055e014815692df043c05f495f85160a345fd81bb13e20a2c1468bfb0376277c4af89ab0052064420c818f005e0ffc0b985a70ae6012404089f4830f00040c3809692d30f8c22b4519880a14624b2c0c7177616262c480dc92b3311443c45c38a2e12b22b0c0330095009601280d7035a2f2a28cc45707d212aa160c0d30b850a96001800f0179055e0ab8172830f187c1694001880e00020bac01f02e905a63148428826b000c15c402b8a3212a2000c001012d006e1dc8063023900060b4861f0a6e04d4145828d0572000c0028007003600ac0c3818f03220f8c1f284090862000418282da80030a24145820f12b200041538051133e25a450089b700660a24145820f02ca0a942b185610582026c04c8345153227ba152c59f187505a630f82890a6e04d4145828d060a0ae40018005000e006c0158187031e06441f183e508620b6c107895905c600064cd89ff13ba25944d989ed054a05a402780330132000461d4959931625bc4bf89791306254c4b98977054a05ac04c803300aa05d4000c0010b4d187e145828d06af108c01f818e82ef055c0bb40a985120a2c054849b041d095e2228456842f240c0f288c0812f268c30f825706ae) (ReplayFast.packedGroup 6 0x7a442c442d81121734499892b085a23ca2e6c1e9118a25d42e688b28ca71e9404487cd0fbe1f642e6c55d0b9a078a2dfc39f182d078e29e8652839b023c4b9826d04ee078c0448823039a23840f488b0839b16fc42c88c111e624cc07581cd0b1a25fa2dfc1e9109207a411c88c5126a07a445c41e38f2a02242c0893c839b16fc2e48c23039a078a40ac81503ca20d24cac3890bdd14ee1d2853a93272404466c1e5117d20ce030805f11991fe641987f888df0e0c2374991838608740df40a981522eea469c27511a5263e12d81c2931b110422b498b8e2223a230bc84b0c2e21323fac3090fe925160a585e49283262c08d460f90920d9c45945d7909e1c4447343d58bda175c48388e70576310415284b711f9046e0a583d48107151c1e689450c1e046c04147ab88aa0fca375c3c30fda1fec2c5864f829a153c327468387861fb43fd87ab029a153c31385d90c22162c1e545e38dd61a0a080c147078e04042f148d591aa07944a048298a8e20a24c5c23f03ca20224c3c0890f9e08fc3ca498383ca08cc45849818f9e022411987ca92ff0e8408241f58a8207d24bec9071202133447d46eb8ea607943754979823e0f424bbc69503ca1a2a411c82303d220224bac8bf03d224aa4b9c08f12e3085c469496f875a0f42469c8d30f85085e10b81f103d222d24b6c795127b1f2c3d287d3126a1f7a083c593020d234e3ed81e70f9d20ce46981e51279204e41981e5102525ae5ef812104511eae3fc87fb07321eaa348c90f04661a42393c75304621c9a31dc3990c75258e20284568037215c45f892f1216237c478813b050a03ac27884b90772006a492c41b059123be03483008fff05340a081470ffd0e061c08397124903b607680eb11dd24861cb89208baf23e42eb88b492a323142eb89108a6b14dc29885350a522542223c44705b51ede18b83090f6d01d6001800500e9256e1698355059125465ff818e840f005c00a82071115253e25188528e8f05bc3a385570e55201611f880487a70ecc1e980d689ef13c459883cc8233052c26641018c16046427b8100926b14f409d80ad0b13128c2c44931815a21fa496c4250791243e34a82390e3520a62f284b7105123d60b6816f1829216e0a58311079911be1dc836309e611ba06ec13b01ba0a52402c0ad028a0e7c31380dd8baa17642c3859301b9162606284b90b11033e1138225019e062a25dc5310a66080c402822a804f05d401384ba900b04a413545a582da05bc11240dd8b4a037230dc4f10c0318fc284446f8c02186a20ac415087902ae23780aa8c0f14f425184d089370344152849b04550d260b782b109360fca15ec245126205fc30341b5828e02b46078804809305b41e0401d828e179430685fb0b0e12dc0638349128a037415e801d009106ce0da81b318511ea6001818e8d33150434c47a781ea044234dc4f10946142234cc39507890c7618e83768bdf0d8c2f7836a881b103432246238c46040a325c4a310fd18f625188b88c7724b45ec46258356064c51c45df872a051c2ef41b7836e06740d48af08b6714f425185b28c431ea418487a68b131624268461f81d613c449a461789723102302c30d116d17d618b830d119917962a383cc8bc7303c1e345e181a208aa2efc92d0c3d1036319840c8bbb0e5c02b8aa48af3051c0a187ba899f2a9c2678aa8810715e40414427847e109a2e3c2330791170e2e181b7035628aa109c0c50425170e58781a914b904262a781088b7b151c2dcc1470b89163e1cb858e86eb0e8c1ba45b595660b4a2d9c39b0a190aa607d80f7065900a60148172822716cc2d0817282130aa41e54107820e044c08445a986b6097a2d2c1190205168e5598be703ad160e48687db062224aa2c0c0890f2a08e43e5457d8afa29340cf8a348afb06dc0ce8b2a833706cc0cd8a248acf0e64204455781f609aa28fc03f0315134e512819f145d133625c83b0894f08ac12e44a594e201ec515448f8a8e051c1e6447d8612109a235c35b06b2096a216c53d0e22194a213c14507a9103e08780ba881b12e4268440b829a0f52204cb2d05532f5c15443d58a9e15dc15443d389e62cc21e4c4b909a50f0603381d682d7183c312847c817b01440b580bc80f3051c03c43bf83d215f21d8c53d07910ea61bf8c1a874f0c4460640d986320362148c1490521035e0a080d6810b052c0424381870230921b5c06311e90d8e07783a8865f052c28f4323850a18f2190c55b17bd05f60d2817c830f00a40c342678282099a16ec2870c090aa62a7832085470ef41d341b59852069c0da8a2e84870dac16e4215882a105c29c4213897208520fec3a501b507d61e58c0905f5071e2998531093a222a01cc039026d05de0d981b9185d049e0a280dc81af0e045f240b18d321a6c1f940af863e0e1c56f40ab88d60fca042c1e900be0c6c0428bc68147153c31d409b8aae16f204ac12b0c39017624381fc809b137c2e1402f8bbe2182015c1650bba2f8c0e340278bca169a012c40f0822243c1b1840f082200ac4b58409004e159c16589cf004a028c206840b07a60f541df83b1077a00744b881b11792167c2d385a50b4602542fa85810c4216d4055802f00ba0ca4007818f0396278c501847b010207d2017c09b06760aa40588323094a129c06384cd09de185a015c40f004e)) (q (ReplayFast.packedGroup 6 0x162c00e809f0fda222c0a68395045a2604558821909e2080c3f1411b85ce2dc2078c0f10a8e0ecc1ea890481e3052c13f81e50a8e0ecc45d88c501e222ca06ac14b0a8e0ecc233853108b223f446c88f901aa12dc065828300c20b5442d860d0c120b5c2fd856b11fe0d1c073831c8203260c20540f1896e13da076c7df0f9613343e940d593260e9c47c40838fb21f7c3d285670f9d01de294801b0e2625ca029c14b00a5010e2518391180d006e076801b027201dc13d827508ce010c0fe8083120e23e418688b511ce265447f404381da006c09c807704f6119c23181e503fa0b642568043118a18f445b8605117a0b5c5cd4043803604e403b80db06f207f407681e504f609d4233808f003a010c468808301aa231a076c01b027201dc13d827508ce023c07687ef0fca1fb429e80db03fa0de43f387e9094613bc28386470b9e0d8c04187e081db006c09c807704f6119c04780db03fa0de413887df0fa21f5c3e680d58a860d8c6168bd880ef006c13a813908ce1194231853108a6114406a80ed102a204c03b89770a7a0404349880b10620fcc0a58317072a0f2c30485ed06d61f7441782d501e1040613a807700c2204c29e89770a6211640f281490d1220442fa83f3072a0f2c30485ed05f20b5416b80f1101d03b606a801b04ea264c07680d5028604e4229801b04ea0c5c04485470bca182c3168083120e239c1ca84f10a0e128c47d40ed81aa006c13a899301aa04e423381e50bea03b404440d582721144229801b04ea119c2328463011e14c406a87a10f2e1e7432e87930f3e1e6432d83950a7a053418483f3079618242f687dd06d60b543cd80f18ac20c941af40ed847e046a06ac01b04ea04e4233808f130e1f643e8847d0f9d027e37587f8810709c400dc01b08a604e2029c0570b1d010636d81e50ded006e09c846708b2006c0298041013e1644136808910120a143fe8083104d027e40481e51035020e29e881d102e20641dc83a1097213c40758595020901de40681e5105901060208053803604e4029859105ba08b403b8089010614f40b0894f06f21434206884a8107217403bc13908ce014c00d8083011201dc29e814305ba08b41368591069e05841bc809f094624d4056896511b9027e60888ea80ef0b74116826d0b22244447b88e50772031403b80ad1239020e09c801b00a60b741168591011e25b40444053811e014c3d2884f03ca2122029c13908ce0224029809f0902020c47c8057061a12b426740838272035404f8089010614f4029813b08ce1194231853111f21bdc37a83f300ae0e841868a87154a1f1412d88e7040609ac07d83ac81d32a1c03d8a4a81ab114409c409f80a6006c09c81e508a2120413e898f0db21b6c23284630a6214a41f9820304d6047c07d896e8107014c03cc90703ca2312031c2d71535014e044808f00a61f3c40287d280a7023c3ef40438fe6233c0f28938803b23543fd401b803a208400e813908ce010c00d830d1215006e00e88570272073400e8043125e119c41980890286242c1dc853d0a52116429988bf050a006c1228bdf04da0484478822701d613c40fc864304ca172c2f9811d05f6031c15d82a5123d006e22c88df018a09b400d4043803a023c3ec401d839a00740208827062e1ff4133871104da2062020c08f0f2900760e6801d0112018c18b813908ce01040a385e50c1217b42a383b308b22124428828500be0e9c17d82bb00a6212c11c804280a714a422c8533048a2f7c1368121109a089c6208643096e0a9442a40438d5a1aa40a385e50c1a18cc2e086090a8e0ecc4258617097203142dc8213079209842ce84d10ad61044243809f09de13b4250805301e2166a020c1470bca18242f685c90a8e14a409c84670a6211642998041045a08e45ef826d023e0484307828500be262c1d382fb05aa0aec0218079044d010e38888d68083051c2f286090bda17242a38529027214c422c8533010601841d382fb05aa0a9c15d8041008609145ef826d023e04843078227050a01e60fc86430aba0a941bb88ed01da01e2021c71104da235a020c1470bca183431985c10c12151c1d982830972031457e85b904263104268856b0082010c0b38487013e07fc07485ba8107119c388826d11d1018e00e831710ba022400e81cd0272051c2f286090bda151c294846708b214cc4a88911118a0aec030828500c608b411c8bdf11ca09b409088f7044e03ac3218079054a248a031c4590a8e119c48883a705aa01840a385e50c120ecc2988057072e0b5c0418101125203542b580e703a900760e6808f01121f7c3d2813908ee0a3c0c881f70b6e15cc2d885630b5a051c1d98467011e14cc0f18609003a08b42c087c30fa209b4031861f0f99007623387c30fa20c2403181470a8e078c30485ed0b5e0e641d9819108b214cc0fa82f9003a2e2c2e281d30f960724122861e839b023c09c8467039a264c047813908ce07340448217109e04e42338531011e073422c8089042e241c2a387ff03c623e42eb83a705aa0b5c47f80fb03a9085e18b8940839b1f644c387ff039a1e5c3c787a10f32189c2ec86110612099a0e6c7cf0a9e0a542ec86110d06109c3fa81e30c4104e609c8275042e023c4698139811e14a429981cd12e609145ef8baf04da09dc09c8121044e07e4329842d1092) (ReplayFast.packedGroup 6 0x3d22eac3590ea5173623982ad055e01cc18341df8b9a07ac0ef86628b9b19840f286cc8b9710d416945c988ce0bfa07ac0f506e117161cd83830efd16fe03985f68b770924260822702422f82289c14f0f4d143e289850f0a71088e12382228b730df41cb838f10bd16de1cc8141156116c61ca838f114d16b622084430a71169643e87af03ca21aa2c7c3d912d107b60f689030b1e1f6a0f6c1ed0f9e07bc43e41ed83da07c43d7459b88121eea2ccc52717bd16560f687e688db11b430e459192560c5c3ed458f83d622122c5c7f7114a07ac49d458783de07c444c4581898208aa2bdc57b03c2077c3f3457b919207ac3e341ab83562bb40cf8b06835706ac0c98b2e8aef0fa4238456d8c6215b40f081df0fd515b63e481eb1195159e5ba82ed1515158e53782ed16011576234801a8a571ed411987b08a3f149c299848482af0ffc0ab450d8ab63012285c23711b1131e26385e08a03140413544ff831a2fec01b861c877f04f402b83be89f70f6c1f484b086d302ec0ea429f87ba115a08bc2d709e603bc1b183690c06045c2f882f881a30344263829f045605fc12f44f9850603142cb44f78002255c0ce89a689db0df416b83698796246c1b44053862e014a271c53f17b106560ca81971481068e0d18b1a824f051409344cd83be133208dc11b15062a1c16f8a848237046c5b382e316c9046e176811a835b0fdc0d644db8802115c1f183db0879135e1f683e108ad134e1f583df08ad1346146855908d214e2267c4c1044d1336117817b163505a60b48174897f26244618a0b05c6283a25ec40704ad0f1e1fc81b102ea18a426d41cd878e2f5c0e6449b870a18d224bc88b0909124e11986450c66181a245cbb3020911fe1f083f1095d11f61cf8bb30b7d118e27c8376886703ec47142d98aa60e8c4bc82d8885b13ec27f83f2865f0e64197442786360c4c4854109829a0422206c28b098214e21a3c44b0ca107ce0a1804512b903fe2348346807700ec0c7406b8ab611a424282d100d62ebc23483bb0ab60a1c1f184430a72076430e8439043e07ca035c439175e11a42ad8161176e138c28d84e7084a03fc035822d187e0eec143834f06b610bc207841f07e6044c213817101121f4c206891310fe14f40a180450c6d109e48e81ff11121f7c0228826883f1c5c0b886fe83e701bc0c6417189460222089c497092614e207fc2870ab60eec2348299175e137c5f8406b8ab601ac602404f95422ab454b804f155501ae0b88469187e2ebc0e583bb0ab611dc147828708720b44167842f0866058407f851b03b21874035806f0ae2063410f8539088609d41d684fb07e6044c5888b0905be2c2a089c11316f61bea089c3ff0226297c16f8a588227007c0d4811303e505c65d784690ab60584242817105a210765408b5b05da2d3a14cc48d091614e2054c1490a9202a414c440d86b6207a1fdc46102f605421eac4bf097a0fca1e4c44d0f5507360f881cc824f031c25b8549053217542c385fb0c66049c618833b09a10f1e2a5814b06360f321d3c9f512f60bb44f84349869221d43de81e511390a4e22d829286eb107c29c4349869207c40f387ac869321bc0f487b481e702d4059828d056e04dc079852a83bb05b40ee41478292051a14bc149052d039606680e483eb07d45c841d583aa2d345b08343159504060a68100852715345df8292868f10dc02cc5550909011e03d8059008d0c7620083e30886135c21e42fb880e115a172c54b0a8224fa16ec343024903660f480d8822b0dec08a42d989f20dd216ac4c709350aee211851e84ff0bc41758a86833306640fa426785ca2a6a132c38b072e251a10cc33b152507d65d6833915cd066619b834303ea066457041fd83ea07f455d41f5866e0d0c55b413983ea04e444f421785de0bc45a441d583aa2b3419e8ac483ab0d0419f8b4e831310740c440d58a9603520d7c1af03a905ae2a5816b0795084e5208b45034a2c6a06ec0ad01b9051e0a38c268373226c44682331155051e3158146818303042b841af836e189426941ad87f62c520d1c1ad1465059e0dc8167145e28940d18a2882cf059c0d781951471059e0b38a4c8373084c0dc81a1035a2bc2109c21315d6069458142138362065c5954203883a062a0b3c1991469015602a834306722de202acb6f06762da201ac03502ce01542cc41ff83fe286c50f8337144507fe0ff8343067229820ffca55067629420fec339162507560fc8a4703aa289a0fcc1f9177a2ba20fcc1b1032e2c8a0fbca47035e289a0fac89f06760d0c5a541d58362066451941d3960a2ad419d8b08803b072400e41d195be0cdc56941cd8a9a0a620e4c691047e243a0a3c54d08fd04e632b8ac8820315dc5e140f18b5e0742076c54b181503562b683c6813f053403bc54f0af5010627880eb0c46142a00ec7270d41006e00d835b0a52006c389801d1326006c03b809f0496022429984510882119410c834906aa169400e84530a521c4c18b814b08ce1164020888b040603c204fc01d00ee14a400d87130112264c04f89830a521c4c1aa80d4813f14a4389899308a60c5c0a585290e2604044be88d8803b01dc240801b003a092c0e1401d811e14a400d87131302007403b84530fb21f3c0a680ec803b01dc228845308ce14a400d8713011e14cc2f187f90d02)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c377817b0da10076383805b0aa60ab4157852d0a360f4461b812302b60c0400e86bb0d72197c1c182d7061a2e6200ec16107160074339875900ae0c34552401d8dee0e2c04483ef07be0fac1f3801d01ba02c424c869681bb152411f80dc803b1bdc09f80890a9203bc15682b1054a0d4400e82950bb2164c2e7810306c602b434b4115855a0abc22c845b05fe1ae206aca910b2e2a8a02dc45300b5019e15582ad05a5016e0338089055a0ac408b84790b9a016c3b687830efa1ba433f8115076603bc02f831702961dd44a282a50c2a1c9427c83550d3d016e08b84790b9a0f2c140808901aa0ed4279805b0aea1b9c231867b0a4607a418c84b280b703bc27983b50b9a0f2c1408089055a0abc1be8315078a1854308815d0c32116422e83070dc2198c02d8115029614fc37184f906aa1a2a0aec4b7097214fc320850681ab1da43bd86e50cee0e3c18a81e908ba035208bc3cb02ba018c0c6845b0616045c3b4877b0dca19dc1c781e901ab052c06a415d879613b408b87690ef61df433b838f061205340f880d480cf0f2c0ae847904f2138c031806709da045c3b4877b0d822afc317869c89c70f2c0c6845b022e1da43bd86e50d8209dc37b81e7171106363c1877d0dd20c240c6427982ba11e4048827908b6118437442798796045c3b4877b0efa1b941c782790dee079c447446f855a0ac425b84b909c5045e237837d0612045a237c281011215d4237876a89db148422d87830efa053418480ef09d911e61e5828101121d643b087650eba0ecc08a831506f613cc2c283c50972183430886190c66117436f80630466171c23c80a28b6f0abc15883770ade0dba2cccbd11825165e19b8aa889330abc158849888fb0ab4157847c81af151c06b44a796be129a141c2ad056212dc1414575855a0ac425b84b90ae9161615682b10e3a0a943ad4507855a0ac4283428389720a0a29fc2ad05621b7415286e285b30ab415884b709720b62271c771054a1c8223ec069060d118e22d845d0ec2173437343c1812a115a1dfc0570d09059618c83be810b015c042402987fe00a2028c4c10449008e0b2802300a2161215ec66702ba1bea141c729054a1dda0c6c37d0bdd057615682af11dd04ee15782b108c5025615682af0b91018e2e68063012a0a0c09d873f0d6e1d5c1dc815d0e9e116c29f818d0e5a13c41d084e3061618fc2db8c410e9a17842ea418d8506018c04a813b0eae05743a785cd0e7e1adc15782b10866221c3a4415d9802018a09dc15d00220f9c09d8c2b17c2063209dc089157a09b435787170de61a3c278853d01d604ec38b841f08fa1bfa0c6c18d07810a0e13b86f682870e8c0a140958122018e04a80df00c5056610f818c81bf09d4357409580c6025433385d704da056414186ef07de005c10685cd055a0ac415282bd0b76037c02286d081bf04f437d86f30e061b4404483b900c20a0407580c70482037a141c15904da199c2e686f3018a0a0c09e837901d61bec1dc80610ad6163408241598cce17340ac80610df50566136866706f2165c34783ef002e08343778159048e03342cc82268bc7091c0668bb88b2f17342f1826d0b2e03ac37945e387660edc1dc87610d2e0d443ad459784da165c347809b0de61c5c32480890bbb14f45ec45978506084409e83ef00220f7c1f583e7055a0ac42cb80c3019617740c685e301620d342f2c53303b1178e1aa87028bbb1a3c15682b10e26149c1a687028baf09dc03145758e460a943b9451d85ae1d62283c669054a19d204ac66700c609d404a43cb87961e1c2a5878c879715142a3878287530abc3b3877f18661e2a17cc14b01d9025604a806285e70fbc1ef84b085b31ac415286bc812b09dc04a4143855e0ac42ba40958b9a134c136846900d60bcc04a8bf90d9604ac1b88142812b04f42e682f3012a1cec39c83a905b21cd4073837085e70c5c1868760812b173404a87610ece13c42db409581d6015c15782d90f160e8454f82d70ef602541b842d980ae04f4490416b85ae1c1a0a1c6c50d82052c1d440db955a298c03d8b6080c7018c234816a80c7173439f866d055e0ac418680630e5a10cc3a482d701b60abc54d40db80ae1772031c2d90e9a19b42e6873f061a036c031875681b7050c16c874d0cda173439f816b055e036c35b805707422a7c16b809506e21d220a1c2d90e9a19b42e6873f05f21d5c0a182f285f319b4186806285e70de414085cd0e7e01841dc82ad055e0ac417986b701d60d842c685ff0ad60d8c0618749012a0ddc297834d0e8a031c2eb42f389e20de42e6873f061a01841d287490e820b5c1b186030bfe17ac2f8863f05f21474179436180ae306216cc2d906f219b42e6873f061a052c28387570a820f2c305862d05620abc1b0874908662f6439645e1855a0ac425c84b70e360a943a2450788a605aa179c2af05620bcc28383c3866e2e5a1b0c2d9078605ac1b084530755177613886b685b3173439f866d061a0abc619874901ea177435b416b8e9e19b42e6873f08b60c4c15582ad05b21d340a5854b0bc2178c3ab839502d5178e2e6873f05620a8c13987490e5a0df408b45e18cda052c22d831305560ab435b839702d730d40b542d98cda1cfc3a7831309a6018e33682af0a5a0b6435b874900ae018a0a1c1430baf0d6c34a43a5874a) (ReplayFast.packedGroup 6 0x14b426b40b989e21542058c397124d00d607d8034815f05040f140a3840209aa050c3ff07ee2bea04ac91706361f4a048cb5516b62b1c3098af6810f048c095811080b30e1c1cf83931295014e21a846700b100d60b7850304d500762b68348802f162c2c385950f71004620084568017005c005801d00220d641ae80950dee1534029814d039a1a3c38186ff010e0af4063830f036a00d435781e701221b6a04ac01d06b21c2c37f801d06ba1a3c00b854b0022002c38180c7036a037a043c0170016199c0e6870a806b002c01a4063871e028a02dc139126e06ac0cf8198806b153c080400b80161a3c1ae801c802f1c3c00e82ab055a172a008c3530039002e069822d003a005c00882ab07ce002c1588035012a018c37b818f04ea09dc05c82f3010e016c49b86fe810f10ec0e04035806a08b404386f7047600741f78017041a1b44267843b1321021e00e83ef002e08342dd406180c20c44043885a812b08c43774067832a068a01ac03504761b4400e843b00cd014e38583590039010e2608228806b09b437b401d803a02241f7801707be0aac00582ad055e0ac401a80a10086025402984a9015e02c421983a50e761cbc2518b7b05be035c1ad833901722b62058c03500860fbc1ef8053095202bc04482af01ba02c41768aa1055e0ac419b8a9c81630aac15782b116fe2e0c251877f063e039a057c03500a602bc1f783df095202840218095003a022415582af056202fc21983ab075202c425182df171d02fe39c83090e5d02c615582af05622e045ce83371741010e021803507de0f7c05f84af016102fe15582af05620f0c5be40b1855e2e6a021c035003a02241f7801707be0aac00582af0562010c05f843302860e94254873b09462e1c5d2833901622b7205fc0a1012a00d404483ef07be03bc25480f509460aac06a80be81eb1dfc16b876681df0074050809504e61cd416b872e8087014c044801d05620abc06e84330e72151c01a83ef07be0aac25485b70e7613ac2518043170d0376050809502d61bea06bc2af05622e7c16f8ba481ab0b9c5c340bf85560ac406a40af81ba0e6c05786ca81630d6c05c4053803a014a050c01d09a6014e13986f2806b0074398803504e61dba01ac01d0e62014c01a801d0e62141415882af08661da41c480fd075a041a01ac01d0e62022429e850505620abc219876907121dac1d580350b32035a01ac3ef07be141425482b1055e007439884330ed20e2420f803480a709c435d401d803a1bfa027cbd917a22cb2021c39505be2fb434c40358d760aac15782b117422e3c07a804e803b040c1f783df003a12a41308089002e004415082ab07ce0ab415782b109460e6c05f820f00a6010c031818f014200d2021c0430aea14f4021869b09261c8a050c053003a0ebc081808904ea1bdc021870a80a7022400e8053020602fc35783a50162041413a86f6806b2e845d58b8f172a2d8c59e8b370912028415982b5082610fc01a40b18736128c29e84f1096e12e423780ef016104161cd84a30a7a0a3c34d86450c66181c11981c90e420d44082871e817f040c1cd808909460fbc1ef801d0952005c155800b0562045c08a80f5017e201a08ac129022e0ab415882a502060e6c044853d09e2014c140812d074a1af41db811f0b3a116415682af079e0bfc08a86b90d8e11843538c01090a0d6c32f842508721a1c0f986a4825b045c15682b1054a040c1cd8089094614f400e80170b6e0d7c06685e30dee010c34d87730c8a18cc5dd822d177104a608b82ad05620a94081808900a6005c15782d9074a15842ba80430dee178c1af40b1825202c41b2412987be0fac16b83c10b09013e173804e822f0ab415882a50206022400e84d3012a045c383411f894614f430d41178736128c29e81050eb60d8c2ff863f0d3504161cd84f1093602c62ff8600808713c40a68042815f0de407a85c480a7014c278801d01fa02c41d680dd07de0f7c2548089015e1da40828107820e0abc2698a9f012a1472083c05709a630e4339410580a6022429e876b028218ea057c53d05560abc15884a317422eac5c7850905ce0ce4083864680a7007407e80b1075a0374140808905061dfc27980af0f16151c06b83d30c1211642ff83630ece11f402940af8ede1dfc07e801700160ac41ad80b90d4602b405780e7869e1dda058c0b109e2040a06ec3a1073a1dba058c0b1055e0ac408280dd0a5e0ddc1b7808d01cd041615782b10a4a0f3c1b740dd81ba0dc404780e68207007438b40e787de0f7c00e84a901120aac15682af09a6025407386730d0a19c425182f716f60b9c1768b9a81cf0074269809500ae0de407583ef07be00742548089020a164c32380e70bba1dba073c2af05560ab415885b30ece0c3417b8aa3066e2a4206ec0b1023e0f440468129023e04b405883bd01d60fbc1ef801d0952098400b82ab06f20db429c84d309a2037437b8321083e083420e855d06b6129a06ec0890a9204fc06e81310aa20efa06ec55d03bd02c607e801d055a0ac41d785b706e214bc275812902560d34029862f06bd014e075801d0112014c3b5878b0cf60e7429e84a30915014e07585470282014c31d8684803b02c400e808d027502c600e82b105461abc00e8143011202c42a3870a8163007409d80e702861c2c029866680b7)) (q (ReplayFast.packedGroup 6 0x308c47241598ab212120a8c33906862aaa0a3ca6514da0cdc534413b898a130c09f4137862a1f62096c5110a2a017a08ec0f312b6096a08cc4d909ca017a089c19509d104061f484c9018d03de210815881e70b4c078c35301f903be0bc8001012e0884063813e812b025448c40e786962aca06fc21b06ad0376042818e815b1f4c3ca80ad0f49035e53c8b4905c62d1a06ac88310fe046443c40cb81960354571833d15a10356198833315ad032e0e88ae4804b21e4044823310f9004e01280128073009401c40c9804a06d2063c0250b59030e012850e817f009407940b7804a044a058c025053100ee012803a815f009418e409d804a103204dc0250429025e0128494810b00945ff4077804a2f12038c02517a5017e012853880bb009409b4053845a05dc0d981f6804b009431c84be808b0f7421e40358e2202ba012c8c3008a00d416888c3004a011617482e1130900962b48025141211ec4f2402592ce15a401289b507f206c40b4403593f60bac504401586160a4a009c2870ab6044a004c0770e2a1994009816f02da005400486ed098e035405f870101121a3429e80ef035d0026332801504ea1aac13686f100ee1c54004858d0109002600a826d0de205bc009816d00e619940f0817b163207ec58b81c5138209d435580eb027a01dc38a865900be002417a828502c616bc2b5832302a2031406580c90e1a117c346870100e2026c592808909420f5c2f382c3057e2c7200ac0770e2a004c039866503c2017c0c8800902da1bd40a48543052e17642e885af002a1bc401a8211099a0c8c12c80530e1900d603b8715002601cc33281e100be0a140b7816d0dda131c38083b7006a01740e78c41096a08ac06180cd023a1a341318045147d017600980730cca07845798197147500d60b6816f0dda131c38083b70b5e1c5432c807300be0a141f883e102c62c5c58c8151038a098c22f856b01860274096808909562c94243805d0942025a00ac03504e21c1400a86aa80ef01dc33240138cca004c38a807788a61c3413b86f504f601dc35540138cca1b3c009816d01ad004e00983190e19004e386801300e60364355401384ea004a03bc54d00e60c6402b8290809705d400f859f0b4e16842d585730aca05f4108804a80e301dc21a847e801319940388008810b04f41d0836080e30c3437c4061872e0212004c061001211dc26b406184ee01cc332800903d2018422e827b028e1ad2030c0610cc9012e21582c10095018603082770012004e00986f480c3002438a80d900e5004e03981e908ba051a004c009002601843328709016e02c4038826d0de101c6395827300e102c603981e5016102de03986b3027600d413686c90d6a039c0f2892680c3199400980b7018e09dc03086aa818f0984009827d08a61c3205bc0090e1101861b38714802709d405b870d0012004c33c809f0cd5004e0098061013e09ec3c4406184f61d52009c07300be05bc0b680c70e120ecc0a5854101ba1cf406f871908c2004c26386d30e860f34030860901e205b408081a1034a10d4414875081bb0e5449340c780e6031c3a5875f0a860ee423082970ba216bc07b86d501ba09c439b40dd82da310425c8785086e06fa063c09f0de902de03982750cca079437a401380e60a140b7816d098e03743a18751096e2cc44a240098e1a114c009800880e301cc355813d0e2a09f437a803503ca1c1400ac38d0bb500263558715002a00241ad80b70d1a031c1ac80890dfa128c0568adc8027199413a86f504f61c5403981e502920fb400982db0a860a4414b85d90ba617cc31686f904e201cc3ee854306d60ba45ec85510e6613ac29d403d880a257a01cc03d007100660388018836b106c1ba400b801611b20d6c00b079106ae0058bda8347002c2bb419f801610b20ccc00b092d065600583d481e7002c079418d80160d1a055c00b015505ae00581c682bb002c445415b801611c20a1c00b09e900660058018827f002c1f9413b84e609ec35941318a621212027c543009d04b60b7816d0b01041e0a081068253064c0ca40f783c20fea051c0f70145008601084f682470ffc0d6411f8776134208bc54f05c9045600581cb00e60ada083c5410c7504162a085de82070e741324101836e07e207ec1550b4503ee0338ae915ea068451340f582b60f42077c42503e5039e077839901cd03be35f837f0d85039e1c6877881bf13ac27784f10e8d03760b7816d049a014206bc439037d03560b7816d0492014205fc16f02da088a03bc16d035d01ce36c80bf00ee012406a80730622037433e40778db201dc024866480ef035c36786d9187e14cc47a86ed0db202fc03b86f5187e05b40eb81230a5219345ef8713185608b4386868d0112152c247860d037e18cc4964077817e052c06b86d900ee037436b816d081608b40de407380e605b4326876280ef07c403b40bf817e1c2206ec16d0c99035e36c816d0c9a1b64039804901ae037406a867d06221d8a06ec6d902da012458f870d03de199206bc6d9009202fc0b687810cf207bc58f80d5817e1b6403980d701aa19e206bc0bf0db201cc18d83130ebd0356187866e818f0fc41f084b080e701cc23981dc817f1b640b6864d187e14a40eb812307a202fc1d184d6817f1b640b6864d187e14a40eb8123017e0f4428d83ac817f) (ReplayFast.packedGroup 6 0x21043dd88a910e60594455405b8182218a025c05b0095015e3ca87cf024e1f52025c93700ae07fc0d384110062048c025413f810a11d204dc09b100504de04488530fa622e40b289188247048c1fe83f91721005647d8919002a2422099c39d0736211a094c39b073a0e0c4334121923a0dfc48a411b922e0e5c42941038b72040a07dc38f073a215a066c383073a219205fc869070a219201ac92b0fb62164499803511e502d6115888511061ebc435845d05f102be057801080c322e44298919122e01843e940b3923a22e4429891901b21f4a058c1370b21019e0c280cd017e2ff202bc1f50bf22b8419b8ad48087023c41f87b91146229c1b388948053010c1ae804300ce070411880fb011e010c02b823100ce070423b80b1016602d40b381ab0b4a00a2058c0670422015c02180b106f208c403381c110fa10241ad88828223051c0a88219152d03ee07d802480af114c02b40fb811e00241318ac280af010c1ad80fb00ce07040218231011e147c5618173033607740dc81e303e60c5c02b83af154903ee03381668163053c4158110814f0224480823311bd028604488fb0466236a033c0430462023c03381bd01420094052c0e90f5d028604780091586130c20b818c80ab04ec5614051804a277a021c04306b201540e0805100aa010c2ac811b090a11942338447069e07dc169409796ee2a341768b6e80ab10e421a805500862ebc20084810ab210bc099828b011e0024225818d0276025a02ac43500862ebc20084810ab2023c004842f074e02840fd84530896063405b864d01d200240ef81e5033a01543da87bf0f221f043d881450351028624080b1027e05d2028c05103dd027603d8a5280a32ebc021c08f001202842aa80fb0382029c228844b022604a40e9828b00a2010c2488121025e05740528269013904a607d8172814f03ec0e0808f04ee09b413a8053014e1eba07dc4350141029e444887b110603ec41c40a1814204a40e081ef011e00241908121014e098c1144129887204a40f780a08253028404780090ab6100422581bd014e04ec4b540a1825205ca014cb4116362d1457a80a1082200a2094c08f087203a40fd812903920de40c3819d83f2067417681fc833b284c0ce8a728253114c047827504da04a410ac7bb0f461f0408387b2830f166c3da417382ce11dc11e821507f2089c0c38172844f16842b2842908222c9c59482ed14e50836083887682131ed408487ba835711a40d541fd9496067459441f9968229240ce8b2683a7074c4ac419b8a561efa07dc71104c9019e07d812900ce066a074cbf501d22d0a038c13b00e1079e20c84fe83c3089c44d41d383a6206c117881683a708ec11a88d881db117407640a5814a08320e4c1c903ce2d9a09bc319026d02ae05582fe80b301641c881e0834f07f40e9410b834e07e4085828882f70c2c18c87f082ef031c008410382062182085c2f104cd0176086810b00b9029e0448237011221e411c8800814b029405340cb82ee032c1a0817a848321ec1478882846f090411b422b8f5e221418d8882840b0814115428f9112041c41c428995220ba45be4285850a0c6418587d0850b1f6c186890c8507160c213813684ff13ec4b1423f96922bdc5ad82dd158d07be0f7880110fa08fc0444237846e205a0d9c28b036505962a28164808b0f940224279908622b44548107112d09ce0aa82ba81330fa414f40238132008a135c2bb044b108c07e4097812e0892131c4c3098a06320d4c53d04c5002e024800a817f053c05f40478352011a0d5cc3f0355068e1ed81a282b701240ad41c78a8a071a132c1410ca901260248008827f113c224808f001204fa042c1790109008e153802284c708e42c44047803e011a057c441015d09863db8882838b07141cd8868839f2ae40e2886081af073c06b8b5305ce29f211ec56716d908c62ad8a3083cb15ec44c87b903ca21c2113c8210476220a111cb5714b606a458641f9834e2e6455282e71709069e0fc81a682f70cd40bd8b8c84431204241841903bd08562b18afe8393079c0e482ef1505029e053805c8427155427441a5834a220a108c57d042507ee5a18b4105da29da0e4c1e716d507161ce83a11291065e1ab81be8327064c5228b21032e2be20bbc80702ee2cd406541a783f62fdc0e24029885218a4014412980ce2bd4514819d15d5019e03381290352069c51a4193839228dc0c98a2c841f0aec169420786e60cac0db408580020212100c1b7040e0ca20fdcb8517ee2a520f9c39503e507e617782e105d62a3a029c053185107de00682c883e70e84420406980d20b220f7c089048208f440d41e784fe2dcc1768a88807300e40d841e3908a20ec119883c83c30dec43341df851604fc09d8097019d00960128089047a142a0eec891114208cc45741d1882e13220e7c0d705da0b7c53d41cd844e07342938533176d073609d822681ab035444441c98352067457741c78a8e14f44a64175880602c425540718512017c0388174838b0b7c54f41b78a06155a0d0c1a1018d04c62928130836b0d641ad825c836704ec02f41b185a60d4c49241a5881621f20d0c355099101ce23481cb00e60a342aa819500bd05f65388157152105ee19f80ca82ef032c1a1880682eb13f409f416991f62474327891682c718342e08089104e))) (q (q (ReplayFast.packedGroup 6 0x15e25e8407050600c418182cd012a01b2026c033002e005420384570886026425e80f9075e0eac003856106a62a62019c01506b200ca01bc24d087606fc15c80850f5100ce00a851b04f600fc058822d012601a411180ad04aa042200ac01705a20052016c1bb04960c0c0268022804f2d5c5a982e914f9008e17f8301006e14d200fca4316a200cc5ac8ac716b62d4c53e8af7167e0fd40114015807e005400f802d06b6015c00e80b5002e101c15c835b0516001c00180f70316080c1f283550b1e030c54c827b004e018202bc01f002a072c01f8017080e0ae41ad800503da02c40aa8b390ae22d4c5638b5b00562bda016c01504b1007e00a825e8037015c5d1833b15b5005600b84070572001c001803f037e005400d824b06aa09ec25e898d08ae163c04c8443031e2a6430e8561010e0d6c1d5401b802a005c20382b9037e05e4000800704b6086c0bf821f04f612f44c684570132110c063855f0a760cb44b882cb079e0bfc142801e802b005c20382b9037e001c001803f002a092c00d84570b1e02640c7820b001604ac280827c8037101c15c81bf02f20004001801b0a6a063c210812c804f024c046401b880e0ae400281cb0a2a146c0aa80f50ae20a0c0498b99161a2cec5d4802b15b5005600b8407037e00fc116825b176205fc00d84bd131a115c04c827d0a0206dc09582a9075a17a44b880a30029006e0bc8001002e00fc116801b011204dc28d82cb004e00b4055839d10aa1ff4093884e815702b403eca4500fa29fa013c345069e02c401340a3825202365ae8acb06762d8202bcadd174a0cd45d4401f80ae007a013ca4315ee2d440138b58803f290c57b8b5116ae2cfc5a98a7d16aa007c01980bc80af2d6c5ab833316a900fe4aa80168063002404c825701560a0a00cc0190609006e12f825b037e087c0bf801b0259005e0478016805b015c3e94017802e00b4018803f04ea139c200825709b606ec4c681d912e2035a01fc4e700220d3c26d84010886095c04c808d048a00fa046c34f08d609f40518a9908660eb4085402d806214b400b803104ee00b427385a8811705ec3fb830d128500b613b808f00620d6c00b843b037600c412d80090aa611342008431028606cc21d80bb005a146c08a8065803604fa01fc287053a00ea018c03f0062005c2008275008f095c1d7810a807f023c00b803f0062100412b80d6807f00c400b84e709b6005c01881bb001200440d18970807702640e88176806309dc047827b0062005c27384011006105412c8417051604b2018c51b0062092c0588093017602b2018c017087606ec12d80d30162024c52d8aa516ae2ccc5868031008d005e00b8bdd002e00ec13a827704da00fc0da8247049200fc02081af05a60d3c1354041911220e443f839f100224c404487af1072222443d853d027a010201fc1bf05a60d3c11280cc8077005c5ee80170076093c123803f035e2ed4169403f802e00ec127824704a609dc13a826d045a035410a403b802e00fc0458065011a2f3c13a829b04da09dc2c7803b0316017e0d7824080770a1c122803b037d00fe01f815100bd01b6115828304e606ba02fc03f002e09d413b805f04920b4c5da81af01f5017e01f801704ee09d4136858f04fe0b4c03681af00be03f41a580c080db0b4c135834b017601b201fc01701ce0b4c0668155050500d6044803501e6071c068828101d600fc09e80ed1042237c497890b0972031427883b912a503b6076810702c5039e0df8191002e09dc13a827f05a603340aa80e70181035606a808881f709b412040f181e2220a079c84b0ffa16f442b40ad95b601a4056409381f6046a036c23f00da170c04987ae80db08fc2e1806d0f5d03c643f87af1112192c1c880da81db05041e640b381662b2a068c8d7103216f447840cd848a065a060c0bb075e032c0e7812280bf20042bc80c104f2033402f87ae819b21b4060820d106d01a65ab8aa500f6296a02fc1e901d900fe3e587950b7a1f6200bc01706b6017c13f805f002e163c0348017007e06fc066403f807e033400b40b3944201ec535409383fe01ec088403f80be026400b8093007e0d3c2da817900020b4c1ab80df043a02cc06b813f05fa0172059c27d017606dc19381390165024e00b817f08d501a60af8be905a60d3c034809280bf005c02f80cd86b2097a02fc0170aa6113422a851b0a2e144413d81bf02f200040b6835908d605fc10f81b300be006c0a98369026d01b60a2806c812b06fc126835680df16e40668102809b06fc1258356809722845ec8892802f023c026809501e2005c0df803f92e20b4c01f842302aa05fc08e4017802e00740aa82d301a2012c0eb81d9069601bc49240d185a605545e6842315662ed4079835501a103c604a80e3021e06fc4b8817f03020b4c078825a821f038c12f801d028e0f640794095821e08fc0a881bf050602540aa813905a60d5c1a5824b049a0d7a0a8c28302a208aa0aec23f03aa0252087cbd5021e04fa0abc35705a5051e1698353028d05460aa820f035d02d60d780b4828f09ac0ad83e501f9051603d817c827f04fc60e8b56827f085c53c82eb14f904562f28114824b229c45188a50f722264197883e822b056c0eb812f040a0452036ca2b024a293a02fc13f00bd0066036801882472e140ab8b0c8183) (ReplayFast.packedGroup 6 0x20403d8013094a29d4533802b1535009603f80cd05a50076012800d087206fc0bc8001026212b42288009069e030c15c82cb000600742ad824504de11a406e401d837e08b4004825b03060a940c683250756009c13880bf0039009e03e8076804b0034256844b08a200241af8439037e04c428f8159023e119c0378ab3048a086c169816b05720234002800704fa0b6c29d83288043021c00ec069009d00360068021004a09ec22982770a2e113428d85150a2200741ac82d106ba02ec0f6815c803b10040048027082a026c00e81b300a10096010800d0012009416784db09aa13841ac8177050e02d2012c2d10802112c2178483090200a40f3822100b22fe409781cc80430084019800d004a014c1ad888303da00e2010c00d00a609d413b8020807321f4115809e806700e4019827104f609d4006802500a60d6411587af01d2078408b814b079a182c316803d0b6201a201ec11706f2012c0f68926807300cc13a800d00a6010a019c00d00a6002401982770a2e113422a85150226010a019c039007a0034029802506b2049401987ae807b0034029804300730034029802080670ebc02f402588a600940598025093e0034029803304ea112c2298451009a0d6401e848d092201cc02281d301d21f043c881050f750096004800d08a2114c225803304ea014c058803906b6053c012805501ca019c0544025804a03a40304039801200340588053006609d40214033801a00cc1ae845306b6014c25683af018100ce225845308a2003402981310072132c2aa835900e612141d7809d08ce0b2c1308033014500e601c804d88a612b201cc009001a02c40298039008707bc0524039801a014c229802184da2ebc120400d808200e40108275001a02ac005400d80420034138827500721004020800908960d6c217843509061204036818d04b20a2c0d980b7033e038c1d582d10196024a010c03900820084055806a804300e40208009089601b40048039085e06342408483001a112c200804101c610d42178009004209f4038825880430d6c136824703ce0ebc16880430042064c05b80cb039d00e601c80410166003201cc00d008200e413a835d04e20d6c1aa80bf045a018c0418261030e05542d2804d0111020e0278c3d081207ac0a4809480c708b40278093034a004c0b885c3120e018c497404188a6010201cc03904fe00e4006800b053a091c1298287002e101c04c858f0342115a01cc00d06b60d5401c83af005f08b413e8207005e01de034808280bf04cc034403984da091c13784690312017a006c0390082003403b80ab89ba17f203bc00d00720104035c00b050e02ba006c0390082003413a804984fe002a006c0390082012426f800d080e00e422b8443131a002c143811880930034203803908ae097412f828b053a031c10f8049035e02aa020c2770a2e002a01cc00d080e112c01c84350aaa010413a8131090a01cc23384650572000c0c58359035e098411681a4808300e421a800d06b2101c225813100e6155424284650572000c0c581af12aa119c22983af04c200cc0564039801a0104168803904be058412f855b04ba003420380090572000c137819908d20b2c064835e808309d412f4039801a0024203825d08a60ae41d78003019e05641f28469031606bc25d80408027297c554807b16b5003600b844b002610d42aa8039090a119c0d8800d05b6042a01cc01700260d6422983af0ade043401c4013802e112c2298451001212b412e825f051604ec13a855b053602ec035842f090201dc0c6819f00260eb406583d1039e01a43e9406b84be09d4136801708a601ac0b0801708a6097c13a826d017601ac25680c506bd01ae1d7806b05a60aec0d78040819f1564228818d085e0662059c35d095901be29a813500dd01b620284dd03b6120c240848d02ea06cc1438258805f0e0401740618f621ee43dd87b50f821efc0cd84b9029a0ec2021c3af042a01b40e78061008501b609981d501b602cc1a1806c80fb073c55c81c480d301a4030c06100f9033607e806e80f305c403c40c984060b52062c55b050e04c413782d3019211a4163834b0316032c0d7887e809f013c3ec40c3887206fc098851f00fe0b4c0c6834b093a2ec428680de818303c40444093817e024a01cc555086a12141698467007100de07f8131006d02fe05f8917073624ba05fc38f072a247205ec0bd12160c343ec40bd862e013a05cc961012902d6200817700620a3400e89e68127024c48b40b188a2112c21a8195042502ae442888910d620e406c87ae8153255404ec2d3057600a2043c09d010d028e5c98a5b161a0f1c5d3409d871e0e0c1cd894a809f1f3c3ef804f0f9902564978901017223c2049c91d11d6013c47d40238b7e008a024c049034500e629b8038811b0cac100405982de03ba017c02f00b202fa043c121122d01fe21882d3084606fa037c157037d0066162801880db027454a4061810201fc50b4057859e070a026c889110221f432580a8808b0f9426180ce807f07bc4128bf2806704cc0e74027958201140ad4015959e2ddc58082dd16cd002e00a83590015006e3ef893303e2241a005c017002a00cc25e8057009a009c00b8015006600fc02b804d045a026425e84070572001c00d8087001625c200dc27d02d2307c037832d0035)) (q (ReplayFast.packedGroup 4 0xd6c01f81c88007003400280410002209428d82770392029c4c08069071e0282000c00500121454288800d008206f404281ad08aa146c226810b00ca05e40008085036602dc0c7805b0006003c00c4005801a001c2bf800d000a09440038049080e10ec2aa8036800f0034002843b0386001426f800d000a10ec00380170385001e0068005001202c4126843b06a60092002c007000a1462003c007001a15fc00280110016035a008c013001a001c02b857f000a005400d809700220d6c0e184010061006e4b8801b02aa022a00ac013001a001c0de81790002001400a835b06aa070c2af803b104a25c200ac00d0afe004400a840f0391006e0b8801a8027003400280070afe2ebc13a81c30802011a008c03f12e1002e22280110385001e002800d095a002c1278005002e0b4400681bf02f2000416584bd001609d41368245053a008c003834f05f60f8c0804007850600d2002c00d0872070c00e835b001a092c12784390896114407180e106aa009415c82cb000a001c13885130041001e127802e800b00140df81790002092c12780d3095a08b41bc83af00ba09c40038155005a090c2568093009e004c61e81490812233405c4013802601e40484007800e0824002807505b6072c02780bd003e009c51e8a2b143a004c0158a56804f) (ReplayFast.packedGroup 1 0x478009001a001428b844d08aa145402080010876044a000c005008200342bf80050082146c13b80010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17056 : (runProg 6 (evenMask 217) (s17056,get4 s17056 0) p17056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h86 h88 h90 h94 h100 h102 h104 h106 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u94 (R u86 Z1111 86) 94) 118)
  have u82 := (R u118 (R u94 (R u86 Z1120 86) 94) 118)
  have u70 := (R u118 (R u94 (R u86 Z1122 86) 94) 118)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17056 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4923 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1273,(R Z6574 u104 104),Z1273,Z1273⟩,(R u118 (R u113 Z2568 113) 118),Z3735⟩,⟨⟨Z372,(R (R Z5229 u26 26) u90 90),Z372,Z372⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6958 u70 70) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u118 Z2886 118),Z4042⟩,⟨⟨Z693,(R (R Z5538 u26 26) u90 90),Z693,Z693⟩,⟨(R Z2025 u104 104),(R (R Z7231 u82 82) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3165 127),(R (R Z4398 u26 26) u90 90)⟩,⟨⟨Z950,(R Z6068 u70 70),Z950,Z950⟩,⟨Z2352,Z7744,Z2352,Z2352⟩,Z3418,Z4710⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4975 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1382,(R Z6744 u68 68),Z1382,Z1382⟩,(R u113 Z2635 113),Z3823⟩,⟨⟨(R u1 Z426 1),Z5267,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1659,(R Z7015 u70 70),Z1659,Z1659⟩,Z2976,Z4116⟩,⟨⟨(R u79 Z743 79),(R (R Z5575 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2107,(R Z7316 u88 88),Z2107,Z2107⟩,(R u63 Z3238 63),Z4452⟩,⟨⟨Z978,Z6156,Z978,Z978⟩,⟨(R u38 Z2368 38),Z7814,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3489,Z4750⟩⟩,⟨⟨⟨Z146,Z5069,Z146,Z146⟩,⟨Z1414,(R (R Z6794 u68 68) u88 88),Z1414,Z1414⟩,(R u118 (R u113 Z2727 113) 118),Z3874⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5428 u26 26) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1789 u36 36),Z7067,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3051 127),Z4172⟩,⟨⟨(R u15 Z762 15),Z5752,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2155,(R Z7502 u88 88),Z2155,Z2155⟩,(R u63 Z3267 63),(R Z4528 u106 106)⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z6239 u88 88),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3575,Z4783⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5174 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,(R Z6873 u68 68),Z1447,Z1447⟩,(R u63 Z2826 63),Z3984⟩,⟨⟨(R u108 Z601 108),(R (R Z5518 u26 26) u90 90),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u38 Z1926 38),Z7160,(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u108 Z3114 108),(R Z4344 u106 106)⟩,⟨⟨(R u79 Z794 79),(R Z5990 u68 68),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2295,(R Z7563 u88 88),Z2295,Z2295⟩,Z3317,Z4636⟩,⟨⟨Z1188,(R Z6362 u88 88),Z1188,Z1188⟩,(R u113 Z2529 113),Z3639,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4952 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u90 90),(R Z6604 u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2594,Z3758⟩,⟨⟨Z379,(R (R Z5234 u26 26) u90 90),Z379,Z379⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6978 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2932 49),Z4062⟩,⟨⟨(R Z697 u30 30),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z2032 38),(R Z7256 u82 82),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R Z3200 u30 30),(R (R Z4406 u26 26) u90 90)⟩,⟨⟨Z965,(R Z6088 u70 70),Z965,Z965⟩,⟨(R u38 Z2356 38),Z7755,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3437,Z4718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4980,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1392,(R (R Z6752 u68 68) u82 82),Z1392,Z1392⟩,(R Z2670 u36 36),Z3831⟩,⟨⟨(R u65 Z452 65),Z5307,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7021 u70 70) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3012 u106 106),(R (R Z4133 u26 26) u90 90)⟩,⟨⟨(R u79 Z747 79),(R (R Z5580 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2131 u106 106),(R Z7336 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3250 127),Z4468⟩,⟨⟨Z982,(R Z6182 u82 82),Z982,Z982⟩,⟨Z2390,(R Z7829 u104 104),Z2390,Z2390⟩,Z3496,Z4764⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5088 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1427,(R Z6819 u68 68),Z1427,Z1427⟩,(R u118 Z2781 118),Z3879⟩,⟨⟨(R u15 Z529 15),(R Z5457 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1817,(R Z7089 u88 88),Z1817,Z1817⟩,Z3068,Z4186⟩,⟨⟨(R u15 Z766 15),(R Z5849 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2214 u44 44),(R (R Z7524 u88 88) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3271 63),Z4536⟩,⟨⟨(R Z1048 u22 22),Z6248,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R Z2477 u44 44),Z3589,Z4810⟩⟩,⟨⟨⟨(R u79 Z335 79),Z5189,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1480 94),(R Z6895 u70 70),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u127 Z2841 127),Z4000⟩,⟨⟨(R u15 Z620 15),(R (R Z5524 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u38 Z1933 38),(R (R Z7174 u82 82) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3119,Z4360⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6002 u68 68) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2319,Z7646,Z2319,Z2319⟩,Z3324,(R Z4656 u106 106)⟩,⟨⟨Z1192,(R Z6386 u88 88),Z1192,Z1192⟩,(R u113 Z2534 113),Z3649,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4962,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,(R Z6644 u104 104),Z1341,Z1341⟩,(R u49 Z2598 49),Z3762⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z5246,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R Z1627 u30 30),(R (R Z6994 u70 70) u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u113 Z2947 113),Z4072⟩,⟨⟨(R Z719 u70 70),(R (R Z5565 u26 26) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2039,(R (R Z7277 u82 82) u104 104),Z2039,Z2039⟩,(R u118 (R u94 Z3212 94) 118),(R (R Z4414 u26 26) u90 90)⟩,⟨⟨Z970,Z6106,Z970,Z970⟩,⟨Z2360,Z7767,Z2360,Z2360⟩,Z3454,Z4734⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5008,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1400,(R (R Z6763 u68 68) u82 82),Z1400,Z1400⟩,(R u100 Z2683 100),Z3854⟩,⟨⟨(R Z483 u26 26),(R (R Z5418 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7039 u82 82) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3016 u90 90) u106 106),Z4140⟩,⟨⟨(R u79 Z752 79),(R (R Z5584 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2141,Z7361,Z2141,Z2141⟩,(R u127 Z3254 127),(R Z4488 u106 106)⟩,⟨⟨Z986,(R Z6200 u82 82),Z986,Z986⟩,Z2401,Z3545,Z4771⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5107 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1438,(R Z6842 u68 68),Z1438,Z1438⟩,(R u118 (R u86 Z2792 86) 118),Z3883⟩,⟨⟨(R u79 Z557 79),Z5501,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7131,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R Z3094 u44 44),(R (R Z4200 u26 26) u90 90)⟩,⟨⟨(R u79 Z786 79),Z5918,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z2275 108),(R (R Z7532 u88 88) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3292 127),Z4546⟩,⟨⟨Z1154,Z6270,Z1154,Z1154⟩,(R Z2504 u104 104),Z3614,(R (R Z4818 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z5215 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R u127 Z2850 127),Z4020⟩,⟨⟨Z643,(R (R Z5528 u26 26) u90 90),Z643,Z643⟩,⟨(R u38 Z1942 38),(R Z7185 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u63 Z3128 63),(R (R Z4374 u26 26) u90 90)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z6032 u70 70),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2343,(R Z7660 u104 104),Z2343,Z2343⟩,Z3355,Z4676⟩,⟨⟨Z1202,Z6454,Z1202,Z1202⟩,(R u113 Z2538 113),Z3684,(R Z4876 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4967 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1367,(R (R Z6731 u68 68) u82 82),Z1367,Z1367⟩,(R u113 Z2624 113),Z3773⟩,⟨⟨(R u1 Z414 1),(R Z5261 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1631,(R Z7008 u70 70),Z1631,Z1631⟩,(R u113 Z2956 113),Z4098⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z2046 38),(R Z7307 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u94 Z3222 94),Z4426⟩,⟨⟨Z974,Z6136,Z974,Z974⟩,⟨Z2364,(R Z7799 u104 104),Z2364,Z2364⟩,Z3463,Z4743⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5059 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1404,(R Z6776 u68 68),Z1404,Z1404⟩,(R u100 Z2692 100),Z3864⟩,⟨⟨(R Z507 u106 106),(R (R (R Z5424 u26 26) u90 90) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7050 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u63 Z3025 63),Z4160⟩,⟨⟨Z758,Z5730,Z758,Z758⟩,⟨Z2145,(R (R (R Z7404 u85 85) u88 88) u104 104),Z2145,Z2145⟩,(R u127 Z3263 127),Z4500⟩,⟨⟨Z990,(R Z6210 u82 82),Z990,Z990⟩,(R u63 (R u15 Z2421 15) 63),Z3553,(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5112 u26 26) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1442 u90 90),(R Z6862 u68 68),(R Z1442 u90 90),(R Z1442 u90 90)⟩,Z2806,(R (R Z3919 u26 26) u90 90)⟩,⟨⟨Z586,(R (R Z5510 u26 26) u90 90),Z586,Z586⟩,⟨(R Z1918 u102 102),Z7151,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u108 Z3107 108),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨(R u79 Z790 79),(R Z5966 u68 68),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z7549 u88 88) u104 104),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u127 Z3298 127),(R Z4624 u106 106)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),Z6292,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,(R u113 Z2525 113),Z3618,(R (R Z4822 u26 26) u90 90)⟩⟩,⟨⟨⟨Z359,(R (R Z5222 u26 26) u90 90),Z359,Z359⟩,⟨(R u94 Z1542 94),(R (R Z6949 u70 70) u88 88),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2866,Z4034⟩,⟨⟨(R u79 Z659 79),(R (R Z5534 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2001,(R (R Z7211 u82 82) u88 88),Z2001,Z2001⟩,(R u127 Z3153 127),(R (R Z4390 u26 26) u90 90)⟩,⟨⟨Z917,(R Z6050 u70 70),Z917,Z917⟩,⟨Z2348,Z7677,Z2348,Z2348⟩,Z3395,Z4694⟩,⟨⟨Z1235,Z6536,Z1235,Z1235⟩,(R u49 Z2545 49),Z3718,Z4899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4924,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1274,(R Z6576 u104 104),Z1274,Z1274⟩,(R u113 Z2569 113),Z3738⟩,⟨⟨Z375,(R (R Z5231 u26 26) u90 90),Z375,Z375⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6972 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u118 Z2896 118),Z4044⟩,⟨⟨(R Z694 u30 30),(R (R Z5539 u26 26) u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z2027 u104 104),(R Z7235 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3166 127),(R (R Z4400 u26 26) u90 90)⟩,⟨⟨Z952,(R Z6070 u70 70),Z952,Z952⟩,⟨(R u38 Z2353 38),Z7747,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3420,Z4712⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4976 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,(R Z6747 u68 68),Z1388,Z1388⟩,(R u113 Z2636 113),Z3827⟩,⟨⟨(R u65 Z441 65),(R Z5294 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7016 u70 70) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2977,Z4120⟩,⟨⟨(R u79 Z744 79),(R (R Z5576 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2108,(R Z7317 u88 88),Z2108,Z2108⟩,(R u63 Z3247 63),Z4456⟩,⟨⟨Z979,(R Z6170 u82 82),Z979,Z979⟩,⟨Z2377,(R Z7819 u104 104),Z2377,Z2377⟩,Z3491,Z4751⟩⟩,⟨⟨⟨Z152,Z5070,Z152,Z152⟩,⟨(R Z1420 u26 26),(R (R (R Z6799 u68 68) u88 88) u104 104),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u118 (R u113 Z2731 113) 118),Z3875⟩,⟨⟨Z512,(R (R Z5429 u26 26) u90 90),Z512,Z512⟩,⟨(R u100 Z1796 100),(R Z7083 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z3057 127),Z4174⟩,⟨⟨(R u15 Z763 15),(R Z5820 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2156,(R (R Z7505 u88 88) u104 104),Z2156,Z2156⟩,(R u63 Z3268 63),Z4530⟩,⟨⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z6242,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,Z2454,Z3578,(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5177 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1464,(R Z6880 u68 68),Z1464,Z1464⟩,(R u127 Z2834 127),Z3992⟩,⟨⟨(R u108 Z607 108),(R (R Z5519 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u38 Z1928 38),Z7162,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3115,Z4348⟩,⟨⟨Z811,(R Z5996 u68 68),Z811,Z811⟩,⟨Z2300,Z7629,Z2300,Z2300⟩,Z3318,Z4638⟩,⟨⟨Z1189,(R Z6368 u88 88),Z1189,Z1189⟩,(R u113 Z2530 113),Z3641,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4955,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1285 u90 90),Z6616,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2595 49),Z3759⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z5236,(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6979 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2940 113),Z4064⟩,⟨⟨(R u94 Z707 94),(R (R Z5562 u26 26) u90 90),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u38 Z2033 38),(R Z7271 u82 82),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R (R Z3201 u30 30) u54 54),(R (R Z4408 u26 26) u90 90)⟩,⟨⟨Z966,(R Z6090 u70 70),Z966,Z966⟩,⟨(R u38 Z2357 38),Z7756,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3449,Z4720⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4989,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1393,(R (R (R Z6757 u68 68) u82 82) u104 104),Z1393,Z1393⟩,(R Z2671 u36 36),Z3832⟩,⟨⟨Z459,Z5308,Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7026 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3013 u90 90),(R (R Z4134 u26 26) u90 90)⟩,⟨⟨(R u79 Z748 79),(R (R Z5581 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2133 u106 106),Z7340,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3251 127),Z4470⟩,⟨⟨Z983,(R Z6186 u82 82),Z983,Z983⟩,⟨(R (R Z2395 u102 102) u106 106),Z7839,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3498,Z4766⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5102 u26 26) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1428,(R (R Z6822 u68 68) u104 104),Z1428,Z1428⟩,(R u118 (R u86 Z2783 86) 118),Z3880⟩,⟨⟨(R u15 Z531 15),Z5461,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7091 u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z3071,Z4188⟩,⟨⟨(R u15 Z767 15),Z5865,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2217 108),(R Z7525 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3272 63),Z4538⟩,⟨⟨Z1129,Z6254,Z1129,Z1129⟩,Z2478,Z3595,(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z5208 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1499 u85 85),(R Z6897 u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u127 Z2846 127),Z4006⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5525 u26 26) u90 90) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1935 38),(R Z7176 u82 82),(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3124,Z4364⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6014 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2326,Z7648,Z2326,Z2326⟩,Z3325,(R Z4660 u106 106)⟩,⟨⟨Z1199,Z6416,Z1199,Z1199⟩,(R u113 Z2535 113),Z3675,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4964,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1344,(R (R Z6719 u68 68) u70 70),Z1344,Z1344⟩,(R u49 Z2610 49),Z3763⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z5247,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1628 u30 30),(R Z6995 u70 70),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R u113 Z2952 113),Z4078⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2040,(R Z7282 u82 82),Z2040,Z2040⟩,(R u118 Z3217 118),(R (R Z4416 u26 26) u90 90)⟩,⟨⟨Z971,Z6108,Z971,Z971⟩,⟨Z2361,(R Z7778 u104 104),Z2361,Z2361⟩,Z3456,Z4736⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5010,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1401,(R (R Z6765 u68 68) u88 88),Z1401,Z1401⟩,(R u100 Z2685 100),Z3860⟩,⟨⟨Z486,(R (R Z5419 u26 26) u90 90),Z486,Z486⟩,⟨(R u38 Z1729 38),(R Z7041 u82 82),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R (R Z3017 u90 90) u106 106),Z4142⟩,⟨⟨(R u79 Z753 79),(R (R Z5585 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2142,(R Z7379 u104 104),Z2142,Z2142⟩,(R u127 Z3257 127),Z4494⟩,⟨⟨Z987,(R Z6202 u82 82),Z987,Z987⟩,(R u63 (R u15 Z2411 15) 63),Z3546,Z4772⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1439,(R Z6844 u68 68),Z1439,Z1439⟩,(R u118 (R u86 Z2794 86) 118),Z3884⟩,⟨⟨Z565,Z5504,Z565,Z565⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),Z7133,(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,(R Z3096 u44 44),Z4210⟩,⟨⟨(R u79 Z787 79),(R (R Z5954 u68 68) u70 70),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z7539 u88 88) u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3293 127),Z4548⟩,⟨⟨Z1155,Z6272,Z1155,Z1155⟩,(R u49 Z2509 49),Z3615,(R (R (R Z4819 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z5218,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6920 u70 70),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,(R u127 Z2852 127),(R Z4024 u106 106)⟩,⟨⟨(R u79 Z646 79),(R (R Z5529 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u38 Z1945 38) u54 54),(R (R (R Z7188 u82 82) u85 85) u88 88),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,(R u63 Z3140 63),(R (R Z4376 u26 26) u90 90)⟩,⟨⟨(R Z887 u22 22),(R (R Z6034 u70 70) u82 82),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2344,(R Z7669 u104 104),Z2344,Z2344⟩,Z3357,Z4680⟩,⟨⟨(R Z1204 u22 22),Z6460,(R Z1204 u22 22),(R Z1204 u22 22)⟩,(R u113 Z2540 113),Z3686,Z4881⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4968 u26 26) u90 90),Z35,Z35⟩,⟨Z1369,(R Z6738 u68 68),Z1369,Z1369⟩,(R u113 Z2632 113),Z3774⟩,⟨⟨(R u1 Z415 1),Z5264,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1644 94),(R (R Z7009 u70 70) u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u113 Z2958 113),Z4100⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2050,(R Z7308 u88 88),Z2050,Z2050⟩,(R u118 (R u94 Z3223 94) 118),Z4428⟩,⟨⟨Z975,Z6138,Z975,Z975⟩,⟨(R u38 Z2365 38),(R Z7802 u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3465,Z4746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5060,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,(R (R (R Z6779 u68 68) u85 85) u88 88),Z1411,Z1411⟩,(R u100 Z2693 100),Z3866⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5425 u26 26) u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1765,(R Z7052 u82 82),Z1765,Z1765⟩,(R u63 Z3037 63),(R Z4164 u106 106)⟩,⟨⟨(R u15 Z759 15),(R Z5735 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2146,(R (R Z7470 u85 85) u104 104),Z2146,Z2146⟩,Z3264,Z4512⟩,⟨⟨Z1005,(R Z6218 u82 82),Z1005,Z1005⟩,(R u127 (R u79 Z2437 79) 127),Z3559,Z4780⟩⟩,⟨⟨⟨Z300,(R (R Z5113 u26 26) u90 90),Z300,Z300⟩,⟨(R Z1443 u90 90),(R (R Z6865 u68 68) u104 104),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u63 Z2814 63),Z3974⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1920 u102 102),(R Z7154 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u108 Z3111 108),(R (R Z4316 u26 26) u90 90)⟩,⟨⟨(R u79 Z791 79),(R Z5968 u68 68),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z7551 u88 88) u104 104),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u127 Z3299 127),Z4628⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R Z6310 u85 85),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,(R u113 Z2526 113),Z3619,(R (R Z4823 u26 26) u90 90)⟩⟩,⟨⟨⟨Z365,(R (R Z5223 u26 26) u90 90),Z365,Z365⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z6951 u70 70) u88 88),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2878,Z4036⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2002,(R (R Z7212 u82 82) u88 88),Z2002,Z2002⟩,(R u127 Z3162 127),(R (R Z4392 u26 26) u90 90)⟩,⟨⟨Z922,(R Z6054 u70 70),Z922,Z922⟩,⟨Z2349,Z7740,Z2349,Z2349⟩,Z3397,Z4696⟩,⟨⟨Z1248,Z6540,Z1248,Z1248⟩,(R u49 Z2549 49),Z3719,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4926,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1277,Z6580,Z1277,Z1277⟩,(R u118 (R u113 Z2572 113) 118),Z3739⟩,⟨⟨Z377,(R (R Z5232 u26 26) u90 90),Z377,Z377⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6974 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2910 u88 88) u104 104),Z4048⟩,⟨⟨(R Z695 u30 30),(R (R Z5540 u26 26) u90 90),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z2028 u104 104),(R Z7251 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3177,(R (R Z4402 u26 26) u90 90)⟩,⟨⟨Z960,(R (R Z6076 u70 70) u104 104),Z960,Z960⟩,⟨Z2354,(R Z7750 u104 104),Z2354,Z2354⟩,Z3433,Z4714⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4977 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1389,(R (R Z6748 u68 68) u82 82),Z1389,Z1389⟩,Z2647,Z3829⟩,⟨⟨(R u65 Z446 65),(R Z5295 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7018 u70 70) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2989 u26 26),Z4124⟩,⟨⟨(R u79 Z745 79),(R (R Z5577 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2121,(R Z7319 u88 88),Z2121,Z2121⟩,(R u127 Z3248 127),Z4460⟩,⟨⟨Z980,(R Z6172 u82 82),Z980,Z980⟩,⟨Z2378,(R Z7822 u104 104),Z2378,Z2378⟩,Z3493,(R (R Z4754 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,Z5071,Z158,Z158⟩,⟨Z1425,(R (R Z6802 u68 68) u88 88),Z1425,Z1425⟩,(R u118 (R u113 Z2732 113) 118),Z3876⟩,⟨⟨(R u15 Z518 15),(R (R Z5430 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1798 100),(R Z7085 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u127 Z3062 127),Z4176⟩,⟨⟨(R u15 Z764 15),Z5833,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2189,(R Z7509 u88 88),Z2189,Z2189⟩,(R u63 Z3269 63),Z4532⟩,⟨⟨Z1038,Z6244,Z1038,Z1038⟩,(R Z2475 u44 44),Z3579,Z4802⟩⟩,⟨⟨⟨(R u79 Z331 79),Z5183,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1470 u30 30),(R Z6891 u70 70),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u127 Z2837 127),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R Z612 u68 68),(R (R Z5520 u26 26) u90 90),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u38 Z1929 38),Z7169,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u108 Z3116 108),Z4352⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5998 u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2316,Z7644,Z2316,Z2316⟩,Z3320,Z4640⟩,⟨⟨Z1190,(R Z6372 u88 88),Z1190,Z1190⟩,(R u113 Z2531 113),Z3642,Z4851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4958,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1286 u90 90),Z6620,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2596 49),Z3760⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z5243,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6981 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2943 113),(R (R Z4066 u26 26) u90 90)⟩,⟨⟨(R u94 Z713 94),(R (R Z5563 u26 26) u90 90),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u38 Z2034 38),(R (R Z7274 u82 82) u104 104),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R (R Z3203 u30 30) u54 54),(R (R Z4410 u26 26) u90 90)⟩,⟨⟨Z967,(R Z6092 u70 70),Z967,Z967⟩,⟨Z2358,Z7758,Z2358,Z2358⟩,Z3451,Z4724⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z5004,(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1394,(R (R Z6760 u68 68) u82 82),Z1394,Z1394⟩,(R Z2673 u36 36),Z3847⟩,⟨⟨Z472,Z5311,Z472,Z472⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7033 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3014 u90 90) u106 106),(R (R Z4135 u26 26) u90 90)⟩,⟨⟨(R u79 Z749 79),(R (R Z5582 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2134 u106 106),Z7356,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3252 127),Z4472⟩,⟨⟨Z984,(R Z6194 u82 82),Z984,Z984⟩,⟨(R (R Z2399 u102 102) u106 106),Z7841,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3517,Z4769⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5103 u26 26) u90 90),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1429,(R Z6826 u68 68),Z1429,Z1429⟩,(R u118 (R u86 Z2788 86) 118),Z3881⟩,⟨⟨(R u79 Z544 79),Z5484,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u100 Z1847 100),(R Z7094 u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z3082,Z4196⟩,⟨⟨(R u15 Z768 15),Z5870,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2241,(R Z7527 u88 88),Z2241,Z2241⟩,(R u63 Z3273 63),Z4540⟩,⟨⟨Z1130,Z6256,Z1130,Z1130⟩,(R Z2479 u44 44),Z3596,(R (R Z4814 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5210,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6900 u70 70),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R u127 Z2847 127),Z4008⟩,⟨⟨(R u15 Z622 15),(R (R Z5526 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1937 38),(R Z7178 u82 82),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u63 Z3126 63),(R (R Z4370 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6026 u68 68),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2331,Z7649,Z2331,Z2331⟩,Z3335,(R Z4664 u106 106)⟩,⟨⟨Z1200,Z6418,Z1200,Z1200⟩,(R u113 Z2536 113),Z3680,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4965,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1364,(R (R Z6721 u68 68) u70 70),Z1364,Z1364⟩,(R u113 Z2621 113),Z3764⟩,⟨⟨(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),(R Z5251 u106 106),(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104)⟩,⟨(R Z1629 u30 30),(R Z6997 u70 70),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u113 Z2953 113),Z4080⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z2044 38),(R Z7291 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u118 (R u94 Z3218 94) 118),(R (R Z4418 u26 26) u90 90)⟩,⟨⟨Z972,(R Z6114 u88 88),Z972,Z972⟩,⟨(R u38 Z2362 38),Z7793,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3458,(R (R Z4737 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5011,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1402,(R Z6767 u68 68),Z1402,Z1402⟩,(R u100 Z2690 100),Z3861⟩,⟨⟨Z496,(R (R Z5420 u26 26) u90 90),Z496,Z496⟩,⟨(R u38 Z1730 38),(R Z7043 u82 82),(R u38 Z1730 38),(R u38 Z1730 38)⟩,Z3018,Z4146⟩,⟨⟨(R u79 Z754 79),(R (R Z5586 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2143,Z7387,Z2143,Z2143⟩,(R u127 Z3260 127),Z4496⟩,⟨⟨Z988,(R Z6204 u82 82),Z988,Z988⟩,(R u63 (R u15 Z2417 15) 63),Z3547,Z4773⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5109 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1440,(R Z6847 u68 68),Z1440,Z1440⟩,(R u118 (R u86 Z2797 86) 118),Z3885⟩,⟨⟨Z567,Z5508,Z567,Z567⟩,⟨Z1871,Z7134,Z1871,Z1871⟩,(R u108 Z3105 108),Z4238⟩,⟨⟨(R u79 Z788 79),(R Z5958 u68 68),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z7546 u88 88) u104 104),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3295 127),Z4550⟩,⟨⟨Z1174,Z6282,Z1174,Z1174⟩,(R u49 Z2515 49),Z3616,(R (R Z4820 u26 26) u90 90)⟩⟩,⟨⟨⟨Z349,Z5219,Z349,Z349⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R (R Z6939 u70 70) u85 85) u104 104),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,Z2855,Z4028⟩,⟨⟨(R u79 Z648 79),(R (R Z5530 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1977,(R (R Z7203 u82 82) u88 88),Z1977,Z1977⟩,(R u127 Z3151 127),(R (R Z4378 u26 26) u90 90)⟩,⟨⟨(R Z888 u26 26),(R Z6040 u70 70),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2345,(R Z7670 u104 104),Z2345,Z2345⟩,Z3378,Z4684⟩,⟨⟨(R Z1205 u22 22),(R Z6466 u104 104),(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u49 Z2543 49),Z3697,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4971 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1375,(R (R Z6741 u68 68) u104 104),Z1375,Z1375⟩,(R u113 Z2633 113),Z3794⟩,⟨⟨(R u1 Z420 1),Z5265,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 Z1645 94),(R Z7010 u70 70),(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2961,Z4104⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,(R Z7311 u88 88),Z2083,Z2083⟩,(R u63 Z3234 63),Z4440⟩,⟨⟨Z976,Z6140,Z976,Z976⟩,⟨(R u38 Z2366 38),Z7804,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3467,Z4747⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5062,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,(R (R (R Z6786 u68 68) u85 85) u104 104),Z1412,Z1412⟩,Z2695,Z3868⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5426 u26 26) u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1783,Z7058,Z1783,Z1783⟩,(R u127 Z3045 127),Z4168⟩,⟨⟨(R u15 Z760 15),Z5748,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2153,(R Z7485 u85 85),Z2153,Z2153⟩,(R u63 Z3265 63),Z4522⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z6230 u82 82),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3561,Z4781⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z5114 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1444 u90 90),(R (R Z6866 u68 68) u104 104),(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u63 Z2815 63),Z3976⟩,⟨⟨(R Z588 u44 44),(R (R Z5515 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1922 u102 102),(R Z7157 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3112,Z4320⟩,⟨⟨(R u79 Z792 79),(R (R Z5974 u68 68) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7553 u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u127 Z3300 127),Z4632⟩,⟨⟨(R Z1180 u88 88),(R Z6318 u85 85),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2527 113),Z3620,(R (R Z4824 u26 26) u90 90)⟩⟩,⟨⟨⟨Z366,(R (R Z5224 u26 26) u90 90),Z366,Z366⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R (R Z6952 u70 70) u88 88) u104 104),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,(R Z2880 u54 54),Z4038⟩,⟨⟨Z671,(R (R Z5536 u26 26) u90 90),Z671,Z671⟩,⟨Z2016,(R (R Z7214 u82 82) u88 88),Z2016,Z2016⟩,(R u127 Z3163 127),(R (R (R Z4394 u26 26) u90 90) u106 106)⟩,⟨⟨Z941,(R Z6062 u70 70),Z941,Z941⟩,⟨(R u38 Z2350 38),(R Z7741 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3399,Z4700⟩,⟨⟨(R Z1259 u26 26),Z6556,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2550 49),Z3722,(R (R Z4907 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4935,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1280,Z6600,Z1280,Z1280⟩,(R u118 (R u113 Z2573 113) 118),Z3756⟩,⟨⟨Z378,(R (R Z5233 u26 26) u90 90),Z378,Z378⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6975 u70 70) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2921 49),Z4052⟩,⟨⟨(R Z696 u30 30),(R (R Z5541 u26 26) u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2029,(R Z7254 u82 82),Z2029,Z2029⟩,(R Z3198 u54 54),(R (R Z4404 u26 26) u90 90)⟩,⟨⟨Z964,(R Z6086 u70 70),Z964,Z964⟩,⟨Z2355,(R Z7753 u104 104),Z2355,Z2355⟩,Z3434,Z4716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4978 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1390,(R (R (R Z6750 u68 68) u82 82) u88 88),Z1390,Z1390⟩,Z2656,Z3830⟩,⟨⟨(R u65 Z449 65),(R Z5297 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7019 u70 70) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2990 u26 26),Z4132⟩,⟨⟨(R u79 Z746 79),(R (R Z5579 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2130 u106 106),Z7333,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3249 127),Z4464⟩,⟨⟨Z981,(R (R Z6178 u82 82) u88 88),Z981,Z981⟩,⟨Z2384,(R Z7827 u104 104),Z2384,Z2384⟩,Z3495,Z4760⟩⟩,⟨⟨⟨Z162,Z5072,Z162,Z162⟩,⟨Z1426,(R (R Z6803 u68 68) u88 88),Z1426,Z1426⟩,(R u113 Z2738 113),Z3878⟩,⟨⟨(R u15 Z519 15),Z5452,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1800 100),(R (R Z7088 u88 88) u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3063 127),Z4180⟩,⟨⟨(R u15 Z765 15),(R Z5843 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2212 u44 44),(R Z7523 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3270 63),Z4534⟩,⟨⟨(R Z1046 u22 22),Z6246,(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R Z2476 u44 44),Z3585,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z5186,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1471 u30 30),(R (R Z6894 u70 70) u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u127 Z2840 127),(R (R Z3996 u26 26) u90 90)⟩,⟨⟨Z618,(R (R Z5521 u26 26) u90 90),Z618,Z618⟩,⟨(R u38 Z1931 38),Z7171,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u108 Z3117 108),Z4356⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6000 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2318,(R Z7645 u104 104),Z2318,Z2318⟩,Z3323,Z4648⟩,⟨⟨Z1191,(R (R Z6374 u88 88) u104 104),Z1191,Z1191⟩,(R u113 Z2532 113),Z3644,(R Z4852 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4961,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1287,(R Z6640 u104 104),Z1287,Z1287⟩,(R u49 Z2597 49),Z3761⟩,⟨⟨(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),Z5245,(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104)⟩,⟨Z1606,(R Z6993 u70 70),Z1606,Z1606⟩,(R u113 Z2946 113),(R (R Z4068 u26 26) u90 90)⟩,⟨⟨(R u94 Z716 94),(R (R Z5564 u26 26) u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2038,(R (R Z7275 u82 82) u104 104),Z2038,Z2038⟩,(R u118 Z3211 118),(R (R Z4412 u26 26) u90 90)⟩,⟨⟨Z969,(R Z6102 u82 82),Z969,Z969⟩,⟨(R u38 Z2359 38),Z7765,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3452,Z4733⟩⟩,⟨⟨⟨Z88,Z5007,Z88,Z88⟩,⟨Z1399,(R (R Z6761 u68 68) u82 82),Z1399,Z1399⟩,(R u100 Z2679 100),Z3848⟩,⟨⟨(R Z480 u26 26),Z5312,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7037 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3015 u90 90) u106 106),(R (R Z4136 u26 26) u90 90)⟩,⟨⟨(R u79 Z751 79),(R (R Z5583 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2135,Z7359,Z2135,Z2135⟩,(R u127 Z3253 127),Z4484⟩,⟨⟨Z985,(R Z6198 u82 82),Z985,Z985⟩,(R (R Z2400 u102 102) u106 106),Z3536,(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5104 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1437,(R (R Z6841 u68 68) u104 104),Z1437,Z1437⟩,(R u118 Z2790 118),Z3882⟩,⟨⟨(R u79 Z555 79),Z5486,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z7111 u104 104),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z3086,(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R u79 Z785 79),Z5890,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7530 u88 88),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u63 Z3274 63),Z4544⟩,⟨⟨Z1142,Z6260,Z1142,Z1142⟩,(R u108 Z2492 108),Z3613,(R (R Z4815 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z5211,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1530 94),(R (R Z6905 u70 70) u82 82),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u127 Z2849 127),Z4018⟩,⟨⟨(R u15 Z634 15),(R (R Z5527 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1939 38),(R Z7184 u82 82),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u63 Z3127 63),(R (R Z4372 u26 26) u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6030 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2342,Z7651,Z2342,Z2342⟩,Z3352,(R Z4672 u106 106)⟩,⟨⟨Z1201,Z6426,Z1201,Z1201⟩,(R u113 Z2537 113),Z3682,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4966 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1366,(R (R Z6727 u68 68) u70 70),Z1366,Z1366⟩,(R u113 Z2622 113),Z3767⟩,⟨⟨Z406,Z5255,Z406,Z406⟩,⟨(R Z1630 u30 30),(R Z7000 u70 70),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u113 Z2955 113),Z4092⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z2045 38),(R (R Z7293 u85 85) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u118 (R u94 Z3221 94) 118),(R (R Z4420 u26 26) u90 90)⟩,⟨⟨Z973,Z6130,Z973,Z973⟩,⟨(R u38 Z2363 38),(R Z7797 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3460,Z4740⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5058,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1403,(R Z6775 u68 68),Z1403,Z1403⟩,Z2691,Z3863⟩,⟨⟨(R Z506 u90 90),(R (R Z5423 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1736 u36 36),(R Z7047 u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z3024 63),Z4148⟩,⟨⟨(R u79 Z757 79),Z5606,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2144,Z7394,Z2144,Z2144⟩,(R u127 Z3261 127),Z4498⟩,⟨⟨Z989,(R (R Z6206 u82 82) u104 104),Z989,Z989⟩,(R u63 (R u15 Z2420 15) 63),Z3550,Z4776⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z5111 u26 26) u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1441 u90 90),(R (R Z6856 u68 68) u104 104),(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u118 (R Z2800 u102 102) 118),Z3886⟩,⟨⟨Z579,(R (R Z5509 u26 26) u90 90),Z579,Z579⟩,⟨(R u38 Z1873 38),Z7136,(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3106,Z4242⟩,⟨⟨(R u79 Z789 79),(R (R Z5962 u68 68) u82 82),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2278 108),(R (R Z7548 u88 88) u104 104),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3297 127),Z4552⟩,⟨⟨(R (R Z1176 u85 85) u88 88),Z6290,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,(R u49 Z2524 49),Z3617,(R (R Z4821 u26 26) u90 90)⟩⟩,⟨⟨⟨Z356,Z5221,Z356,Z356⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z6947 u70 70) u88 88),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,Z2859,Z4032⟩,⟨⟨(R u79 Z656 79),(R (R Z5531 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1978,(R (R (R Z7208 u82 82) u88 88) u104 104),Z1978,Z1978⟩,(R u127 Z3152 127),(R (R Z4380 u26 26) u90 90)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6042 u70 70) u85 85),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2347,(R Z7672 u104 104),Z2347,Z2347⟩,Z3393,Z4692⟩,⟨⟨(R Z1208 u22 22),Z6534,(R Z1208 u22 22),(R Z1208 u22 22)⟩,(R u49 Z2544 49),Z3703,(R Z4886 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z4972 u26 26) u90 90) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1376,(R Z6742 u68 68),Z1376,Z1376⟩,(R u113 Z2634 113),Z3799⟩,⟨⟨(R u1 Z423 1),Z5266,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1657 u88 88),(R Z7012 u70 70),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2965,Z4112⟩,⟨⟨(R u79 Z742 79),(R (R Z5573 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2084,(R (R Z7313 u88 88) u104 104),Z2084,Z2084⟩,(R u63 Z3237 63),Z4448⟩,⟨⟨Z977,(R Z6142 u104 104),Z977,Z977⟩,⟨Z2367,Z7807,Z2367,Z2367⟩,Z3488,Z4749⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5066 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,(R (R Z6793 u68 68) u88 88),Z1413,Z1413⟩,(R u49 Z2719 49),Z3873⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5427 u26 26) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1788 u36 36),Z7062,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3049 127),Z4170⟩,⟨⟨(R u15 Z761 15),Z5751,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2154,(R (R Z7494 u88 88) u104 104),Z2154,Z2154⟩,(R u63 Z3266 63),Z4524⟩,⟨⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z6238 u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3572,Z4782⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5173 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1446 u90 90),(R (R Z6868 u68 68) u104 104),(R Z1446 u90 90),(R Z1446 u90 90)⟩,(R u63 Z2824 63),Z3980⟩,⟨⟨(R Z590 u44 44),(R (R Z5517 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u38 Z1925 38),Z7159,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u108 Z3113 108),Z4340⟩,⟨⟨(R u79 Z793 79),(R Z5982 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z7556 u88 88),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3316,Z4634⟩,⟨⟨Z1187,(R Z6354 u88 88),Z1187,Z1187⟩,(R u113 Z2528 113),Z3633,(R (R Z4825 u26 26) u90 90)⟩⟩,⟨⟨⟨Z369,(R (R (R Z5228 u26 26) u90 90) u106 106),Z369,Z369⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6955 u70 70) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2883 u54 54),Z4040⟩,⟨⟨(R Z692 u30 30),(R (R Z5537 u26 26) u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z2024 u104 104),(R Z7228 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3164 127),(R (R (R Z4396 u26 26) u90 90) u106 106)⟩,⟨⟨Z948,(R Z6066 u70 70),Z948,Z948⟩,⟨Z2351,Z7742,Z2351,Z2351⟩,Z3417,Z4708⟩,⟨⟨(R Z1260 u26 26),Z6570,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2551 49),Z3733,Z4910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17056 ok17056)
