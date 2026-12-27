import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 9002956940865608237068) (lf 57349)) (node (lf 8191210140627507527822) (lf 8855301925681393827856) (lf 9003056061838852423768) (lf 8191210140627507527822)) (node (lf 15906513037) (lf 9150548926545760272430) (lf 15906513037) (lf 15906513037)) (node (lf 16175177957) (lf 1062972119015325738) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033271307) (lf 3211601) (lf 9002947938064399990804) (lf 5033271307)) (node (lf 33538124898317) (lf 864793387331960856) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972369477) (lf 15033172052) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 1098983325056270396) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 3441021) (lf 8707908131370195288106) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 8264979100320919928860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843419) (lf 105012487651336) (lf 1843419) (lf 1843419)) (node (lf 9445854497302812360920) (lf 972892974609006674) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1946378259) (lf 819734300642705424) (lf 882808893406216252) (lf 1946378259)) (node (lf 96718788228421268288176160) (lf 1135012667535654956) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 2007269) (lf 1098983321835044876) (lf 2007269) (lf 2007269)) (node (lf 2023663) (lf 8560172030501967134728) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3506479) (lf 7231889370199221420052) (lf 1597587)) (node (lf 15100813457) (lf 1134986279256752144) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 138550679928886) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 127556167467056) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 3440987) (lf 909818389160394790) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 113255335444504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 136355548954736) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135043461982863588) (lf 1044942878508122180) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 85766403489816) (lf 114361557975088) (lf 12013707411)) (node (lf 103916399583387) (lf 8043708243428550230044) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 1004418174752014344) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 1099005860212703327) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 7084252365015470014480) (lf 1062960575082758218) (lf 1286173)) (node (lf 1728707) (lf 136347495596076) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1004410478975811604) (lf 15503777959) (lf 15503777959)) (node (lf 8657838145) (lf 828743704692031500) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 828760197903564820) (lf 13221666949)) (node (lf 15503646887) (lf 927827290380009496) (lf 15503646887) (lf 15503646887)) (node (lf 1513271053890756624) (lf 8855446063959214129210) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225344864161882050265136) (lf 1044957721042681906) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5301739535) (lf 3211625) (lf 9002857875967457067046) (lf 5301739535)) (node (lf 11216124835161333661712) (lf 1135030259721961496) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076798001593970114710) (lf 1008926169741606996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 1044943978019749958) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704458261) (lf 548908) (lf 936856480001851440) (lf 5704458261)) (node (lf 68723570860077) (lf 11677319212) (lf 68723570860077) (lf 68723570860077)) (node (lf 827459) (lf 1004396184787566604) (lf 827459) (lf 827459)) (node (lf 139105067180221) (lf 6936642379230459625480) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521223348365) (lf 1008885487811002384) (lf 8707746011679214305340) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 9150404811357684154414) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712081641) (lf 860285396503117862) (lf 16712081641) (lf 16712081641)) (node (lf 3227907) (lf 7231889365801174908940) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 7674692292762348781588) (lf 13355901063)) (node (lf 58827026571307) (lf 136347495268376) (lf 58827026571307) (lf 58827026571307)) (node (lf 63228026216531) (lf 8265123235300205346880) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011597586640) (lf 127558315606120) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 44531361898509) (lf 3539315) (lf 1098971775351783466) (lf 44531361898509)) (node (lf 7852236821) (lf 7084333436405832597532) (lf 7852236821) (lf 7852236821)) (node (lf 136354476007638) (lf 9298276037806919712880) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554793) (lf 1044957722653294666) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 16912449603) (lf 1098993765584617520) (lf 12282159251)) (node (lf 105565801365660) (lf 1135007169977434156) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990851) (lf 909832137485139980) (lf 1990851) (lf 1990851)) (node (lf 1007735) (lf 909801896485978120) (lf 1007735) (lf 1007735))) (node (node (lf 778263) (lf 819734302656217104) (lf 9002956971651933814852) (lf 778263)) (node (lf 8634058124478159274122) (lf 113261375242286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 105014769352746) (lf 15772246187) (lf 15772246187)) (node (lf 3457297) (lf 891813890684928012) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548869) (lf 3211559) (lf 8707908114877520871436) (lf 548869)) (node (lf 4362346525) (lf 9664364560) (lf 4362346525) (lf 4362346525)) (node (lf 1941645) (lf 9298167915131978907694) (lf 1941645) (lf 1941645)) (node (lf 1957999) (lf 14966784048) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3162451) (lf 8707836061681529323540) (lf 5033517067)) (node (lf 59927477755949) (lf 12885426200) (lf 59927477755949) (lf 59927477755949)) (node (lf 46734814781461) (lf 119861129461846) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 1004411581708681284) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155233928) (lf 3359103) (lf 882803388063301680) (lf 936836693155233928)) (node (lf 16711622839) (lf 7600923335263932383260) (lf 16711622839) (lf 16711622839)) (node (lf 1794205) (lf 105015709597704) (lf 1794205) (lf 1794205)) (node (lf 9445854497302006923448) (lf 1062964968028889170) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107127819) (lf 927820693310210064) (lf 1044938479991849020) (lf 6107127819)) (node (lf 869299194305118368) (lf 14630469676) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986815079) (lf 1004393986301149204) (lf 7986815079) (lf 7986815079)) (node (lf 1958079) (lf 8707773004689676255240) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 801722100888240148) (lf 1409359877)) (node (lf 352291) (lf 9150566924451595370512) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 9150593966940080570422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 129755190755376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997286160605194) (lf 3408225) (lf 1062940778772693030) (lf 9887652997286160605194)) (node (lf 26941189365777) (lf 117653516222488) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511432038939215052822) (lf 981897974504915022) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138555110105316) (lf 1062957271447494724) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12013756563) (lf 105557613084696) (lf 129754720993328) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 1080949679992766492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450662480) (lf 1044957718224109576) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 16846119099) (lf 1099008066416705644) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477261) (lf 8043483056850111528976) (lf 1098992670636671056) (lf 33537319477261)) (node (lf 1459221259480481796) (lf 1117012562409111596) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 936830092729516052) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050817) (lf 8559955859918876213260) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 882806691967041556) (lf 1543577607)) (node (lf 1368201) (lf 1116978477548142616) (lf 1368201) (lf 1368201)) (node (lf 132506252353743) (lf 12885590080) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 1099000916571226162) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 3178861) (lf 9002947947960004640806) (lf 9731956875)) (node (lf 63225878470707) (lf 819740897712635932) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106603545) (lf 1117015860944044116) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577650871) (lf 1062972120894373958) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 95663149137955) (lf 1062957271447273520) (lf 85771907383428)) (node (lf 8389140541) (lf 1080959575597105196) (lf 8389140541) (lf 8389140541)) (node (lf 876579) (lf 1004400582834143244) (lf 876579) (lf 876579)) (node (lf 141304224719037) (lf 9002677715489687502856) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386137229) (lf 6715398548333900709904) (lf 8560226102284798001212) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 8264979110216524578862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255283307) (lf 860290894061338662) (lf 8255283307) (lf 8255283307)) (node (lf 3326211) (lf 101164465389580) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271621) (lf 3227975) (lf 9002857866071852417044) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 864786790262095896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 9298167925027583557696) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 134155385372788) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 3252619) (lf 1062950678538584106) (lf 44531361882121)) (node (lf 169332575715348) (lf 8043564128240474112028) (lf 169332575715348) (lf 169332575715348)) (node (lf 136354476007638) (lf 122606687084582) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456441) (lf 1099000918181838922) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905047) (lf 131954482479188) (lf 1099005860212703280) (lf 14429905047)) (node (lf 532543) (lf 1008908577555300396) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 936825694683004940) (lf 7852597349) (lf 7852597349)) (node (lf 974943) (lf 1062924286098276360) (lf 974943) (lf 974943))) (node (node (lf 1319055) (lf 9150404794865009737744) (lf 8707908145663846449220) (lf 1319055)) (node (lf 14027415693) (lf 136351119769646) (lf 14027415693) (lf 14027415693)) (node (lf 62129722712109) (lf 882810541734133802) (lf 62129722712109) (lf 62129722712109)) (node (lf 3408153) (lf 1062950676525318156) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 828753600833699860) (lf 1106053)) (node (lf 6509830169) (lf 136349106503696) (lf 6509830169) (lf 6509830169)) (node (lf 61028331806791) (lf 105565330604086) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584210991) (lf 107758515421232) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 3424597) (lf 9003074038853966594068) (lf 13624254603)) (node (lf 1433647) (lf 13825064984) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 138552827412566) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 936856487451033668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1812111379) (lf 3506559) (lf 972875381952888880) (lf 1812111379)) (node (lf 67623924883483) (lf 9298023790048298139676) (lf 67623924883483) (lf 67623924883483)) (node (lf 2072733) (lf 882780300131205128) (lf 2072733) (lf 2072733)) (node (lf 8389615675) (lf 1044957723592818776) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 1008885487810838544) (lf 972885284000301124) (lf 10537361547)) (node (lf 1153027620231119008) (lf 16912449580) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 122605479002132) (lf 16040927463) (lf 16040927463)) (node (lf 8658067569) (lf 9002947931467330224136) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 891794094777827348) (lf 4630683653)) (node (lf 1368103) (lf 9150666003643397701648) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 864793388674187322) (lf 1712209) (lf 1712209)) (node (lf 70926084186217) (lf 105015709941810) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731940491) (lf 3514795) (lf 972878685722574886) (lf 9731940491)) (node (lf 62125695688721) (lf 136347495596056) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415303) (lf 8265123242996786741326) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896983) (lf 1099000917779185732) (lf 7986896983) (lf 7986896983))) (node (node (lf 1220629) (lf 113254932701208) (lf 909830483788398640) (lf 1220629)) (node (lf 4362575931) (lf 8265123215508996046876) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471083827036192) (lf 1098953083654496264) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 114852675792889672658419772) (lf 828739306377019400) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478020867438799962132) (lf 783705503087034384) (lf 1062968271664152664) (lf 10478020867438799962132)) (node (lf 1630279) (lf 1117024657037197356) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098150) (lf 1044916484390510612) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 17248952545) (lf 747674507178983436) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 945857086750343188) (lf 4765048839)) (node (lf 15637733513) (lf 105557411594264) (lf 15637733513) (lf 15637733513)) (node (lf 15101206673) (lf 131954281152576) (lf 15101206673) (lf 15101206673)) (node (lf 132507057856721) (lf 108864470450246) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745222795) (lf 3342701) (lf 9003074048749571244070) (lf 11745222795)) (node (lf 102266796662930) (lf 927827290380140572) (lf 102266796662930) (lf 102266796662930)) (node (lf 66526963769429) (lf 8265123247394833252438) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926621122665) (lf 936859779543466058) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10470203524) (lf 12885426211) (lf 945866977925742640) (lf 10470203524)) (node (lf 4094009373) (lf 864791188308672556) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 846753702135431180) (lf 1892581) (lf 1892581)) (node (lf 16980549869) (lf 765686706665242632) (lf 16980549869) (lf 16980549869))) (node (node (lf 6936696433977169445004) (lf 783705505637187600) (lf 8707908141265799938108) (lf 6936696433977169445004)) (node (lf 12175328519692063694914) (lf 7600923345159537033262) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 1004421475300212774) (lf 7181262891) (lf 7181262891)) (node (lf 3227913) (lf 972854491231944716) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188963496839159812) (lf 3195211) (lf 8707745989688981749780) (lf 1188963496839159812)) (node (lf 102266259726474) (lf 981880382318559256) (lf 102266259726474) (lf 102266259726474)) (node (lf 133605361377491) (lf 117661569302606) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1004413780195098684) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849072140) (lf 3449251) (lf 7674692304856976687146) (lf 82209907429036952849072140)) (node (lf 11437512784544503480342) (lf 9297942725255005323292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 67626072694811) (lf 860264503768612872) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303956283577) (lf 1004421478118785104) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 48929945329673) (lf 1135024762163740707) (lf 1044936280565940274) (lf 48929945329673)) (node (lf 1581247) (lf 12885426220) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 972854491702034444) (lf 7852564549) (lf 7852564549)) (node (lf 2105591) (lf 846777894142705672) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 8264979093723850162192) (lf 8560262142076933308496) (lf 1269903)) (node (lf 1941707) (lf 9150512897748741242926) (lf 1941707) (lf 1941707)) (node (lf 13429734148749317144620) (lf 936853737262678058) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375389) (lf 7674692288364302270476) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 9002758786880050085908) (lf 1138823)) (node (lf 10805813393) (lf 9150512881256066826256) (lf 10805813393) (lf 10805813393)) (node (lf 114912858300615) (lf 12214501430) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 122609103093808) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 101166210220070) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 15033171992) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 138553095848026) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 945863680263340100) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570256915) (lf 79167790276624) (lf 103366441533488) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 123155772080156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 909832137216704520) (lf 778331) (lf 778331)) (node (lf 16980599027) (lf 1099000919121363032) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 702640709660016656) (lf 972886383511928902) (lf 14698111123)) (node (lf 680003) (lf 1135020364117164076) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 122607895740436) (lf 16040911047) (lf 16040911047)) (node (lf 8658034785) (lf 9003056017858387312648) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 972858889278455828) (lf 13221568645)) (node (lf 12282355879) (lf 783712100156669976) (lf 12282355879) (lf 12282355879)) (node (lf 62128917192721) (lf 123157785346106) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 1004410480989077554) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 702640716170477700) (lf 3228003) (lf 7674692302657953431590) (lf 702640716170477700)) (node (lf 62126769446929) (lf 1008926169741606936) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002144061571270) (lf 9298167932724164952142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130803) (lf 936857580520210502) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946361877) (lf 107214061027372) (lf 1062952873400696880) (lf 1946361877)) (node (lf 4094124077) (lf 9298239962830412316700) (lf 4094124077) (lf 4094124077)) (node (lf 123709622460577) (lf 1004384090159480844) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067245805) (lf 8559919828922833928200) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86322065875085) (lf 9664036880) (lf 1099008063799459948) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 100067235512366) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 1098983322371915796) (lf 16712016103) (lf 16712016103)) (node (lf 3162371) (lf 8707610877302113878028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 1098979474081218580) (lf 13355786375)) (node (lf 15637880969) (lf 117653515894808) (lf 15637880969) (lf 15637880969)) (node (lf 1728595) (lf 1008911876090396736) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 122609640865874) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 3457393) (lf 882798990016774186) (lf 13892968591)) (node (lf 1089973376620322962) (lf 1116978477548273692) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12691900407449987498068) (lf 9150593986731289870426) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 13872528070710259515480) (lf 972888576562495562) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3691192343) (lf 688163) (lf 972891874627551280) (lf 3691192343)) (node (lf 106115557187741) (lf 963870381587218476) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 1004410478438940684) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131196) (lf 801715503818473480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778273) (lf 9150368766067990708240) (lf 8560226106682844512324) (lf 778273)) (node (lf 14698537163) (lf 8265006131814288850990) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 1062972118746890278) (lf 15906726059) (lf 15906726059)) (node (lf 3195149) (lf 8560090967907697573900) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138699) (lf 3359055) (lf 9002920916466635718676) (lf 1138699)) (node (lf 1053944579064422538) (lf 1135002771930857496) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 981902380672499858) (lf 136353267253326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 972880879981101116) (lf 16443662547) (lf 16443662547))) (node (node (lf 88520417976457) (lf 3219847) (lf 8707800044979138199594) (lf 88520417976457)) (node (lf 135801968418983) (lf 8855256896282189807644) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844702937114) (lf 860278797419986952) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141303956185305) (lf 1062963874087403600) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330573011789929414664) (lf 1135039060579942512) (lf 8560262125584258891826) (lf 10330573011789929414664)) (node (lf 1581121) (lf 981890277923356716) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 1044957718492545036) (lf 1908965) (lf 1908965)) (node (lf 2056439) (lf 7231970428395444469768) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 864770298930003984) (lf 9003056057440805912656) (lf 1564823)) (node (lf 15906513093) (lf 1116988373153251374) (lf 15906513093) (lf 15906513093)) (node (lf 139104396091627) (lf 1004421475568648234) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490077) (lf 8707745985290935238668) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 8560262104693537964044) (lf 90117)) (node (lf 1318945) (lf 9150449830861283524624) (lf 9003074076237361938520) (lf 1318945)) (node (lf 1941701) (lf 8855419035764380090414) (lf 1941701) (lf 1941701)) (node (lf 16980517101) (lf 1099000916034355242) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033287691) (lf 3244369) (lf 7969939277134040809492) (lf 5033287691)) (node (lf 59927477723179) (lf 927843783054671896) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610195) (lf 16107044948) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 1099000917242314812) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674566190327676371080) (lf 3473789) (lf 9003056036550084984874) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 8855274910680699322396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386011) (lf 74773166424072) (lf 16980386011) (lf 16980386011)) (node (lf 9445854497302812360888) (lf 1004421478253002834) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959660571) (lf 837748699420622864) (lf 891816092660973628) (lf 3959660571)) (node (lf 11806492703664705503264) (lf 13825065004) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1876165) (lf 1098955282677751820) (lf 1876165) (lf 1876165)) (node (lf 2023647) (lf 8707745983091911983112) (lf 2023647) (lf 2023647)))) (node (node (node (lf 873778601320824964) (lf 3522863) (lf 7969759133148945661972) (lf 873778601320824964)) (node (lf 15101075617) (lf 8855401004873196158992) (lf 15101075617) (lf 15101075617)) (node (lf 113813078204559) (lf 1008906378532257846) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 127550328922160) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 936839987327270950) (lf 80999653353768227677749252)) (node (lf 1071961176664260750) (lf 1008919572671741976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003847) (lf 138554572243056) (lf 65426781003847) (lf 65426781003847)) (node (lf 138555110105330) (lf 1044942872669577284) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161191059) (lf 13086588952) (lf 115461069619248) (lf 14161191059)) (node (lf 138001394393259) (lf 963856087936303132) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 1004421473286946824) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 1099005867393450088) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 85771570872336) (lf 972891881070067792) (lf 15944730714125)) (node (lf 1613893) (lf 138546787287084) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1004411578487455764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050873) (lf 6936642381429482881036) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1613957) (lf 3391803) (lf 7969795161945964691476) (lf 1613957)) (node (lf 100617059360903) (lf 85767544340504) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101206735) (lf 9150593969139103825978) (lf 15101206735) (lf 15101206735)) (node (lf 111225898279995991998988336) (lf 1062972119552196658) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301723147) (lf 3228009) (lf 8707745999584586399782) (lf 5301723147)) (node (lf 1466419) (lf 1117024657037197336) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1080983764853276756) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 1044957722384859206) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704491029) (lf 1597484) (lf 945863679390810160) (lf 5704491029)) (node (lf 68723570860061) (lf 927837185984806956) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 105012756086796) (lf 876647) (lf 876647)) (node (lf 16980598973) (lf 7969660047360073564168) (lf 16980598973) (lf 16980598973))) (node (node (lf 10805813397) (lf 1080943082922672144) (lf 9002893916859104002108) (lf 10805813397)) (node (lf 963883583311200390) (lf 9297978763947629002798) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465828) (lf 1004400584578973734) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3252619) (lf 8560054939110678544396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 7969840197942238478356) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 138546786959384) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033618214931) (lf 8855419045659984740416) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 129755191378028) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854089) (lf 3178869) (lf 6936777505910978658346) (lf 26939175854089)) (node (lf 169328817618964) (lf 95667980976156) (lf 169328817618964) (lf 169328817618964)) (node (lf 15034163414) (lf 122604673818632) (lf 15034163414) (lf 15034163414)) (node (lf 136905775554777) (lf 1062960575552520266) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429642899) (lf 1080977167783411747) (lf 1044953867785797680) (lf 14429642899)) (node (lf 138551351550138) (lf 864793387331960876) (lf 138551351550138) (lf 138551351550138)) (node (lf 1089999768121016514) (lf 909804096918732812) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1007727) (lf 936823494652854280) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 8043600150440423374864) (lf 8560262135479863541828) (lf 86441664369572614215221262)) (node (lf 14027415749) (lf 11677630510) (lf 14027415749) (lf 14027415749)) (node (lf 9224444023324234301610) (lf 122607895920682) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490065) (lf 936849886958714892) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 90119) (lf 3227943) (lf 9003056020057410568204) (lf 90119)) (node (lf 6509830173) (lf 119856431841296) (lf 6509830173) (lf 6509830173)) (node (lf 1062963874826322060) (lf 9150666020136072118318) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7584211051) (lf 105015977410608) (lf 7584211051) (lf 7584211051))) (node (node (lf 9597722763) (lf 3227987) (lf 9002983966861419020308) (lf 9597722763)) (node (lf 59926672416781) (lf 105558753935384) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135158293) (lf 123159664394326) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 909834889686761540) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 936836693155217544) (lf 3383707) (lf 909824986230177840) (lf 936836693155217544)) (node (lf 16711688377) (lf 864776895999770652) (lf 16711688377) (lf 16711688377)) (node (lf 2072801) (lf 122607895642120) (lf 2072801) (lf 2072801)) (node (lf 9445854496202495295672) (lf 1062972121699680338) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6107389979) (lf 79170474541072) (lf 1062952878501363772) (lf 6107389979)) (node (lf 1153027620231151800) (lf 15033172012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1004396185324437524) (lf 7047274567) (lf 7047274567)) (node (lf 9445859000902036996286) (lf 7969930263337716285448) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 101165002260500) (lf 4630585349)) (node (lf 417827) (lf 8855446040869469945872) (lf 417827) (lf 417827)) (node (lf 8781650092566125297806) (lf 9150666024534118629430) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 129757338239024) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 1098969576328527910) (lf 9887652997285959254020)) (node (lf 62125695688749) (lf 119852807913496) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748167) (lf 1008919572671791182) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1062972120760156228) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 286744) (lf 134152767569968) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 1116978477548601372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738332016672) (lf 1062954524547579912) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2072701) (lf 5460866824533992112136) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 8264843985735028801552) (lf 972892980581695570) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 1080987063388209196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 1004417076045676564) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018097) (lf 8707529812508821061644) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 891813891221798932) (lf 2617319431)) (node (lf 1908903) (lf 95660598984728) (lf 1908903) (lf 1908903)) (node (lf 123709085573265) (lf 117660629778496) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107217) (lf 122608164470844) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956871) (lf 3195245) (lf 9002983976757023670310) (lf 9731956871)) (node (lf 102816619585683) (lf 837755296490553372) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769431) (lf 1135030259721961556) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150697582724241866934) (lf 1098987168514957382) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10470203538) (lf 95663149309998) (lf 1098986069003108400) (lf 10470203538)) (node (lf 35738221912093) (lf 1116988373152940076) (lf 35738221912093) (lf 35738221912093)) (node (lf 942147) (lf 105015709630476) (lf 942147) (lf 942147)) (node (lf 17249050861) (lf 747672308155727880) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537312397) (lf 6862972500923845558288) (lf 8707800054874742849596) (lf 10537312397)) (node (lf 1663051) (lf 8855274920576303972398) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1004410480183771174) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 846753699786522636) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 7748515297854340235284) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 11677319192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102158438002440724053245970) (lf 9150666030031676768320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 882810542942093372) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398541) (lf 3375481) (lf 1098979475557613610) (lf 44533509398541)) (node (lf 169332575797268) (lf 8264925057125391384604) (lf 169332575797268) (lf 169332575797268)) (node (lf 16644833497) (lf 107764958093380) (lf 16644833497) (lf 16644833497)) (node (lf 136905775325369) (lf 945870277333106768) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963870385950048390) (lf 138546787287075) (lf 1099008059235991600) (lf 963870385950048390)) (node (lf 516155) (lf 1080966172666970156) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 945860934504169484) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 1098953083654111240) (lf 909407) (lf 909407))) (node (node (lf 1564833) (lf 9297978747454954586128) (lf 9003056050843736145988) (lf 1564833)) (node (lf 1663173) (lf 138550143057966) (lf 1663173) (lf 1663173)) (node (lf 68727060930605) (lf 1004410480452206634) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424537) (lf 1098979473544347660) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 6936723450620822208532) (lf 1138821)) (node (lf 4362346513) (lf 138548129792016) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929465414) (lf 8265006136212335362102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960495) (lf 122608700391472) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476787339) (lf 3359063) (lf 6936741474914936373286) (lf 11476787339)) (node (lf 26941189349415) (lf 688152) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135043605) (lf 123159932829786) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389599349) (lf 936856481008582724) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422724115) (lf 3539327) (lf 1044932977064558640) (lf 3422724115)) (node (lf 94902964506261946789871642) (lf 113260167282716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138553499271324) (lf 1004410478170505224) (lf 138553499271324) (lf 138553499271324)) (node (lf 8255332443) (lf 1062968266563772504) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550643867) (lf 1080943082922508304) (lf 1044942878038360132) (lf 12550643867)) (node (lf 565315) (lf 113255335444524) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1004400583371014164) (lf 16577798375) (lf 16577798375)) (node (lf 8658067553) (lf 8707809033486695284744) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 909808493555744788) (lf 9463472261)) (node (lf 56628540203047) (lf 9298239956233342550032) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192783) (lf 8265006138411358617658) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 122607895986226) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720901) (lf 3539297) (lf 1062950678270148646) (lf 86321394720901)) (node (lf 35737416605713) (lf 138546787287064) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311441649815) (lf 9298140911126400680014) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896951) (lf 909835989198389318) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677893651) (lf 131954482479128) (lf 936852081955274800) (lf 1677893651)) (node (lf 35738222026797) (lf 8855446047466539712540) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272273) (lf 1099000913752653832) (lf 15101272273) (lf 15101272273)) (node (lf 14020102025499227619388) (lf 6936606350433440595976) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10478020867438799962124) (lf 819734300642869264) (lf 1098997068683182168) (lf 10478020867438799962124)) (node (lf 56630687948871) (lf 1135039055815114796) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361844068098148) (lf 1044957719029415956) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 17248952513) (lf 828753600296828940) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 972878684514615316) (lf 9597689991)) (node (lf 1515657) (lf 360472) (lf 1515657) (lf 1515657)) (node (lf 16174948497) (lf 136352327729216) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347153) (lf 122608835559494) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892706443) (lf 3285391) (lf 801734195516145706) (lf 13892706443)) (node (lf 133053390700723) (lf 85767544471580) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332287332377) (lf 9150566962934502342742) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528306077785) (lf 1004417079669555274) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237015) (lf 12885450816) (lf 1044946171204288560) (lf 1237015)) (node (lf 8389107757) (lf 12214255660) (lf 8389107757) (lf 8389107757)) (node (lf 1925349) (lf 1004406080392364044) (lf 1925349) (lf 1925349)) (node (lf 139104664527037) (lf 828755799051681800) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 7895990169053459496976) (lf 9003056046445689634876) (lf 270363)) (node (lf 12175256455500754599946) (lf 864786791604420654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960235) (lf 1044940128051331110) (lf 16040960235) (lf 16040960235)) (node (lf 3293449) (lf 1044912086343614476) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9731907719) (lf 3244363) (lf 9002893894868871446548) (lf 9731907719)) (node (lf 128655344124075) (lf 1008901980485435416) (lf 128655344124075) (lf 128655344124075)) (node (lf 120410953375891) (lf 119860592590926) (lf 120410953375891) (lf 120410953375891)) (node (lf 111830139851395719213236274) (lf 936852082962071612) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 82209907429036952849072136) (lf 3506553) (lf 8560136020396645777450) (lf 82209907429036952849072136)) (node (lf 101717107957927) (lf 7084369465202851627036) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072629275) (lf 630578720997998600) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905641238745) (lf 1044949475577888848) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10330320810210796666888) (lf 1135026961187029027) (lf 1098979476094484530) (lf 10330320810210796666888)) (node (lf 1564859) (lf 927847081589604396) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 1004421473555382284) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 936849886690279432) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 8855274904083629555728) (lf 8707836094666878156880) (lf 1564827)) (node (lf 1663117) (lf 981880382318870574) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314407980) (lf 936842187357421610) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391773) (lf 8560136003903971360780) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 765693303735009300) (lf 1204359)) (node (lf 12953329821) (lf 1008885487811330064) (lf 12953329821) (lf 12953329821)) (node (lf 131405666967751) (lf 123157516910646) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 114362027737136) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3277145) (lf 846767993437683750) (lf 1155085)) (node (lf 131403384971431) (lf 16107044888) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 131956428636256) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 1004418178778546244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 79169333854224) (lf 107764488110128) (lf 5570453523)) (node (lf 103916399648939) (lf 131951865233436) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 1004413776705437704) (lf 778327) (lf 778327)) (node (lf 16980599019) (lf 1062977068226936936) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 6420169578360718196752) (lf 1062958376059502662) (lf 12550627467)) (node (lf 1614019) (lf 117653516222508) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1004406080929234964) (lf 16040911015) (lf 16040911015)) (node (lf 8658034753) (lf 9003074032256896827400) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 1044916484390125588) (lf 10000375941)) (node (lf 11745419399) (lf 837755296490422296) (lf 11745419399) (lf 11745419399)) (node (lf 1513271053890756686) (lf 131953878499386) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084153393) (lf 936846585403932722) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1171471) (lf 3309923) (lf 7969840207837843128358) (lf 1171471)) (node (lf 11215908654132681342992) (lf 1135026961187029016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8191327264458147414166) (lf 9150666037728258162766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 1004417079401119814) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 107214597963820) (lf 1098981670956531760) (lf 46731190542357)) (node (lf 4094124061) (lf 819750793317302316) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397715736690848) (lf 860278797688422412) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 16980599029) (lf 8707493781512778776584) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537361557) (lf 927820693310373904) (lf 7674728343549600366652) (lf 10537361557)) (node (lf 12027736546106338197510) (lf 819750795330633774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 1098959680724262932) (lf 136905372803301) (lf 136905372803301)) (node (lf 3187075) (lf 765688905688498188) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 7231970434992514236436) (lf 11208351879)) (node (lf 127555698213000) (lf 119852807585816) (lf 127555698213000) (lf 127555698213000)) (node (lf 50033618231379) (lf 1080969471202066496) (lf 50033618231379) (lf 50033618231379)) (node (lf 1085498367919587536) (lf 118760075100248) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1187857) (lf 3482023) (lf 936842186350526506) (lf 1187857)) (node (lf 4094058517) (lf 1134992876326191132) (lf 4094058517) (lf 4094058517)) (node (lf 12691792317210438565912) (lf 9150666047623862812768) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 13872496543863466164312) (lf 1004421477716131914) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5838675991) (lf 14362001443) (lf 1044949469739221040) (lf 5838675991)) (node (lf 139101174472891) (lf 1008906378532012076) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 891817738975625228) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 101164196954120) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 9297942718657935556624) (lf 8707800059272789360708) (lf 221207)) (node (lf 15772278987) (lf 8855301942174068244526) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1098983323579875366) (lf 16040943819) (lf 16040943819)) (node (lf 3244301) (lf 9002812825677532119052) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006739467) (lf 3457359) (lf 7969930269934786052116) (lf 1006739467)) (node (lf 33538393350187) (lf 12214255640) (lf 33538393350187) (lf 33538393350187)) (node (lf 1089988771729391762) (lf 138552290541646) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 1004421476776607804) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 3375485) (lf 9002947950159027896362) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 7084387479601361141788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569931) (lf 1004393985495842824) (lf 14698569931) (lf 14698569931)) (node (lf 141303956185273) (lf 1062963868517261392) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330573015638421454856) (lf 702640708586242064) (lf 8707908135768241799218) (lf 10330573015638421454856)) (node (lf 11806208975238779502624) (lf 1008911876090232876) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443613413) (lf 1062954524816015372) (lf 16443613413) (lf 16443613413)) (node (lf 2056431) (lf 7674692286165279014920) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 7896071233846752313360) (lf 9003074071839315427408) (lf 1826967)) (node (lf 14027366541) (lf 1135002771931168814) (lf 14027366541) (lf 14027366541)) (node (lf 16175177963) (lf 1044940128319766570) (lf 16175177963) (lf 16175177963)) (node (lf 3522845) (lf 7969930265536739541004) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 8707836057283482812428) (lf 155653)) (node (lf 2214830105) (lf 9298023783451228373008) (lf 9003074085033454960744) (lf 2214830105)) (node (lf 1613965) (lf 8855446057362144362542) (lf 1613965) (lf 1613965)) (node (lf 16980484325) (lf 122607492284464) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885902347) (lf 3293521) (lf 9002956945263654748180) (lf 2885902347)) (node (lf 59926403964941) (lf 102260219002904) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369429) (lf 16643981396) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 891820491177246788) (lf 16309182643) (lf 16309182643))) (node (node (lf 936828446616682632) (lf 3506557) (lf 101167015542832) (lf 936828446616682632)) (node (lf 12953526455) (lf 9297996768450533867548) (lf 12953526455) (lf 12953526455)) (node (lf 15101288605) (lf 122604673695752) (lf 15101288605) (lf 15101288605)) (node (lf 9445854497302812229816) (lf 1044950569250971730) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107144219) (lf 864770297587499024) (lf 936852088934760508) (lf 6107144219)) (node (lf 106115557171361) (lf 688172) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 1099000914021089292) (lf 1892455) (lf 1892455)) (node (lf 2023615) (lf 8707754990291166740488) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3178801) (lf 8560054943508725055508) (lf 1089541)) (node (lf 1008911880453062800) (lf 8265123208911926280208) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 131405532684431) (lf 1080963973643927606) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 127558314950704) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 972868784883105830) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 1080977167783411736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 138555109113976) (lf 47834326425623) (lf 47834326425623)) (node (lf 136355885498596) (lf 1044957722250641476) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013723795) (lf 107214061027352) (lf 118759604551728) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 981870486714220572) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1044940126038065160) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 1099008064269221996) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025421) (lf 7600761199080276983824) (lf 1044949475108126800) (lf 33537051025421)) (node (lf 1459221260487139394) (lf 1008923970718318636) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 909808494965243924) (lf 1908841) (lf 1908841)) (node (lf 17249050865) (lf 7231790286609372577804) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3440955) (lf 8560090972305744085012) (lf 1105927)) (node (lf 1035927981531652230) (lf 1008892084880637976) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16174948559) (lf 9150666026733141884986) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 1098983324385181746) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301723143) (lf 3309929) (lf 8707773021182350671910) (lf 5301723143)) (node (lf 3959873587) (lf 1135039055815114776) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1117012562409111636) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 1062958376529264710) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 13086916652) (lf 972885277557686320) (lf 83418980732527781374738436)) (node (lf 4362575917) (lf 95663149137964) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 76972189679628) (lf 942183) (lf 942183)) (node (lf 141304224719085) (lf 8559955857719852957704) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914654638221) (lf 1116971880478507024) (lf 8560199080687033729084) (lf 103914654638221)) (node (lf 1035941177349128326) (lf 7084387489496965791790) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 105015709843494) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 8707628891700623392780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3162439) (lf 8560136008302017871892) (lf 1122313)) (node (lf 90068884532267570048622626) (lf 819750793317302296) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 63228026183699) (lf 8855446067257749012544) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255348851) (lf 129754720993375) (lf 8255348851) (lf 8255348851))) (node (node (lf 18143082815497) (lf 3277173) (lf 846777896424407082) (lf 18143082815497)) (node (lf 169332575797298) (lf 7600842270470639566876) (lf 169332575797298) (lf 169332575797298)) (node (lf 136354476007638) (lf 122605479125012) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554745) (lf 1062960569982378058) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 123151745450019) (lf 1098997064119550000) (lf 12282159239)) (node (lf 138551150198940) (lf 12482723884) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 1004413776973873164) (lf 1876069) (lf 1876069)) (node (lf 1007711) (lf 972852292208689160) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 8264961079325340647440) (lf 8707836088069808390212) (lf 1319067)) (node (lf 1712331) (lf 123156980039726) (lf 1712331) (lf 1712331)) (node (lf 1941613) (lf 860290894329774122) (lf 1941613) (lf 1941613)) (node (lf 3326229) (lf 972878683977744396) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 9003074034455920082956) (lf 155655)) (node (lf 2214797329) (lf 123154966773776) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 9298239972726016966702) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 122608163455024) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 3277139) (lf 8707908119275567382548) (lf 10403029131)) (node (lf 59927477723149) (lf 1008911876090232856) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610181) (lf 131955757547606) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121131123) (lf 909834883244310596) (lf 8121131123) (lf 8121131123))) (node (node (lf 1204243) (lf 3408255) (lf 936846584397054000) (lf 1204243)) (node (lf 136352328261814) (lf 8265006121918684200988) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843357) (lf 1004406080123928584) (lf 1843357) (lf 1843357)) (node (lf 2056315) (lf 1098993765584724050) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 963849490866044944) (lf 1098981675520393276) (lf 85232590957988797898440714)) (node (lf 9445602264933595545760) (lf 16107044908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274535) (lf 81368088707092) (lf 7047274535) (lf 7047274535)) (node (lf 2105473) (lf 8560226073697495678984) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3326257) (lf 846758097833033748) (lf 1409392645)) (node (lf 1876101) (lf 9150593946049359642640) (lf 1876101) (lf 1876101)) (node (lf 8781650092566125265038) (lf 9298239977124063477814) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 134148203995184) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652997286160605188) (lf 3473761) (lf 846777896155971622) (lf 9887652997286160605188)) (node (lf 35737416622097) (lf 123151745450008) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804250415315) (lf 1080977167783460942) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 1098986074036666436) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 1597464) (lf 882808885621522480) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 1134992876326518812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450662432) (lf 1062924286098661384) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70926889558125) (lf 6272523563778688778248) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85835946946058649289785356) (lf 8855139796094808195088) (lf 1098993770148298834) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 1117015860944044076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621357445551800420) (lf 1004418175557320724) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 17249018081) (lf 9002677717688710758412) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 909828289731313684) (lf 4764803079)) (node (lf 12416508041) (lf 100059182366744) (lf 12416508041) (lf 12416508041)) (node (lf 132505178595473) (lf 119859653066816) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 107764958822468) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 3244397) (lf 8707908129171172032550) (lf 11745239183)) (node (lf 133603213631667) (lf 864776894657429532) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348761) (lf 1117024657037197396) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 1099000917913403462) (lf 2039929) (lf 2039929))) (node (node (lf 10000416900) (lf 1008913530592428078) (lf 909835981346619440) (lf 10000416900)) (node (lf 68723839311917) (lf 1135002771930857516) (lf 68723839311917) (lf 68723839311917)) (node (lf 942115) (lf 122607895674892) (lf 942115) (lf 942115)) (node (lf 141304224653501) (lf 6936723444023752441864) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684861589) (lf 7084333429808762830864) (lf 9002947960054632546364) (lf 12684861589)) (node (lf 58829979639883) (lf 9150422825756193669166) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 1004411579695415334) (lf 7315742763) (lf 7315742763)) (node (lf 3178761) (lf 882782497342357516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188959098322862084) (lf 3293511) (lf 7969876226739257507860) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 927837185984806936) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 9298239982621621616704) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332435) (lf 882808887433527356) (lf 8255332435) (lf 8255332435))) (node (node (lf 26940249612297) (lf 3408249) (lf 7231970447087142141994) (lf 26940249612297)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 122609640030271) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 1004418179583852624) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13745439023113) (lf 1008923977362178134) (lf 846777896961278002) (lf 13745439023113)) (node (lf 516151) (lf 1116994970222805036) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 945832893937762316) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 8560090965708674318344) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 102264245534736) (lf 9003074065242245660740) (lf 1826977)) (node (lf 15906463941) (lf 927837186387722286) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314408036) (lf 891817740988891178) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490073) (lf 7231970430594467725324) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 8560036929110215540756) (lf 1204357)) (node (lf 6509830161) (lf 8265069165716397735952) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 8855301946572114755638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 108864469516336) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3424599) (lf 8707628905994274553894) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 14362001432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623764) (lf 131956025983066) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131093) (lf 1004417079266902084) (lf 8121131093) (lf 8121131093))) (node (node (lf 5570207763) (lf 107212047581200) (lf 1062947375842476080) (lf 5570207763)) (node (lf 94905178124558541550665770) (lf 10469670940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 891817738707189768) (lf 1826911) (lf 1826911)) (node (lf 8255332411) (lf 1062972122102333528) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698127515) (lf 1116971880478343184) (lf 1062957276547874884) (lf 14698127515)) (node (lf 581699) (lf 1008919572671741996) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 101165002383380) (lf 15638257863) (lf 15638257863)) (node (lf 8658067521) (lf 9002983960264349253640) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 936830091722620948) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 9298275985030361579536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750412305) (lf 8855301948771138011194) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 1004406082942500914) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731940485) (lf 3162467) (lf 7231970444888118886438) (lf 9731940485)) (node (lf 62126769446957) (lf 1008923970718318616) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415255) (lf 8855446074954330406990) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 909835982755938374) (lf 7986798679) (lf 7986798679))) (node (node (lf 46730922074131) (lf 107212853051420) (lf 972880879511109680) (lf 46730922074131)) (node (lf 35738222026781) (lf 9150593952646429409308) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821465) (lf 860268902083624972) (lf 17248821465) (lf 17248821465)) (node (lf 14020102025499227553852) (lf 7231754255613330292744) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10478020865789331144716) (lf 837748699420786704) (lf 1062977067757174888) (lf 10478020865789331144716)) (node (lf 47834057990151) (lf 1135043453861691436) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 1062930883168428052) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248821441) (lf 6936723446222775697420) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 1044936278552674324) (lf 10134560903)) (node (lf 1908921) (lf 113254932512792) (lf 1908921) (lf 1908921)) (node (lf 132506252353681) (lf 138551351017536) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 122609103994954) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11745222791) (lf 3375473) (lf 101166478655530) (lf 11745222791)) (node (lf 133053122240658) (lf 1008892084880769052) (lf 133053122240658) (lf 133053122240658)) (node (lf 66526426865689) (lf 9150593984532266614870) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926621024345) (lf 945866978798223434) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1677910035) (lf 13087801408) (lf 1098989367538040880) (lf 1677910035)) (node (lf 8389107741) (lf 927841584031383596) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 882810539720867852) (lf 1990885) (lf 1990885)) (node (lf 16980549821) (lf 6936741458422261956616) (lf 16980549821) (lf 16980549821))) (node (node (lf 270359) (lf 8264925050528321617936) (lf 8707773037675025088580) (lf 270359)) (node (lf 12175328513094792527882) (lf 7896071250339426730030) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846266603) (lf 1044957720237375526) (lf 16846266603) (lf 16846266603)) (node (lf 3326217) (lf 1062926485121531916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9731907717) (lf 3260747) (lf 9002902902068126203924) (lf 9731907717)) (node (lf 128654538793098) (lf 1080959575597105176) (lf 128654538793098) (lf 128654538793098)) (node (lf 133605092909203) (lf 123159127523406) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 945860937725395004) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 3539321) (lf 8707709972986590625834) (lf 79724190736521)) (node (lf 101717107957911) (lf 100066027552796) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 1004379691844468744) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905641238713) (lf 1044949469739343952) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84628054144109948558278664) (lf 1117015865977405536) (lf 7969840214434912895026) (lf 84628054144109948558278664)) (node (lf 1564855) (lf 105558753935404) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 1044940126306500620) (lf 16443580645) (lf 16443580645)) (node (lf 2105567) (lf 972878683709308936) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 9150422809263519252496) (lf 9002983999846767853648) (lf 1826971)) (node (lf 15906463885) (lf 1008901980485746734) (lf 15906463885) (lf 15906463885)) (node (lf 13429788191944845590572) (lf 1004417077522071594) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440925) (lf 8707709956493916209164) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 828755799856988180) (lf 1204363)) (node (lf 15100813469) (lf 1080943082922999824) (lf 15100813469) (lf 15100813469)) (node (lf 114912858267791) (lf 131953610063926) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 122609640030256) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559947) (lf 3359067) (lf 882796790993518630) (lf 15944059559947)) (node (lf 131403384971407) (lf 16643981336) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254355) (lf 136354475212896) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028069) (lf 972885278027612228) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 1116999919636250640) (lf 108863999754288) (lf 10134659219)) (node (lf 103916399648923) (lf 136349911810076) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 936853734980976648) (lf 778319) (lf 778319)) (node (lf 16980599003) (lf 1062977062656868447) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 6715317483540607893520) (lf 972888582535184458) (lf 14698111115)) (node (lf 1630403) (lf 123151745450028) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 882810540257738772) (lf 16577781959) (lf 16577781959)) (node (lf 8657969249) (lf 6124985642184786214924) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1155205) (lf 3506487) (lf 1062930883168043028) (lf 1155205)) (node (lf 15503581351) (lf 864776894657298456) (lf 15503581351) (lf 15503581351)) (node (lf 1513262256791076880) (lf 138550948364346) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129454063665) (lf 1004418177570586674) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140973579) (lf 3342691) (lf 8560136018197622521894) (lf 1140973579)) (node (lf 11216124826914795126800) (lf 1080987063388209176) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571222) (lf 1008923970718318676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 1004418178912763974) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677893637) (lf 107215269134380) (lf 891820483057057840) (lf 1677893637)) (node (lf 8389107771) (lf 837765192095219756) (lf 8389107771) (lf 8389107771)) (node (lf 843877) (lf 1004393985764278284) (lf 843877) (lf 843877)) (node (lf 139105067245757) (lf 666607514862911496) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186381) (lf 79170474704912) (lf 7969876248729490063420) (lf 103914386186381)) (node (lf 12027736550504384708614) (lf 8264961095818015064110) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 1099000914557960212) (lf 16175145189) (lf 16175145189)) (node (lf 3195139) (lf 828755799320117260) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 7305757411287486660628) (lf 13355835527)) (node (lf 1400875) (lf 123151745122328) (lf 1400875) (lf 1400875)) (node (lf 63228026200147) (lf 1135012667535818816) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153054011731837136) (lf 122610043519064) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9346855575561) (lf 3506545) (lf 1044928579018031146) (lf 9346855575561)) (node (lf 7852236851) (lf 6715398554930970476572) (lf 7852236851) (lf 7852236851)) (node (lf 12691900403601495457816) (lf 9298240000213807661152) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 13872528070710259417176) (lf 1044946177043005514) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3691175955) (lf 16107724912) (lf 1098992666072973360) (lf 3691175955)) (node (lf 139100906021021) (lf 1080963973643681836) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 891789698409218060) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 846751500763267080) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 7084369458605781860368) (lf 9002947964452679057476) (lf 221199)) (node (lf 13893197963) (lf 9150449847353957941294) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1098969576328912934) (lf 16040943787) (lf 16040943787)) (node (lf 3293453) (lf 846777894411141132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1812045835) (lf 3490127) (lf 8560226080294565445652) (lf 1812045835)) (node (lf 26941055131661) (lf 100061195714584) (lf 26941055131661) (lf 26941055131661)) (node (lf 1089990970752647314) (lf 14362001492) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 1044957721713770556) (lf 16577880275) (lf 16577880275))) (node (node (lf 114909770817677) (lf 3391869) (lf 8707836073776157229098) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 102265050841116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16846119123) (lf 860280996443275272) (lf 16846119123) (lf 16846119123)) (node (lf 141303956054201) (lf 1062972121565462608) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330573015638421438472) (lf 79167790186512) (lf 9003056040948131495986) (lf 10330573015638421438472)) (node (lf 11806492703664705601584) (lf 1080969471201902636) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1941733) (lf 1062926485121916940) (lf 1941733) (lf 1941733)) (node (lf 2056415) (lf 8560136001704948105224) (lf 2056415) (lf 2056415))) (node (node (lf 1564815) (lf 8043645186436697161744) (lf 9002984000946279481426) (lf 1564815)) (node (lf 1941713) (lf 8265105211006091182126) (lf 1941713) (lf 1941713)) (node (lf 16980484331) (lf 1044957720505810986) (lf 16980484331) (lf 16980484331)) (node (lf 3359007) (lf 8707800028486463782924) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 9002983962463372509196) (lf 286725)) (node (lf 2214830097) (lf 113259361976336) (lf 2214830097) (lf 2214830097)) (node (lf 15906414733) (lf 9150593962542034059310) (lf 15906414733) (lf 15906414733)) (node (lf 1135039063399416036) (lf 12819300400) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033385995) (lf 3342673) (lf 8560262109091584475156) (lf 5033385995)) (node (lf 33538393350157) (lf 1080966172666970136) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327135158341) (lf 16912449620) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 891820484734795844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155233932) (lf 3539325) (lf 846774590507466800) (lf 936836693155233932)) (node (lf 136902151184567) (lf 105563585773596) (lf 136902151184567) (lf 136902151184567)) (node (lf 2072795) (lf 1004400582565707784) (lf 2072795) (lf 2072795)) (node (lf 9187586568371679461560) (lf 1044957723190165586) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3959644179) (lf 9663873040) (lf 972880885953790012) (lf 3959644179)) (node (lf 141300197728441) (lf 14362001452) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449944167) (lf 860278798225293332) (lf 7449944167) (lf 7449944167)) (node (lf 1958111) (lf 8560199052099731406856) (lf 1958111) (lf 1958111)))) (node (node (node (lf 872488965) (lf 3211569) (lf 9002776801278559600660) (lf 872488965)) (node (lf 319523) (lf 8855419019271705673744) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 8855446061760190873654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 129749620351024) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 1044926379994775590) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 1135020364117164056) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 963883575726997582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908754148) (lf 1062957277017636932) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161207443) (lf 105557411520536) (lf 127555697705008) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 1008892084881096732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1044909887320743944) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 1099008059235991647) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888187405) (lf 702640712344371216) (lf 1062963873617641552) (lf 18143888187405)) (node (lf 1459212463387459588) (lf 1117010363385823276) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642343) (lf 1004413777510744084) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050849) (lf 7674512144379207122956) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 846777894948012052) (lf 1006706695)) (node (lf 1515687) (lf 1080949679992307736) (lf 1515687) (lf 1515687)) (node (lf 14027448465) (lf 113262583201856) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279994892218925104) (lf 1098976173398679602) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5301985295) (lf 3342697) (lf 8707800042780114944038) (lf 5301985295)) (node (lf 7718002739) (lf 783712100156801052) (lf 7718002739) (lf 7718002739)) (node (lf 66526426882133) (lf 1080987063388209236) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 1062958370959122502) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 138551552344108) (lf 1044942872669356080) (lf 85771907383428)) (node (lf 4362575901) (lf 1008901980485435436) (lf 4362575901) (lf 4362575901)) (node (lf 942187) (lf 122604942131212) (lf 942187) (lf 942187)) (node (lf 17249050869) (lf 8707529810309797806088) (lf 17249050869) (lf 17249050869))) (node (node (lf 12684894365) (lf 1134986279256424464) (lf 8707773033276978577468) (lf 12684894365)) (node (lf 1035945575395639430) (lf 102266258800686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 122607895887910) (lf 7449976939) (lf 7449976939)) (node (lf 3293443) (lf 801717702841729036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271623) (lf 3211591) (lf 8707709960891962720276) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 837765192095219736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 9150593972437638709312) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 134152767570015) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175837705) (lf 3309941) (lf 972878685991010346) (lf 26939175837705)) (node (lf 1387172460931465236) (lf 783712102706954268) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 16644776150) (lf 105013293342740) (lf 16644776150) (lf 16644776150)) (node (lf 136905775456473) (lf 1098989367538212938) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642887) (lf 131948912214051) (lf 1062977062656868400) (lf 14429642887)) (node (lf 138551351550108) (lf 102260219002924) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315726437) (lf 936853735249412108) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 1044909887320358920) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 8855256889685120040976) (lf 9002983993249698086980) (lf 1319063)) (node (lf 15906513099) (lf 131953073193006) (lf 15906513099) (lf 15906513099)) (node (lf 68727060930667) (lf 1004406082405629994) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375385) (lf 1044936278015803404) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 747678905225494548) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 131951059927056) (lf 4362346521) (lf 4362346521)) (node (lf 44535523139655) (lf 102266795671606) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 107764957872176) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 3391829) (lf 9003056024455457079316) (lf 11476770955)) (node (lf 11068532865974057410572) (lf 1080969471201902616) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 48933972254741) (lf 136353804124246) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566579) (lf 1004413780731969604) (lf 8389566579) (lf 8389566579))) (node (node (lf 1543675923) (lf 3441023) (lf 945853783786012720) (lf 1543675923)) (node (lf 1531963) (lf 8855301932278463594524) (lf 1531963) (lf 1531963)) (node (lf 16980385949) (lf 882810539452432392) (lf 16980385949) (lf 16980385949)) (node (lf 8389615707) (lf 1099000918718709842) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 981863889643962384) (lf 945863686236028996) (lf 10537361555)) (node (lf 1153027620231151776) (lf 16643981356) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 81370236190740) (lf 6912794663) (lf 6912794663)) (node (lf 8658067577) (lf 8707800026287440527368) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 882786895388868628) (lf 4630618117)) (node (lf 1867908) (lf 9298167898639304491024) (lf 1867908) (lf 1867908)) (node (lf 8781650092016033906830) (lf 105565599039546) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 134155384815664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321394720907) (lf 3490145) (lf 891813892429758502) (lf 86321394720907)) (node (lf 62126769446959) (lf 131948912214040) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748119) (lf 1117005965339295822) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 1098986069003329604) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 113254932439064) (lf 891816085010481200) (lf 7748434236364146507923)) (node (lf 1548349) (lf 8265105201110486532124) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450596896) (lf 1062972116733624328) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68727329366077) (lf 630578717843881992) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10477894764999764770828) (lf 9150287701274697891856) (lf 1044953873154637912) (lf 10477894764999764770828)) (node (lf 125357547602052) (lf 1135030259721961516) (lf 125357547602052) (lf 125357547602052)) (node (lf 1621361843598311524) (lf 1004421474092253204) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 17249018049) (lf 6272640659568023879692) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 936849887495585812) (lf 4764917767)) (node (lf 15637880999) (lf 102258474057752) (lf 15637880999) (lf 15637880999)) (node (lf 16175079633) (lf 123158187999296) (lf 16175079633) (lf 16175079633)) (node (lf 141303419347177) (lf 107764488331332) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892722831) (lf 3309933) (lf 9003056034351061729318) (lf 13892722831)) (node (lf 133603213598867) (lf 10469343260) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 1135039055815114836) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440393833) (lf 936859785985917002) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85771907383428) (lf 1116999921649516590) (lf 1098987168514752560) (lf 85771907383428)) (node (lf 68723839311901) (lf 837769590141796396) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 860290892316508172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050813) (lf 8707610875103090622472) (lf 17249050813) (lf 17249050813))) (node (node (lf 12684861581) (lf 95667175669776) (lf 9002983988851651575868) (lf 12684861581)) (node (lf 50033081278475) (lf 105564793733166) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255266891) (lf 1004418176765280294) (lf 8255266891) (lf 8255266891)) (node (lf 3211529) (lf 891789696731316236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188963496369373188) (lf 3162443) (lf 8560172037099036901396) (lf 1188963496369373188)) (node (lf 129205167055019) (lf 95663149137944) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 13825114190) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332403) (lf 1004410481660166204) (lf 8255332403) (lf 8255332403))) (node (node (lf 44533509398537) (lf 3424633) (lf 7305757423382114566186) (lf 44533509398537)) (node (lf 11437512784544503578646) (lf 9150368772665060474908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 127558314950719) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283609) (lf 972891875097378896) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 18143619751945) (lf 1080981565829988387) (lf 972878686527881266) (lf 18143619751945)) (node (lf 516143) (lf 1135009369000722476) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1004418175020449804) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 9002812823478508863496) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 837748701165731856) (lf 9003074066341757288518) (lf 1269911)) (node (lf 13624713357) (lf 8265069182209072152622) (lf 13624713357) (lf 13624713357)) (node (lf 110016824881924623630630956) (lf 909832139498405930) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244315) (lf 7305757406889440149516) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 8707610881700160389140) (lf 1597573)) (node (lf 6510092321) (lf 8855364976076177129488) (lf 6510092321) (lf 6510092321)) (node (lf 100949364644900102929432590) (lf 113261912113206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 111063492804656) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3490135) (lf 801731996492890150) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 14630469656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308436063486509076) (lf 136354072559706) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566549) (lf 945863686705791044) (lf 8389566549) (lf 8389566549))) (node (node (lf 3422773267) (lf 878287698908119056) (lf 1098976173398310960) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 119857237147676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1004411577682149384) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 1098997064119607384) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 1134986279256260624) (lf 1098986073566904388) (lf 12550627475)) (node (lf 614467) (lf 1117005965339246636) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 101165002645524) (lf 15638257831) (lf 15638257831)) (node (lf 8658034801) (lf 8707908112678497615880) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122437) (lf 3359031) (lf 945837291111579668) (lf 1122437)) (node (lf 10847144912192639614982) (lf 85764859985944) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843434513) (lf 12482936890) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186161) (lf 882810542271004722) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10537279629) (lf 3195235) (lf 7305757421183091310630) (lf 10537279629)) (node (lf 62125695672337) (lf 1117010363385823256) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116164807) (lf 9150593980134220103758) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 936857586962661446) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329107) (lf 1080971123422527516) (lf 1044938474622779440) (lf 1946329107)) (node (lf 68723839311931) (lf 9150666010240467468316) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272225) (lf 666609717040283660) (lf 15101272225) (lf 15101272225)) (node (lf 14020102025498824900668) (lf 7969624018563054534664) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10478020867438799912972) (lf 864770297587662864) (lf 1099005864776204392) (lf 10478020867438799912972)) (node (lf 12027736550504854511682) (lf 7084369475098456277038) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145191) (lf 1062972117538930708) (lf 16175145191) (lf 16175145191)) (node (lf 9482761497348356702400) (lf 8560036924712169029644) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1062950677062189076) (lf 11208302727)) (node (lf 1908873) (lf 5637505048) (lf 1908873) (lf 1908873)) (node (lf 1080987069898670224) (lf 8855365002464456196160) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464107210014928) (lf 114361558098000) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13892706439) (lf 3441009) (lf 846770192460939306) (lf 13892706439)) (node (lf 133053390676114) (lf 1080949679992438812) (lf 133053390676114) (lf 133053390676114)) (node (lf 66526963769369) (lf 9298167937122211463254) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872528070710259515496) (lf 1004418179181199434) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910023) (lf 1116999922857476160) (lf 945870276460675120) (lf 1677910023)) (node (lf 68723570745373) (lf 100061195714604) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 882782499154460684) (lf 1876163) (lf 1876163)) (node (lf 16980484285) (lf 8707628889501600137224) (lf 16980484285) (lf 16980484285))) (node (node (lf 270351) (lf 8855220860888101011472) (lf 7969930296323065118788) (lf 270351)) (node (lf 12175328519691862294538) (lf 8043645202929371578414) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726091) (lf 1062954526560845862) (lf 15906726091) (lf 15906726091)) (node (lf 3178765) (lf 1098955282677366796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79174032212100) (lf 3342667) (lf 8560199058696801173524) (lf 79174032212100)) (node (lf 128655344099466) (lf 1116988373152940056) (lf 128655344099466) (lf 128655344099466)) (node (lf 1089990970954113218) (lf 131955220676686) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 1004418178241675324) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059465) (lf 3187075) (lf 8707746001783609655338) (lf 114908697059465)) (node (lf 135802102669491) (lf 819740899725983772) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844703002650) (lf 1004384089891045384) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 136905641107641) (lf 1044957723055947856) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330573015638421454868) (lf 1117024662070427760) (lf 9002893911361545863218) (lf 10330573015638421454868)) (node (lf 1564847) (lf 963875879145439276) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 1044912086343999500) (lf 15638241477) (lf 15638241477)) (node (lf 2105535) (lf 1062950676256882696) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 105562780467216) (lf 8707908152260916215888) (lf 1237135)) (node (lf 1712325) (lf 1080959575597416494) (lf 1712325) (lf 1712325)) (node (lf 13429788193594314358828) (lf 1004418177033715754) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3473693) (lf 8560172032700990390284) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3440943) (lf 6936741465019331723284) (lf 1597579)) (node (lf 12953329809) (lf 1116971880478834704) (lf 12953329809) (lf 12953329809)) (node (lf 131405666967695) (lf 136351656640566) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 122610042732592) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559941) (lf 3391835) (lf 891803990382477350) (lf 15944059559941)) (node (lf 855780147877691534) (lf 16912449560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587159) (lf 138553498501216) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982863588) (lf 1004421477313478724) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 85764256006168) (lf 111063023042608) (lf 10403094675)) (node (lf 138001394393267) (lf 138548935098396) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 936823495659749384) (lf 1843423) (lf 1843423)) (node (lf 16980598971) (lf 1062977070374420584) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 6862891436130552741904) (lf 1044946176573243466) (lf 14698373275)) (node (lf 1663171) (lf 131948912214060) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 882786897200971796) (lf 16577781927) (lf 16577781927)) (node (lf 8657969217) (lf 666609713886167052) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1220741) (lf 3522871) (lf 1098959680723877908) (lf 1220741)) (node (lf 12282290311) (lf 10469212184) (lf 12282290311) (lf 12282290311)) (node (lf 1513271052884099088) (lf 9150566947541339553850) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 111225898279995991999184944) (lf 1004421476105519154) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3154255887) (lf 3178857) (lf 8707709970787567370278) (lf 3154255887)) (node (lf 11216124835161333678096) (lf 1117015860944044056) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9076798002144061472918) (lf 1080981565829988436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 1004421477447696454) (lf 16712130743) (lf 16712130743))) (node (node (lf 46730922074117) (lf 360483) (lf 909834881834975280) (lf 46730922074117)) (node (lf 33539064438813) (lf 864786790262095916) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 860280996711710732) (lf 876645) (lf 876645)) (node (lf 16980599021) (lf 828743704423596040) (lf 16980599021) (lf 16980599021))) (node (node (lf 12684861595) (lf 963849490866208784) (lf 8560172059089269456956) (lf 12684861595)) (node (lf 127008023109831) (lf 8855256906177794457646) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 105014500917286) (lf 16712016101) (lf 16712016101)) (node (lf 3219847) (lf 6936741460621285212172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 7453331363877431509012) (lf 11208417415)) (node (lf 32438747504683) (lf 131948911886360) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033483997203) (lf 8855401031261475225664) (lf 50033483997203) (lf 50033483997203)) (node (lf 1153054011731804368) (lf 127556168122472) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 26939175854093) (lf 3539313) (lf 1062942977795948586) (lf 26939175854093)) (node (lf 7852154901) (lf 6862972507520915324956) (lf 7852154901) (lf 7852154901)) (node (lf 136904298930391) (lf 9298276029010826690656) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710125199448) (lf 1044946171204460618) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 5838921751) (lf 16912449571) (lf 1062964968028782640) (lf 5838921751)) (node (lf 139101174472861) (lf 1116992771199516716) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 1004411577950584844) (lf 1990891) (lf 1990891)) (node (lf 1056863) (lf 882780298319101960) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 100065222246416) (lf 7969939303522319876164) (lf 778267)) (node (lf 129207314800843) (lf 9298023799943902789678) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 1099000915765919782) (lf 16846250155) (lf 16846250155)) (node (lf 3326221) (lf 882806691430170636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2885787659) (lf 3178833) (lf 8707800032884510294036) (lf 2885787659)) (node (lf 59926672416811) (lf 1080963973643681816) (lf 59926672416811) (lf 59926672416811)) (node (lf 8929206034056095482002) (lf 14630469716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 1062972120223285308) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817673) (lf 3416479) (lf 9002983978956046925866) (lf 114909770817673)) (node (lf 9076653869361651925142) (lf 837755298235498524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 74771018940424) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904835801273) (lf 1098992666073096272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 783705503086870544) (lf 9003074055346641010738) (lf 1269787)) (node (lf 11806492703664705601568) (lf 1116998268757737516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 1062972117002059788) (lf 16443547845) (lf 16443547845)) (node (lf 2056383) (lf 8707709954294892953608) (lf 2056383) (lf 2056383))) (node (node (lf 1826959) (lf 8265006115321614434320) (lf 8707908156658962727000) (lf 1826959)) (node (lf 1712269) (lf 8855401021365870575662) (lf 1712269) (lf 1712269)) (node (lf 139104396091621) (lf 1062954526829281322) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408159) (lf 9002947933666353479692) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p35590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ac33492a30b1616348cc90b100c6091489286350be20a2c13f8fe521ce0ffc14c829b08560f12437d27b0bd91c2e38f878a8e0f1c2c3b887068a9b00ac94a454b8a960e4c94a454ba52a16048d9886f0a9a216c3df888110b21eec444854b09da13ec44f91ab20a6199c236810d0a1249d601f814e8a97152c0dc8f750aae154c1f083f107ca0fcc20691b123463f940748633087d21be249848720a646ac091927c8a9b15941d4454b8b0246cc2b28583232249d4944885d0f861f6c42c87bb116a20440dc8f750b0646441c980911fca009c04b90e7251608a403c801d0b0246cc2e6854b251e45ba0dcc1b9252915164328858837306e42a28fe5011e439c2c091b30aca49d442c87bb102215f42c091b310de19a48b7854d0a8e06e403c801d23624a5c2a5c555254115162c091b310de19a48b7854d0a96151c2a281b900f200742b285550afa49d48d888590f76204493f90e7050a4a861349287861e0b5a93fc02f25424a341469186a4fb155c2aa8487250d21be94481b90b0246cc2b28583232249d442c87bb10de467404b809121ce3f94017828524f921be2e581b90b0646441c98079003a00642c091b30aca21bc45a83d5081a4ab48cc858b0a9e49fc11492ab21ce461c397808f0bea0a347f252ad8aae15441e252ab845208ac873928d22dd49fe1c98079003a15942ab8555119223343dd87c310de21741eb83a509da121c93f52a98a9e4a9e46488f711694a9631a85f0a5470e5c2e5854ea533199c33491ab025a45ba2f7c6330383172c2f841b98372155c01b80230afa46c42c191910b0246cc2b2855303823f9401785ef100e036c94c885b0f7e209c12490b1224a0a2c15e8291052609d48735299872649cc1d69053090e048c8d552938b9a0a142f85235878e4662403c03700ed17be2be927b236107062be91b10382461c403927b0afa46c42c091b30e5e17bc2f94807a30e15f48d88289224917be2b285ef1195070672e8e5b006e06e42ab80230382414c2c19191072615f48d8858123661594939912510b618d42f7c7bf118209242d6858d216107060e281c924b203d405c41b98aae004400d92930afa46c40dc91870b06464401780311fca414c0e49298837315942c091b3008a015c85880592332162c00d92930372439c14185cd0e5e07043dd923483830a0c2e68003044e15544038811046e09a416e82ed061e0b648b741b9a526015402980110b0246cc2a98e5b1cba160c2be9191236200bc0188fe520a609d414885ef017206e40e082008bdf036c2f79124a5274a4c87380572162160c8c880592332162c1ca80450aca0ea442c87bb100e089c2a98275052208d2950c565075221643dd88b50afa46c42a7929f0cd21cbc8b7928d230d4a4e2c191910afa46c42e6805923320e542c091b30aca4a4c8c382830e5e4a7e1d485f5253b217494dc8e911994a4e02b90b10b0646442be91b10b9a01648cc8227072a159494b929b1fca01fc1d488590f7620449498266a5370154029801b0022155c72d8e5d038a08040de92998d5202e20e2c1c501f202e294bc27f22494a562c19190a5270a4c8925283a5062042947c22b0aca19a42a7858d251e42c2948c6c902d20bfa947c2491eea4494073828b014d4a362aa831b05ad4a2e14292898afa46c2943d1ab09f611f2942c86f250723dc42c527d8afa46c42e6858323220e4c2bc91af075221743e188cd24f94a067ba80e7224949fe23e91aaa4fb17c493dc635224949e600c801300ed49de07d8076a4eb0e4c9399053003a004c1d4802f1fca072c0a452738ae200c424983aca4e31b240b484bc913f13b427d91ab0732199c08a846c8fff078c44f88ff0ffd49be37086ed0f1549b60ad86ad02f61b74935c7ed116223ca934c44524cf186c32e526583d2079c15287810601498e30e82a482a30db40ac86af05e21b7441b890b11d5052e0a880150295498604780b8a4bf147c29d45f78dce1be43c545f38bee14fc2f94661a4b2051a32dc65b0ee6198292ec5cb0be9496e8c58247217d17be31a856705121cbc15e882710521efc3e188cb118617bc2a185aca4b3047c08e8200a4af16bc924d249100d4956313842a85470ddc15152378012000c91b5253a4420802928c5250855203e2bc858123d51f2e3e5880e90db2294436522fa45e2042927c90b11a9493647b886e90cb1eec432524b800e00042c68234a49323dc45f524791ee2042922c86710e1490e39785f4911b02e400e81468f8b1f1444652418012000491fc58b077548f63df88c0a47716bc2a2869890cf1efc43352398b0608ba91bc5cb07a948d646485f4a46717d4918c86f245f23dc464480991f22022916c5790b0615f48f4429f86ee0a7a915c8f7100d48a61cd83aea44f16342d74ff78af2160c7fb5225915a488e46d87e0a443058c0b3802282c305940b08022871f0dc41c7521f86b2086c1c7521d9082242c47d438186d20e0290dc12105a91aa6039807500451a8e35485550d4543d6145827d21e92ade26984d1098a2ada90cc3391861485e31e86392369485609092138cf60b52908c55b059a0912907c7770ede064c194520da41a18e43199136a41b44e431e91d099b3016c02f820099a7334c26884c719a1334e66c84c519a5482e1c9848f074d4826146828905063eea903c21706fd) (ReplayFast.packedGroup 6 0xe5c1e943d7872e0f5a1e8c39707a111b61cc846c8a5b145c29645298a2e14a2295c5170a550ebe10b906c87370e6c1d7531586e24c521c8c22307214c661b99318a63f0e8498f52c1842a4b028d5c7a123554b7e2e892dea56b1a1495a5273872649ca956c059255945be1b5916e8f7f0e543df526386ee498a407c583101d0a861bb82a0885f149421743e1873e0f82214c5250851109e2928426885b149421642fd86ea0bf2180c37506010c0e1ba830288ef0e8423b432d86e60cb2193c373064d0c961b9832488ff0e8423f4479874211e21e3c39d078d130629184c0897f148c25f44bd8a4612f217dc37505f50bfe1ba82fea43f0dcc90f43c9873a0f221e2c39d07890f061ce83c087870e741e1447d874211f225cc523097112ee29184ba87170dc41c5438d86e20e321c4c371071113fe29084fea3bf0e748ef459f8742167a964c21b259149c62919270a5230dd494853498aea1a829a3c61d0cbd4d1605b92caa68705dc9a0c8ab0fd723c43f5533f8246053a99ec0310755225e4588896907723c441d533b8c3a196299cc21b071d4cde2fc85ff0ac5477e03185a10791420e06a80d100450eae1c983aaa0db145c3d0852ca0d741b42418491091a41aa836d0830916121c8365083a106124c8ef447b874211ea99ac377019a498a999c79909a24c9c998c20b265f22cc0d887fb90ae1fea990c217264114c628b8530875f00e41d7532d89aa13442638ab4a657186430b8562a65322ac477c8f111dd4c9e28b820b0a59318e62d8c5f08b6318a8f0d07323ce12148f0447b8d0a11ea992cdbd1e1e12247585161a29640fc244916088f704b423d53238f4a23042cd8562a643145c3d0852d246a0e02194c3730651334e55b8cd308b6335298fc12308f94c76291851f09c9167e290852308ed166e2cf859b0f154c6e1d0812308f54c6638f8328a62f173411482830f8523063d288c0a62b1ea41c65313874211ea988c58b009a16bc037930f918a1f4e45287d2a61b0e742ca83c4a49f453c8aa840f22b9206e927881aa61702fc14b432b86e60caa984c3730e3e0caa983c5e1012e09da982c78f0d261cca152c37705494c0e1b8821b07114c062c0822ea5ff4bb497b4fbfa5fe3f147df827f1fe93f16904827b1f894bfe7dd8fcb05063f5287ac28721e94bf62b585ae84c708a403f8262a5f70a8497cc6250c42158a26ec49b09b90e9e1c983a6a5ef08a403f8268a5070a149414b35975a28b40508b34a5eb133c2668c9ca5e73f940b88fa087231ed41c852f18ad60eaa977c24705fe0912976d2470fad4bae9758f5b01d23f22975c0eb01de3cc2974d02b1eb605c48924f539ea640740b890e6a5cf1de43b78708a5cb1e4439952e386e619dc33d832ca5c300bc1d652df8452022413443ad8ade0eb2941c56f0b9a0e4c114807f005e09a494183ac90c3229443052dd8b021a8296dc03d045d4b662bd87530d414b5e3aa86a2a5ab218c3f2c8490fc94b4e0a181b0a5a31344296442b8a3e112c067842a902b0dc43da822307191f8621c82150f3a145c308836f017e0c3c45388ad1216236c3fe881b12121f8446c92cd052e03c407986430c8a09742c6804b00fe009c2e6856704d2205c40a88a511d21f1c45c880b001e153c11b815d0d66078c3b6817f0e1a0caa967c7b504460e3a966c61106de0ac405f8294a597033408352c986be4b1e3d4838ea58b18442f58642a5871e541bf52c18a2e1e7421c852ea57f087c1c752bd872615bc1d452438ada490a95dc7190f461e2a95cc39d0a4a148c1e446fb84424a3229dc7b50a751ba637486fb0f15042e0448266820b042c0f48104a56f40bc0b891448a77147c111853aa56b04b423f42ef86da0bba035c02b075201ac959c7bb10b546ae1b491aaa56300ac1d452af88e632a2955c5232442008c0c78200a54f242c40d52a383d607f408152a18a2e14bc0d7929991524a5e47f87f2a52b135c0a847198e361c642b1528f843e4a360668108a5170dc43d7830707214a261b88390a4ff0774078527d830a13e292ac52501b2495293dc517042e46ac297923590a622be45888aea357085c1c1519980764964011516f8e2e062c18b48cd86e61c9c460c6170f15227e29083730e521e2a437c22307212046342812d05a91f3e066821f02011f0e2a792a70be91efe2c780510779157604a855d0ab209e40cb80228f7723e43e7454d8c3a19720dcc1b90af246ba2a5c5cb233906e60dc8f750b0646442a6854b233a0e5c2b2857d23620ea442e87c3119a172c43781b91eea160c8c8854d0a9646741cb85650afa46c41d4885b0f7e230442c87bb116a16048d9872f230e227c85888110036018c95591990b161a3c95148118aca06e47ba854d0a9646742be91b10b0646441cb83a910b61efc46088110aae154489286350b5a162c91a489f844e1634951868b0b5d20460dc8f750b0646442a6854b233a0e5c2b2857d23620ea442c87bb111220442e585812366155424c889f22de0b5c18791ab0e5e461c94690e701124aac94b8268a35706e47ba854d0a9646741cb8583232215942be91b1075221743e188cd0b9621ba8b7c10d253204b48d5848708d5227e0dc8f750b0646442a6854b233a0e5c2b2857d23620ea442e87c3119a21643dd88b50b9616048d985570aa2396c72e916f2522)) (q (ReplayFast.packedGroup 6 0x2842f58791040e4dfc39a8185120a33143fc8143036d4dfe3c882070bd602849bf5405920e06ca59ad40319921a5c59a8bad1fae17ac204916aa8070adc5d653f98ff2211a40ec84310394dfe9bf81b2a5e34fe459b89af15b2482e2f582b708721e4c96092f1115a1d8c90553f9a7f228429ffc56b07514fe69fc93ff194149f6025858d24f950061588b4aa7ff4d5421c872b0d462e8434b8143029642029fec9070e654fe658e84310f26082c9d388a911c24fe451889c50bd61cdc34b8a1ea7f748f445a53f98862082c9d388a9252e4fe45d880a1036e04e456153f9a6aa2e3a9fbc239054a07dc18053f58b42018c1e3534d81b24d329f9c02f27e30ea49f7c0a727db1f7c431538784d2012c3e38816826f04dc9c353eb8b5e4fa691e885aa7cf01949f2c2310b4a096a9dfc373277d46f68e79063092646f29f1d2d10a594f860f88108a7bf0d2c9e853dd8fd6213c1c153db8bc249429e3c20b09a604ec9e39326a6d3085c9b453d98af24b6a9ebc03727ab15f411753d3912a22aa9e8c38103664f3e3fc8852a57f224c45385308487090c165802283231ecc95f418f831e064435453cd81664aaa9e5c18f0322008a963c21f258d4f2629893c7a68205f29dac611017e229c45692a72446236496693b501e14f162fa88d18fbe23429e1c6c10f154f0630a8414a77f1c8c194867f8cfe1e2a9dec21b27771ecc1c753b98c2a0a529dbc03f26014ed61428642a76700fc11753b18ee60a929d7c853275b22bc29853ab805e02aa9d4c05900ed4e9e3c9852ea74b097496647e185621f829d1c77b06554e860c1871106314e7e2ec8272a73b1e549cc539b8f66197a9ccc3810e6a4e5e470884ca72b212445d5393912a12a29acd3590c854e46298934102f54bc63ce92f125814e3e14f82a50c4209da2a6c44f0a994e360b08300a717031c20b53898e5213fa9c3c18103614d561058439056e02849609355115a077491180f0a70b10e415c9368a6cb183c9b2537387024dcc07853838e46065c167832ca7031fd43f58176a6ff1cd4483c7fb120d1fde0d987f701e14df60a98200a6f74bc4297527fa4fe06ca9b7c15b02f54d56105936e91f30f6492a48d58e2223e4308825f11aa4a9c420935505291d7605b81068c8f04ec0d846418c8e1d743205379841614ba9bbc20926eb1e7c1c053738fc6214a40cc0cd05450a3e1c0828f103221429b8c7a107014dbe960936da53206ca9b5c0cd269d4da63d0838126cf48d42975365818210529b1c0c125854d8646c8644a6bf060c0d9535d90aa237a9adc7b910b14d669a88530a6af1fb4429535583ba0c6227bc1850e1e116c27b53538a5e4d4645788dca69f1874151534d8c4e0a8a9a5c615052d1fde91187f6a617114492f52fb8f8a217a978c73525a3238445452c5a5824b0e91280f2a5630dc41c852a190c2200294fd12921aa446c9418fc880ab086c944405380a60154100527d8f8e200293dc0c101e549b63c9852ca4cb121c817523f9e5e3da41428f50a1bb3f4c8b3828521b948ee93080b901a20a7a905c8d90c85481e30e82a0a3c304b434282d6a0db3da42b78f5e9f8b1fac0bd47e186e61f82669c393253d244e2b4923a92234cb4669490f86ee4bea486c20b254101ae1c9806a9217133c9364909a0d6478247fc2871f8923f63cc92d091f31e4496248f786d249ea460c02b25e11c6e38d88c091e30dbc98548e986d24b0a1d6c393075923961c992b08217174408548db8a3249f2458c1eb24c921be3d8886e914b0e5491f41c5806607121c1c36907050a561b7829484cb08a41324269845209a2135c22904d5099e11482668a5f145c29743b7872a0eda1dec39507790bc61b682f0846f089c11b4235844e08d214bc36f052d0f561cb83d4862b0dac18a487d86d2481a1bfc36906fd0df61b4837c86f70da41bd43a987260ea242bc03124150e961c983a488d70e6423543b9872a0ee21ddc3950775119e1cc846688df0e642374469873211a227ac51909e913e628c84f8882b147420a47fd90ae1ff242ac85710a920fe42b883e906b215c41a482390ae208a0f1c8b103c51fe645887f8909322c443e47e391621f8a3f6c8b10fd9003e424800e905b212441647df90921f7a3eac8490fa91f1e45287c6910b229444247dd914a1f7246cc8db11b121ee46d887a9033236c40c489191e22242419c8f110652256478889491c323fc47e488f91fe223a421c8ff108520c647f8830916f242c45b47c992161f2244ec90b1139224e485889290f3242c43c48419216210241bc90b106d234e46988e49137234c44d418d91d20632441c8e9110521ce4748872905323a441447db91d21f6a44cc8f91131220647c8880904f23e4413480591ee20123dcc8f70f71222647b88888edb244c3b648bd921a1db245dc9110ed922e6487876c916f24243b6467391c219ca2a7c8b90a9d22d645b854e900b22d42a74803917a153a400c8bb0a9d078e40181e28ffb20140f147ef9002078a3e4c7fd03c506363f7818c801f1f2400747c78f8e003a3e0c7c1001d1ef63de800e8f731ee400747f38416145c29788a911fe1fcc0c181b111fa1c4439988a71216210416f831686270dac189431786d60c5a18cc36b063113de28c84f6894f146c25344a98a3612a2209c51d0825105e28e841687a7) (q (ReplayFast.packedGroup 6 0xeac959806caa530dcc1ba89f3058a279aa8ace511c0e352c0269514aa4f092468455259cc639442c59508a9db0dcc1ba837704e653b41384e5f848e397c2b59523848e3932a90c83b0fdd547e0e68148aa3b49ac0bb551b8af61d4434f551989f611daa8bc04d00dd5456073806caa27157c35040a381ce1ee43eb80a2aa23004400d814caa1f0dcc1ba837705a60b442ad801b048954361b983751d5a535471b550b80fe029aa84d5051c0d015ea78837506ee16142c5824500ae3452a83c37306ee178404b8278aa0b18d42d653fba7f616baa81c5cd100954062e883d4a75b4eb441e54ff81ce03a470d486b8f8a21aaa7ec2471cbd53ee28e80c703c553e643387bca9ef219445254f58f121ddc218865f03fa10b46ba8d5b1ac2350ca79c40f0c7a285aa78c37506ee53be2d08063048953b62ac94eb80320912a74c58b076d539e31985f0a9cb12aca71c059078d538604485d107ad537e04080aaa9bb14cc27154db90c20eaaa6cc83d0fda05daa6bc6790d3d53461b98375297f04b434282d89baf14cc2754dd390461db26e4c65f080219626e2c37306ee52fa021c0432471370602192289b7f0dcc1bb939e9b0f114c0834cf9a9a2361c6e094d119f20dcc1b88d3b839e0d8267ccdbf1b92375c3c481fd0eee07ac69d828b1b8a094c12a8cf90202374c32c80e70c6a270a6edc567254937261b983711bb60d8c6c38dc19b920dcc1ba8dc09bb7361c1b983750eae37246e0c2e105b6376c6e094d58cf60b4aa69c57d25b553469db8ddb06ea0dcca128dc129a2534c1b9837106c1534e9db837506e650946e081cd1bb6534616e8dc8a99f095432c54cd80fe02aaa65c01d0299532602094aca98f1d4c35154c58aea1a92a61c7510d45530633c87510d4d52fe047827085930b2440254bd8d9a0c32a5dc58b297301341de54b78b164bf2a5ac4ab263552ce338811b08d552c6091814ca95f15fc1cd54ad8afe48a2a55c0412451507e308941ea903133ca4054a986d61c4445b54a7867a0d2461754a5906e212aa51c79f04260ae49b954a1a942528c63a84371419528e21c8433140d52865078c77086a326a23ac55b078a11d426046838f56170432c467f8d0619faa4fc7110e69527611084550f62497aa4dc1e924a152660f784fea783031c9e054978ee21e0432c520f842a03049078530a92b012c015806f25660e9aa0cc7932831524e3d68704a92303240658022a91f060ca46c711062d522e35b815f05e1522610f9487861651f2a42c2a5271e1dcc90f53a186ae097c9d0548386ae0d0c5b5548182b61ab425348459076211245ec843117951fe9688736a8fb1ebc944483f8a6251dc41f88b2a333023c8cc46d78d5e1b5aa26d44d194151ee2198b1aa8f3130c26b84cb09722a529b6c20b030a4db4296547782b21abc1785475a36a1b4c8dc5473899e135465e547195324bd4645545da8ba2a72a37c5eb0e6d51b60b484c0a72308449c8546b8e1e4deaa34c21102f5519e26584cd1539519635686d8a8c705640ad8b58a8c30564a2d412b8256049c100545f89a63212a2ec4d11525516e3cc821109ae4e42a2cc5bd0cb54b9638792e4a8af083ca2ac34911d121be1ba830510dd514e1b98193040151460c9832aa89f134c99053db84ea187c9ed544d886631e2a25c0b7020932de65b8cdb146210d465d4cb7a89610e421b8cb6a89728b42198a18a893189c06c842ca88f2844a238ca0a81b057ca06544788723272a22c08f28854fae9f583a8a887176413a544184ea024c0478106a6e3085c9b8543f993a284421a8c78a87b064c98c543b8cf61a92a1cc213259a1e7c953884b070550de0c292d286331c5c18c527f840e1f8c3fc927ea86b0304103843528674e9ca18d22501e150be0af86b703c620f417740e383060dac10380e3035a037c07387ef0fd605ca071c7f50fe21fac3e480e302e550b60258236903b189c40e542b8aaa4b6aa14c5df04ed509e0d881db02e5508e3878734a83f0ac432153f9a70206da59ad3f903610e4659a839118a550760298076a41f105443dc87b11590e461c88a31143e1e4434b920f06b24b3c516850914521c3c3c68994a41f27d49078994a8370b148b75403858a0c5a907c7110d2e1e440a089c50bd61cc4480920b90660baa3c6c21128350e461c88359243e483c161878d259e1cac351941f24161a5c89d82b72806298410a843902825074297520b9992482c5d0541f99b62b0c666821502821a5c269852d283b0b9c41a88b2a82f057ca0b43918a1a0e4439586a3283a1e44a0f82b728460c149058cc9188630a434b8141058a445c81f942582420b42a10c169097d507666d87932839507e5d68ba116da1a5c388873325a24b021c8d2890f1a0e241b883910e561a8ca0e94072842482ca0f8cc8a847482c55f54219742298434b8141039a40faa0fc6972255507666d8c451586333410a87110d2e506e26994198a5a4b4439954178a360dac35b82c5282b0bbca09c83f0ed9504606080bf17e14dee3c9937aa81f08ec1525083a1060a9240ec0d905490c6612f92cd103a0c62a06c6b705dd502e92a930726994bc6453852e966b2c7450892f1166a3282a04c01b028d501e15b8b8e987f1c443878c3ea6ff0c149448cc58ee21dcc9fb4b358e561a8c59a8501171e33143878c96998b) (ReplayFast.packedGroup 6 0x4bda714c71f0eb1386e2c6942c9c2f20243de4e1585e60b526ffc6c928d937ee04085cb24660f526f8c235057a202e414880a9bdf13ec98f4d818f4214ba6bdc6f725ad35d610493d09ad715ec3534d5b82e201ba6a5c2b10469350e2e685f49a7f15eca604d358dee1a92692c6f70d4534763cd86d90706215447a4d15a5fa231443083a48f971f2c4314d09a9b62032678c37306ea3464169855519e24b6c6c04cf186e60dd416985551a1233c496d8d3499e30dcc1ba82d105a615542af8377003a09e43318d251a2a33c496d8d5499e3124c96d839300ae089c6a58d3f04a609542e68cf11aea23042c692a091cf34744734d259a3234946ad8d431af60dcc1ba942b05a5350e1c994d100ae36fca698d6b1a7e121c6a5825304aa33c46ba8d43009623042c6829310b248ac11a4de18eae0d8a68acd150ae215b46adcd5529a63a9a68ac37306ea34542b794d51a4b3604a698f249a3b21849394d1986e60dd4a6a4d1585865432687c293168134261b98375284933e624483aa942f162c02685ad00da10dc1dd48a58c6616b23edc06d261e16b202bd53119f2015c45287db1aea09240138d248fb733e41248057114a33e43ed8027048e352a3edccf900ae22946878cf1048e53c468a83a30fb61794a98878903fa1ddc0f581010cb2340431a8d5b11864a6c6f785cb1a39229602b88a50056346467c48a5914a1f6c50b83f31a11285ea9881fd03d63a841fd8109142e3882684c8a50fb633e4a7881fd03d637c46f08e8507f604246848e149be307f40f58e8b07f604246848e169bc31f6c45280571a560ffc0fe81eb0212342470d4d2b881e48dc9229240914b092467c47db80ae33e412487db1a562294687cd0f0056009c6aa4d0f9a1e00bc67848a599f20924a9894f10f121ddc1fc83ed2546197c4528d2529fa33c2452d53119f253c401388a49a5735ec0138d2a8fb7000ca988cf929e21f6c1fd83ef080e3be47718f1b1d8a103c920886910e60f542e894ed1bfd1f6e67c87db0056346612395268fb733e4a9894f10f1207f43bb8e851d423a9c1fa8401085e3a2c748840f1bc2197c31e8c7680af33e402b87db1a323784a918cf9049254c43c481fd0eee07ac1fd84070cae3be40848f1b1a5618f40778df09bc3383c2038e289a331f6c02b953119f253c468c8249048e388470a8e0f1a020fec1f7804d1ab6386c70b88bf081e53da68cc5e50fb6015ca988cf90f1207f43bb81eb0cb20924684810929da0fec7508de90c6a09fc5c64d098f121ddca9885e50cb233e41248a170c6a34246f885cd0b9654b41fd83ef1d9e03bc68c4a17aa623a8450b83ef1db9342667c824704921e243bb95310bca1964a7885670c6a37c468485f1119648f4a9183fb1ab63adc0778d149a130ddc1b88bdb85520acc5ed4a178f1233e4a7881fd079610bc3bb95310bca19647508ec11a4a0fec7798639081e03bc50b47db80ae54c467c94f10f1207f43bb81eb0fb6092408086591a123a847608d251c423c6c6ba804d01ce0a2c6f886391de60f8c76e8d618102029c3ec87bb00d934263c487772a6233e432c81fd03d6092408082471cc634242e685cb1ac237ec6f095071c2d37ee31a8d1c9ac334fca838d609a3b33e41248df101ce03ac6878d1d07c634626f8c2472a1e54a47184d0999f2091c6848e071bdf159c67c86350be209fc14594ed1a7d37b631a828b0be1356e2c585672a11342667c8247049253c446788cb0fba48f46ad8d091c0e159c31a828b1ace33e4a788d151bda039ca8380a701023aca6adc5671a86356c31a8d678b1616b2684c8cf0fba33e4123807f050a029c70382470492039c6844cfd9ace233a3edc0570fb654c467c94f10f1207f43bb81eb049236fc6f081011bd237ec67e8ded1a7e039c1fc83ed085a37c432f94f31bdd1f6e02b953119f253c412487db1d423b046928e211aea0fe41f694ff04fa01fc7798edd2a16103c2e887d7249a0f523edd4f507da0fe467c82492a2a1f6aa7ad52319f1359e3ee950a8fb707f40f581012a6233e4a7887db19e222966a18d6701de53d23edc7892a621ddc32f8cf929e253f4a7f806d0f9a1f4443287db2a1609f470a8e1b1c2e103c452551599f209240fe81eb020253c4a9283ed2a660fe4a8a553399e201346ad55259a1e013474255158f1254c43bb8cf90cbe0924a7894fd009a100c74254fd83fa1e242168d151a02347468c863d01d6103c50b4e5f8cbe041c31e80eb142d394692283d4902f205c3ee94cc80af33e412483a32a6233e472f8e511a4a340402b83a910b2218c42d92470fbe48f42d686350c7a34ac68e8dbf07ce100467e8d1919e21744044827d014e0ac41334e51aa4a33e41d195311cbe239442d923d10c61f5442c886529e2394470a804d114a162c03685ad086e386c67c83a32a62397c47288630faa216c91e94fc9ca3545467c94f1048e3942a8ad52519f20e8ca988e5f11ca216c91e88630faa0ddc1b8804d0b1601b42d682b105722f3aa7ed4fd2a29549667c83a32a62397c472885d2536218c3ea8859248e53c47608e2129da37ec026822900da039c0778d751de610041f48f1b1dba173413f810b056217c2a8accf929e2091ca8a54fd99f20e8ca988e5f080253f4a7882472a4954c61258cf8aa5f1bcc2e1552d9bd2541c745552b8056)))) (q (q (ReplayFast.packedGroup 6 0x118c1da87b89b67148c292858d0b1635e66e591df1d1134a6026858b0ad6147c2928ef901b654aa677c5230a4a37448ef8ebe995f148c2928ddf23be3b32653c57d0c0d323624e8e9e956717643034ab184fa3642553d23d0b55259633d812105ad23ee2c087ee913b005498047ef806e08ba396c285299a4fb41d644f991de22e2277cc8b08663232062c4d728e5020e04184ef1d4a15fca86808309de3a942bf80c509f23c440b8839b1a5113e6041851f0a46139437b8e6089df020c27794fd276e36ca1ddc0510b1e0eea277c0c50a3e148c2718c7d19021334788408389de020c2028ea489df020c75284ef09f2127478887830eea1c0439683eb1dc11cb6a9a8ec3018a148c29283f71dee103c65784cf194d13e627c8083154d13e627c8d291af2020c75284ef03fe07b477b810301d21e1c3ba851f143610cc201865714391ad6291852108f2167c00d855b257113e60418ea507ee34a46bc81ff03da149477b810301d2281a277cf230a3e148c2778db30922543a277cf230a3e148ca688f070906543a041cf231566020c730802b11f5020e7918571018a1dd428f878307562164431885f111220b446995411562199c720811508d6548c34c813905c239842778083098613343808cc889df1e1c0ff87950f221cb478f94d30afa35e41178253048e004c6948dd51c4a0a9407394ff057d020e73e870f0e5603141d58859111211ac0ad88630fbe0e4c677851f0a2a1484292851309de551c0e78ee11af2020c0408cab12ca02941e680c30f72201410687ef076a1ad49c944ef89de062c770947b07e20fcc6fe8f1f250635e2041c2110a5a22ac45387eb113a1f240bd84f90106037405255239e462ac4a918e40aa6f0844a9b5547a8f60fc41f98dfd1e3e35e414294ccaa47147c29180c50d9a199c2b883ab10b2222408a846b099e548a720cdb31e46052c0e68e7d05ba3904aa2c121007e0532aa1c1cd02955506aa08ab19e0e3c8c291852107424ad472094d11561550679185710756217c469885911120314333846708da0454aa086990d9a133c98e8f10aa83031428f8521198254fe0ad8211099a1e4ca9ed3430a5954e694283ac9567124c2438ab31b6554d6291852527315436a558db2a9ef156c16a54ed80324bbaa3dc5210a4a485604b85e107c12ae63aa85129557513464e4911803202e247dc2531a5103160628f11093b147c29184e2818b54d4a7b80c529da2aac38795350d12147c290872b0a2633bc3c381ff0a4607b40fa85150a4a126c24e8ec323be116c5568aa10f26244455c81d1065e1ccc47d88b70c2a0a945374ab98f0e1dd41ff84091dee195ca8649118f06130c3ba89110e1253b455595350a3e1484062872b0a26073490a8e7c9557147c2908ab9098a2aaa90ac6890efa147c0fa845b155a51ec19e8a8b150a0c1c90a8328aa6b130c3ba87832a721c046d98911156753447834ab185be36ca062d5350f0e1dd42928ab11b6603142888ab30862195ca86953d02862902a9ec51f153210cc54d550d8a3e14945568aa108662aba559c0c50a222ac46d995351e3e147c2928ef707ca0ffc1fb8ee11af23a942e5802d010215bca7e83ab155a290c550886310ba06ac3ef929b24ba17b49aa860f2a1903165588db32a6a2acc06294fd1dee2a9e1fb8ea4818b147c5608525154e1e1c3ba84310866195c56240c3818603143dc55378f3214b455dc8ab11de1b72558d4ed0a425344783953b1576116c5594911a9da147c291852109ca3c444888ab0aa6b54dca9a953b8a22052aa9bd5371b6554e679194ed0eea147c3c18f110e021244558cab109962ab2a9bc40308123a946bc95350a221d5ca7e8e7d0356290aa9ac3fd1dee10240ff851f03da14945538ac1086a041c4cb55338b024b6aa98c013045d54b618d8362aa53148c29094c0aa4f0c6c1b0552586060c32a91c4e91e214ee606393b8aa2b180c22b550f89c63c42a86c79d014a3b04105828b26a214baa84c6030cb14b5696a81449133226442d550788a6197aa7fd443052637f2a7ec49309123c8ca7bd4d51e0d53d69b08382a9e71e7421c92c126a34d4432247178e2e22f4a0d54ed8a462a529b0d36110a151ee10b87a10e1e0d24a2a946da72e1cca97bd47b29da4bdaa0ac29304694bdea368d731af2361424686d325ed11fe29185210cc6199c6b7812308fd4bde2b592f7118a2184a0a83aaa8f735e4a368d39006215ac6b9848f0756216c91e88630faa2164915947b1a9953b62bd93b2a9a3148c29094d0a8db51b46bc54db824249d2a6ac6790b3d53460918478a9830e8495a547b84a6091c6a38cf51a7a16340258d4b8b5a352c036546da82a15ac1d4885b247a4bdca15c51f0a461b342745415806234e49e8c57d27654e6602c83c2a5ef15ac2918525296e357c8ef92271a794aa63c98736a5471ca40cf832aa48b1e543879398a46f145c34888fd24674ca436c4f25a8f62c4a78dc7ab0e111c2e3d2870a8a7314e407f84569df315ac22b862b074a3bce9f485ac9dc7014411a4613846a08dc3098edd8d5e5052421c843062d3b3e95494e69d8b1b4c26c4ec18102029a75bc399023201f603e87b89d6713ac74887ab0f1506560ca84fe9d2313ac35e84e29d0b1634025823487ab02041ea4e638b1601341dd43d58b960f52718c5cd050a) (ReplayFast.packedGroup 6 0x35bc041878703fe1dd429181ed0a4214948ef87fb1b0a184c129838f1a8e196415281010c6a318c35a82ad17fe2fdc22d8c028ff7149429191df1a7a159ca688d6f073200fc23f87fb12ca238c4b386990d9a1b4c98e8d7292cf147c290872b0e5e144c0e68d5292cb16341138567100a151c2e58d4128f635923fdc487247235622cfc8650f7d162697b84031ab1151e11485672a05118616a832c800f05dc9ab837e8003020c003947b00020f9c1f693d11b1636ac6d0856b005e0ea443187df1562542c0758d908003001c041800108c251ec6c5856707d6368401789670751118604180010ace001ca3d804129a2151c55c8083000e0004020859f08c251ec9db8e030ace00bc1d4885b247a51ec36983e51bea18cc2d94461810600042b3802f000e01042cf83a910ba4a6c43187df10b2491c1c9854709861dd428a87830a4208a403f82850b9a4edc2308e31014e334ca6685f1100a1c041b5830f187e060c1a182070c5a18c42c481b10ff61db22a3d4d10ace51ec2a3866312ca00bc1d48859248e32fc3338671276e39247018121250e38c265fc567005e0ea442e929b28f637dc14294e707ca3bb22cfd4d10b3e32fc24e8f02997f199c9db849d1e312596a68877d03ea3a6c33386711d6238e4309832b12c9167ea68856728f6167c55ccdeb1b663a6c11482850b9a0e6476783e51d29167ea3d8ab91bf250ac2cf4ab9872653442b382290b9a127478193b71e32121c9708859100a16342c58cee92cf1734142807f005e2ae22cfc5670b3e4edc701468ba7d24bf22cfd4d11bee0e4c28f8521090e4b8442f88d30d321cac3978513039a379a230c5cd0452159c1c983a910b22174402929b0b4e17c222fc695199d117601393108003020c6db803f000215942b592291d550006041845d000e51ec700845f000200bc0138eab1a5e0f8c77e82491c56376413e80eb0c7a0a4c6f8445f8106001c6db845f07520104755445f90b648f422f83e31dfa11742d6863d1c55117e6db859f1d56216c91e845d1b5e16bca158f1488bb148c292858d0b161a2a081c8630fbe542a004c60306cd001e081845f27a2020c3c387750cb2009c017802529a2259c0038ed71d363484a9a83f71d7a34ac77640079b46159c01780090006001c2918e8f1c2636cc2e5863505164a94464924d100a0f5c230845d197d368e01292388d6b148c29086b492cf48e4755445f8206534404187870eea1e0c22f89670d12368c71586591e16127478a87010da6120c6f68eab07ee333431e8efc9bdb15a41d5885b247a36be29185250da64bf4a5b858d0d15368e9e8810299cb103c1dd496fa7da02aa4b3c10308be4f442cfd3b71e51118e2b580e727e1117e08180830f0e1dd42f286590b3e53446d1846308be18d49db8e2e88c7172c2b3851f0a4a387414592a5119e1f7476080db01d6115c776445f807e117c9808e2e88bf172c04083970ace147c291852105164a9467288c9119e4a6c92687dd07aa0f5c76080ab01d6039c0d085130e56117c1d58967197e11842318dfd0f861f042c28db3008a4ae41fb8eba88bf159c291845b08be11744b787c10f8601142c2858d0b164ae468b82491b99368ea68809b03fe148c0f685211dae386431a8e5504a6040468d80e70d69167e3c387750bca1964041810329a2167c6d18ed71c3218d46d783f71d1e121c5cf4daf9c32026c0ff852303da1484769810701d61ad26d1c0830ace53446728da30083010491c4da38b9602041cb87870eea179432c80830ace148c1d48e9b1b66384c3338635254a2324926880507ae259c22d896e99cb172c0408ab98a3e1484431885d0fbe2ae22cfc10305160a3470681cd0b3d2ae694d80ab0bea0684513c72b0a251ad650e8a2708b6288a345cec923be3762309c1cd0a3e148455c459f8296040a232c5d904ed057610b87a1070648d41d741039b4e040c0ae8dab081e36ac04d80830f0e07fc3ba81ed0a4a397c6c8415d82ba368401780830ad60ea442e929b07fa36dc2e58ded1b2105761fb80830f0e1dd42928dab081e100c6db86570c6631da081cda70106368c081815d1b4211942018db688cb149429191df1b1254d467b804b004e1ad46d6822701020e5c72085670b96119445f88a507ee36aa232c7b908ca20120aecda7020614942918da323be36241138081072e020c720856b005e0ea4430815d1b6e172c30988010e56198c2cf8dad08ba1a2a0aec02f0ad60ea443187df0a3e1484672851303420ff4052815d1b5533962b5802f0752216c91e8e410b5e1b343a88dbd0da64c746d7461390ba4a6c2b585cb0c2617b2345cda7010614942918da323be36241138e41005e15ac1d58861072e2004331885d2536216c91e86130bda16ac34586cd25ba36f2309c6351b21057607486128207368c0818da101060574309d53519ed0576017856b0a4a148c6d191df1b12089c04083971c82339428a804b1cc20ea46de885910b65354915924d0f7248f46d6823707ae057408d85af0b5a173c3cb8612820754d467b809b01061e1c0ff877503da14841fb84031b56040c6db865701d218cc5134e618ad2012c013808107522164431885b245649343ea923d046e08d41eb83d300da16bc2d686af018e18442e780e90da24e5420b4e418a4614942c6858b1b1238968ef8da29bfb)) (q (ReplayFast.packedGroup 6 0x3b362c1858104a647748648f911b5e16347664ea597662dac752833726722df276dc565218e16342c1825323b63e3c76bc02b1b5e352e025885910c6216c91587d5247a352a769c5652396160c1238253237642e47bd858d1d9f2394766d3e91c493b267648289050e3ff2764cff10516472a761c01904e93afe04a82749d7b0a6c1394ebb8ef61dcc2c087589d4b2b5ca418bb29d2b3a54144827b21f13a568e5827f21e1118e01784629d1315ac9f54e7d8a3650ba730c2112791397e06a940e9cab0adc9da4e4184264dca669c56f19a533e60188cf8914b159c4524e2b805e0ea26bcc78f1af138962b395049c2b10d49074e018f2251ba3c6c7930f1923561a088d48fe70cf43f94dfd891a368a69ec5911a792ade9968ab6980708546014145899605126fcc56b26791c2e1b9870a9bef00bc1d54df58ade49722f7c5670bdd37c61b794fa9bdb135ca2f4deb857250e26ecc35726a9375610a938491fb145c47e4dd18f324a526d5c2851b5534be3d9928882cb05946974dcf8686523a6e6c20b274d372e1c992e091830e4c460410b8452042a43ec7a110f900e601c8dd49b8707940f881069b6f0d9c0c9832c9b67005c9954daf8ad623926d6c58325b536ae03f85cd04cd369e24783aa9b4715c41d54d91807e547a6c5c0350299362636494209aff16442c9878a9af3134491b4d738d5e0bba6b2c57904b5357e047808b05453506297887b082d282e6498a0b086a31ca2edc7810ef61a1c995447580c20f0a0b1c01b02c611d21f0c5db07c134f62e985730ac534e6284847c9a6b16641e24d2f847e0c02695cd2b01d203bc7e84d2b9e6e03ac7b24d299f16039c7fd4cfb8432032c1004cef856e0ae45b84ced8b1a08d2674c525019e080265fc20f02ed32be1048213041e25ea656c6cd28e12cae28b851b19a92926524814116552a2e656814302722a2a656ca3d02822c2a55fc20d042228b255bcab7157e2adc2648cd485cf0b141734c8d84aa318ea69865a8c3f187c2b14c3f8ef64942601c2b1017e10e4a1892c09573082c3d093de91ef1e8447b4ab18bd61e443214963818210dc307841692b7023c13b492b8f461c021c6c21b0719238e2428491091e256c75847e5830a1f923ffc20b03611f9610581b28e2722cc42a91aa89eb3ba4a3d8e02828b1e6410892bf2901000630985a5093a051427a87131ae600044b187870eea14942d283eb08060fdc76d8f150cae1f94778471389ea0514a6a86130f0e1dd429285a50e2635bc00083eb08060fdc4b18ed71e16195c77687e5881e18cc65647138b4a184c24d852308b6258c63e44f5880a05162d2814508b5128647786d8828b1c4c0a243cf98fa13346404145a9aa051430988e312c615ac01883ab10b648f443187d510b22224432851f0a4612840b88d21093604541e78c8a8943219401889630ad612743098d231a52285c77843cf84220ec435a85150f0651e40b884cd0b56348467183b708d6183c219879d0cd619b445b92f0828b127430985a511c6258c2b580310756218c3ea87e510b200e43ba851f0a461e0c2908525152a2a5c5488a99125653540a2810d022a044c7818e3d28ce19ec70a8708828b0ed41ca814501861ee41058185079e1284a8b8d2289431454250849b19da1ffc27a48e3893a184c2918e9f11c61c4c6898171152a126c4add4d51d351c4e124803889bb00cc93b44118f324db2027c5810d4900e601c849d1ba100e62d2804f1b96116c4b18039154e33ea027c5a508b6169455c856b0c2633a41ca86b50a3e148c28a852512c60eac42c886310be219444487e5113630fc5588dcf093611ac234895b18e2322c1de866b0e26030c0278c03028a137436a81850416078c3e488bb114e10442974ab18a4614841d092b529aa2ac261fc5230a4204540898dcf2982370a601c6130a46169463e84c30eea147c3c1849b25ea373ca6a8700957300c422d4ab19b860b7c6ef40398072258c26187750f061694a568701190a377c3698dd092c7010c2d28ab112c62ae424982471bbd2ae61238dca92c72ae4758849112c63a7a55cc493091e258c78c4ab1956253546e782471cb12ac60218489090a32324b5c5811a69258e3ba851f0a461e0c38184e48ff703a405246138b4a116c309804312c625aa309c0430b4a116c30987fb12d62ac41c986130ff6230442d923d0d6a147c29184e50d9a4bf2558ccef154f05c454949738dee4c724b5c5230a4a35e2309c96b0c2525c600d82d48d6b162c2c686130b0a1ad42c5858d048e37324b1c493091232bca6a896292d754d41268dcc92cf04c422d496590ba4a6c2f649638a4614946e791df1d79238e2d2845a8ff7148c2928d1723be33ea35ac5230a4a0f02309c5230a4a394c8ef8dc68b1348ac3e6454f811e09d222dc45b007a4c042c48dbd0b12184c04185691c82116c3c3877507e6101420483ff1b4e36846db86571b560e5c2e586330d6a22d42a78aa68d6b148c292822712c636242078e248a9f153c400929b10c217b434883a48c27148c29086670cd236b4a608d928b13116c23fc1cb0295116e0008d39276e020c3098d5f0b1616246bf85672a8635fc6c2896708fe53446b783990efa1dd429185211aa61d6498b8d4128f635942e586b50f8625cc4b8845b12d51ad61448d468c2735342c48d7f29a2) (q (ReplayFast.packedGroup 6 0x56465f4f8b8c7618f415d8b5114a22b345bd882502b204e49c8922b1d0a405a347c5810af21e043b98701098618ec2c190bb05220f243478f8b1f5626dc4d9897d238f0564107837f109e1fac0bb814113793eae15c8a510a22052c56681391e8e039c7d551c5968245c61578b70a1f3012ca954ed7a3da434476b8f9aa1e304e4864c20527f143165638a4b218704e47a390711dda405a85dd0bb05620abc4db50bb967e0ae44d84edb848e3b6a806c0b706cd3b6e31e83ff1db53e2e5c082b9138d1a3e7c582b90d1d3e2e34b8b74967304e407143c9a3da43448068f9b01ce3bb2085c3c91672042c7c5828921753e2e1e48b3902163e2a55dcabb0a6143060b4823906013e2e3b9877b0f0216042bc87590e06430c5d98bb1218216047c550c38b021dcc2bc838b0aae1dec85d90c317020abc15c8b6f236e2d344e3834705c20b7456d905522e25144090829b04da1aa46b250c38b0215e485d90c18e5e46da85dc5792311042e2c0810aa16f154c2a887891e2a040467480cd0c5142b637b84ea9ffb039c4dc40ad8d5e1b72054c0ad000602a27fdc6af28253a960158ea49feb0164986410b8b0615e4123825302160a248df90bd1efa012c015828905163fcc2b283ff239203bc752c06d021b4acc472410b8ef61dcc3ac825302163a9431c8637021a1cbc16e8ff506164b3c1c78305176a298c5d7820316c2135c0ac93ad1ae5043631b86390216094c3b9810d1fea0c2c967838f060a2ed45318baf04062d8426b86d7265214c27facb81055e0ae41a38ffd138e2b6c7c2c0cd0467086405b8100821b203c12985791f3200ac31c91f902161dcc086838f2672087c1ff900b01ce3fea086cf990692154c2a8835507fe402c07380ad136e1f6422388270c520a4415d410b84a615e43b991d31efa042c185838f043e04345d986931761043631c91c9046604344e342338c7247247fa810d81ce0ffc7f9410b8af2474c0858bb30d2e2e7a085c5830af246fc1298f7d048e42f48e9822d0aca18e411982af05722e448e491bf1efa00ac85e804b044e0e4c08583ff1fea3e147f985530aa20f9422391c50c520204760829d0fae04043dc8219021a051a7fad1d30d1f1a5c4de410ba1e60f941ff91c51fe6042c9768ec0846718e48e4802b044e0e4c5c085e70d1e1a5c34983ad16fe216443183ff061220144168ff316a208cc07382ba9f0b474c8df9065239200c4939886307fe0f943ef8ff31d82471259cc3c90b022ce42bc91b496730f2459c8f849f27033414f4b398ef61dcc3ac8579045a48147c9828704f62ce48049101056a0adc7fa838f2672087c9304ff586a628141a880b716213e4e2bc82531f2e08b412385550f121dec3c38ea51fea2dbc7c982af05723ff4856829d0692271c1a382e105ba2b6c846917b0326086490d82f5040142b619581f1053d3ff61a48b4c9feb1dcc1c79339043e3fd4930900901ce271c7fdc35513313fd60f481e5219a1dec14f910106560a4c59e833d16993e4e5c082e105ba1a4c846917b16fe0c2490d4f858af247421e4cf8507923e4c2c1827f05120a2c31a85530aca46047ee90e5011e09d4148829b1dee42b27c9c5811f252d261568b489f2718d43b985a50ef61e043ac870317662ec47528f8b8d2646327c2c5811f0a0f243b9877b0eb20e2c8c58b39056a3e261a98c549f0b0f243b985810ef61d641c5918b1f072dc41a48b9096df3e0c1a4833116dd3e0e5b1833d17013d96066821902113d3e56382af15993c7e34b869517693c560f281f102013bb60158d6180963a142c4806c942f08640e843c99ac23bb42a985650b0616041238253045a3cdc145828904fe3c7c1e4858d142e3de48768e25011e22fc78a8274942f18f42a985651dae3bdc7aa82910a9d0f2631e85570aa615942a88781216a43047a6909301de36bc015808f12b62164431885b04ea21943ea882d247a0a443138a1700da0afc2d990b7008a0de436686d30792008c18690bb09660b2c1814f378c7a2e32776c63d1dd93c8e02c83c49def163477b4eed8aca1dec3b985830b02094c3ac8eed16723a9277bc5ad117e2314915886124960ea274ad3070815358674a8d611dee0a2c14485650b06091c12983ff1e3f3fb47da8ed71e653c561488f11a4563a1277bce951ac215943bd87730b06160412382530eb23bb41438b3907fe31b67fc8fb91dee3cea59cc35306a20d1459c933918d93bb68e0925b1dae3dfa6b0ceed1ac218d47524f0b805e3bf677983a89d4b1dec3b985810eb23a926b0c3ff1ac23bb2764c4470c5135863bd87730b06160412382530eb20f9476490c31ff23e0c8ea80e7004e012c6b04ec987ca159477e8ed71d923cec7cd8f89005e020478888631e161f7c5d9835501553c462aa85651bee121c7c9814b024634e2785c85910c648ac3ef80a7056233b402280511f0a3c1e20d8d349daf163476b4efd9f7243147668f4e9df336bc3e58e849def012c0158daf10b2218c91587d51d0a0ac40364eed87fe3bb4778c63517193bb67fa858304a647047bf83e508c602048e34ee98b1a16b2769c41b25593b3604084629d933e6c1708f469d7708640804e958aa63b4c75d82891d2a3b2476d829b0a9d3a965d98ea506920d545be921f15ad3aee7698ebb048e3b6c31a8bb30e5e3b32770c8eb0db1) (ReplayFast.packedGroup 6 0x16043c087730e063b5c92d91b681db0f24778810b173618dc076480f8f121e1c16a82d3063a0494100463784a60e14132d0b70aa615448fc40ed860a0c2c1c2822d04a615e42c0858318da03b47cc8f810c723e342aa86950d26099479c8dcb10ba4a6c6fa83e51f0d0996446920f1e8a0b7c7b640ed94a60e14185830518da0de411682470c6e15e42c0855504ca03b44078829a45226e2407c5790b02160c148880f137215e42c080e700ce01a48058ff71f6e1a4c6fe8859245608d42a18cd2901f400c90091e301ce1a546e582bb10522172076c32f1f1623cc47588ed0fda20dc418880f05d61a54349891901da08144cc835f138d2466261817702b22d5a407c16d0272203c07389b3133226d46b9480f8262402c7ec869305be0b4c6b9835b16c109962bc85810aaa154c304888d241e4114407854f04ca24640b890151a1e4092132c5530a9e18dc2bc858109863e2c47988eb0fda20dc13282b1136605640a88d7302ee0a4c16f910284cb09944d8480f8af2411431c85810b06182414886271f8a203c48c504581da05bc10289b3208a26644dac2c506b226d27e2c17120fa423c8378693005637f442e929b1bea0fa483b4919a402421c16f9178901f0de431b863909863e2c47987ed1092099448d891913660aec4dd815902a220940bb804b245600a409982350186163c20b42659f1623cc3f688eb0986019c0348b53106e15e42c085530aca0db4357815902a205dc6b98227028204cc16f82c5101e3c841c983ab116e21642e492470f72099403c910301720d6413b4f8b89861b743578b529737042c1e48ef104a6091c31c85790b02160c19785530aa22e6c7c690cd1f8a1b347c582af219e3b343148a4b0896083c8e350cf8aa615443c091d31d913e2e7c58f989f8b18dc31c832f0ee61e0492e87010612130c8788a530986083c1bf868f109e433c7e250f1a1e22942866cf811f3248e424995431e892e6e08583c91de2094c123878117361b348da90cd14a20abc87c8a4aa19b46d408583c91de2091c1298b9b0d9a18dc31c832f0aa615443c08b71055e083c1bf88530ff243348e981050c52112c8e3d171168d4336197809b1d9a073c8668ac6a36b042c1e48ef1048e2e6c31b91b5238d49de047829ea36b1b341978781061a46d415c820f06fe213c3f5883324ee0b8c161830302a605a40bb84cf137d49de0a09238a36b33bc4db4b9b84a6091c31b86390af2160419791b524ba2e6c529525d8f022dfc1578b4b21f33b348e94b9b84a6091c2bc8581065e1dcc3c087010612130c878820f06fe1a3c42787eb1076433c5cd8176a19f056c0ac8b5909be2d6a5cdc5810af21e043b987010282433c16f8b9d09be2d5ca068b9aa19f036c2bc85810aca203c87c90cea1e32d440ac90f1216e080c10c8221159a2dec925c139245b4d0c29850f1865e026c05b90f1159946d63b987811dae1c0418491b5238f294415c897ca36b130c67789b7238e26ca7ecd00b1f520b7c7ec517b82ee076c0d64ef19de20f228b8c4d70d1d433609c81b6879315e408583c9236a45c45c64f978af2094c7cb8247219a012c2c09205245a15940a5917aa2e345c406d857904a63e5c12390cd009648b42b28ea49d9b154c3c083ff1d9945ee925908ca2e315e41298f97048e4334025822d0b024814916832f0aaa15948bd900901ce49741859170a4bb48144db925d1dae1a54a95525d8f3e1dcc3c087010612130c4d9897d02b2083c1bf884f0fd632fc925c4932a5545ee902924b060a2234846920f05be45ea907c2d305aa0d647d54c6d98da189c907525b8d2a48e2925d205111a42342499239937a0ae45ba50b7a16e48de0fb810087930f245c651a1a51e42ce0848ed3819e18a2766c0cd1f2604244ad831b03ce5492684c3af246a21f2347c7a1275e21f2231d30f00d90f262bc85810b0615943b987810c7a0f243818ecd1db6118c1248b8f234e2dc476980fb055e466c7f49195237242cc028802f0d2a342467644638ee63b3476d868f238a35942c1829b08c53b6e10f92889d9b1e043b9863d0b061a3c76d92b12512079c766806504920c048d08b531716518452951a1a32a42cc7f4802f218b16347444ecd8b061a3c31e91a707ca46547bb8fe91d9a468276dc5810af21e043b987030c7a42ec3138ed728ea469c0dc853308ad118e8ca8f7721d23fa403f84629daf2dfc15c89c48d1f18f41ff91a68793042c2a9855104a61a3c1c28edb07921f3c0828101083e18a21e4c30506160e1412982470b02160c2b283c918da48a48628ed6a4530ac45a04c6da80227121e4c5810b060a4431383c9241e1a5434989bd1746142c52b863d18da2e745ab80e728c1483e1bc832f138a29845af8b97241e056428e835f06b62b6459c8b6ca41f0e445da51f9a3ba18a406783ff021147761ff928ea3ab2e8c3498ba0911b07244464fab803a02e2347c10b04a6091c2c085830f023b6c3478fab238a474e7c980cd02020c340f382192a4e0c0a7d5d0bb05220f247d582b922e32714862c69513793eae5bf8f8b8d2a2dd2347c253048e15e42c08583065e154c2a887730f020c24380868f01b63e2c31480cf020208640a5917121893e2e06d84c30c7618f41978291019a040410182190442052c7c5837f109e214c3f588af0a622b5452e8b5b0272))))) (q (q (q (ReplayFast.packedGroup 6 0x474c27581b9216e328229cc5790f021dcc2c08703049200dc4e6839118ae476c8db90b7037214e403b4c578f121e1c8e991a7283a1e043b98703236e42dc0dc90cd139a189c29b8c57143a32da8d3cfe30516469a407c9b504ca203c08551f1856a0adc4fc4f99856a0adc501480f8066155c2a985510b0215e412491b500e603ec07a80f91f3218a440781bd011a0d84579c1970d51203e2ab85510f121e1c100880f02d205841e380910851203e2a9854f0aaa1dec4078af29f3303d407c803301f61e043b987030aae1e243c383911f260804047922123a63284273925f1f3206e28eec1cf06cd42de86694750da60a2c7f34ebda45633b24dac26501da042c3b989b5216e4a240f38d651d7a275a605cc0b055228c275ec5530aa21e243c0829b23e63af285bcd650aa615443c4878123e242dc0f3821906c247744eb91f3863653b413a51f1939a477614d89d793ae3fa413e90e8a3b70ad415b8a03219a1a544fc50cd9fd60a2c8dc49d7851609fc7de49b584ca042c4da857907fe275a83bc99b027225fa4ebc7731db622343c085810e064ac427591d319062a6c8618ca0936b0994076810b0af226d24e6c9d7056a0adc15589cc936b0ffc2c08d6523a6026c88187810ee61c0c87889b5065e1dec066829b20ee04241b0820303ca2a6c64d832d1d920b0c86651d3a42e469c31a91a484cb094c1324ed39da6041a87ccc0d055228ca29cc7890f0e189c1c8853900a543c687c90f09f6f02347db51c792b60d6493051b794620acc63551b5a4f200cc7db92790f121e1c01981c5283946865f28be914d628045dc5103a206467e15a82ab179d01c6959807097b72f6c6504a1d8d2a28728c9c0d124ed45e62c68e85249216b27b6c79b041e3db262bc2b318ae10d4632517180963a9287cc2b7056a27da62dcc5b1f0e331a861c695028213548454f9997b62af42688aae97b7135c26a8cc697371a4c9198530906b08443e0445f8d26117a3e0c6af1af11a3e848863785163eb2132c265021603b43478bdb173620d21c8c1f10c6e0a7a09ec39119c10446349878f0182147410686d911e623ac3f6884903c652a445b817702f6105408880870e1e04e409e8067031b06343e0483586160c1441a862719913e5e4c982a914e9018603084b3078d332650782a917cd20d619786091942307454d8c7706da1abc28e850b0a02328c6418c950f1e1c3c82288350ed92f6e347826501da2e6c878468f84ca042c07685530aa243e45ed868f070a3322764c4d7194134ee6f6945c98c3280460e468f97b6042c076826521f2154c2a8868f1d912bce1968d3a8d1f10c42c185810af2091c87c80db065e1dcc3c082910c4e41dc63083090e02130c0a583ff216e080c579828b1f2e1a3c59990c315791a3e684868f151d2f6e08580ed04ca43e45ed83851f312f6e08580ed0b0215e4132824721f22f6c881cc51054e2f9a866cd09161e2a2c0db82e31d9b20cc3fa4bdb820a026c19787730f02189c0668ecd20ee042418487010406130c579ca9b15e631945998c27027206dc0ac87f50fd632fa579c68f1e4a04e40db87f5252e1fac4548177075e056460a468f8a561a3c5458af29403084486649d797b6280415389d6a1f343c4182830b141e0aa45f386272942328464d8c1d15360854866c4d70d5e05643cc90cca1e3283c1598c50a19b14c445590b38fd620ec47790b29ac300a46b050b39ae605dc16f86d8a0fb1f340364f9b8c6a476a609d07f20f9099608580ed048e304c859838504ca3e6a664cec923ba42da656ccad1991104626b84109f370aac15b85790b023e6c8665025858a35ca7cdc5790b02160c5088f9b0a16284a7cdc5eb0d2640947cd90d11dda47b2866c2ab056e273c15b862708ae52848668986a19f47c431a91f2a19b0adc866835f0296268c09c907ca19b284450985eb0d2647ea859cc13021603b415582b7056a27dc5e78c61848e1e0487c4c1381da08b412382b50af2160418583091512042c07682b5056e0aac4fb8b9b179e1e043b9870109860cbc2ab87890f0e03347c9907706ce0d84190826d0296138c910820104062a2c83f850715e614ac6098b0d18b231840ac9381286d2bce45588a90fd64a5c0bb81db02b206c4579507f8c7a18e4846507da0fe18d483e5077843202dc85b506f82821a548478635212141160a0869505d540962f586932409405635787e70fda20dc47982ef058a2dac1ad8bb320171e3c34986d8a0071e6410884d70a61244600889109fef29742658a589fb3135c2678ba49f8b29845d684cd174d3ede0de80b8911b00ec4464f998aa615448d04f8da95223aa436c80d10da1efa405c23510160aea7c5c139159d3e1e10b868e99df33bc4dc4ef19de22dfa7c0c06326193db6a3b94a506fd3ce622884ea9de30abc5a54d0f88a21bea5cdc451136b08842a985510df642ca48cc221261522d640485c9116918de1908095271d03b60768b8c8793083c8b840ed9de20f242bc85810b061dcc3c0863901da1c0c31b9289043624648db9193234a1a5434983ff1fce372c42e929b1bea2e6a48cca6115b204e40a590548c6f03b41e486391de215e42c085830c6e036c48c89b5236e464c8d28fe70d2a00bc6e588630fbe3b045cdc3e5233d26d61ff91a4923315e42c087810ee61c0c5c746378af2) (ReplayFast.packedGroup 6 0x26d64da89c0aa4b54941548bd8aac31a44399555f8c025542294c6930f3214a2771c7990d5e1b6447988eb115e212441b853103ae075420b8ee305e112864558695094155764e782b3179d22f616288bcaab720dc6b94ee18d5e3b828eac69523a914a62949559915622a447788e10db2555e3b09304aaab116427f5553812609d2aa8c4530cb5553e6528695190d1ffe3ff813915b2280456447ff8422492429581db02b222a43ff8ac8aa9b08440ac92488fff4a5c3ff44a18d5e1282aa5c70f030a55263999547920e06c2aa0cbdd0d222f4aa9ac78f0e6e1b7aa93c34d11d123b647788e128b903b647680ed0c025162a2ec69328b94db65c2814126da515aa82c3491a1123b6476845301d9540e1088d790d221d843c648edaa0623b407689b90c3a5412a92c9ff2a470a9c4ea551792fe0a9c4c2550593ee0a9c4e7550391da03b430e95032a092d0e5b982ad168554165b882ad1681540e15982a9179d52a652582ad14a126d65bd82ad168d23b607685bd2a0a26d239bc8ed0e6d3b86a548ee0a907547436c4a2f863609ca4dac9b5130e26d407685bd2a2e28bc5088581284128be2de950306de186c3b986092a46487c964821b25120c14a8f8a1513ca27c4517851d02b21abca4155238ee61e04a91830507164a2410181e705fe2834161832f2a1e22ac41982e30272268aa91ca0d2a3f28044ef551781da18744e789b581da16f4a8289b4a9f72ef41628bc8a9a304e4a6849b5936a0aa4076861d14d603b42de9503136a0aa430e8be501da16f4a8189b5055218743b994fb04364a24a438305234153ee07685bd136a187410682a915c6028409c94d117d653ec5f193c717d1543e26b950d8f3214c24dac0ed0b7a26d4a82c4310c02196aa81c60129ff113c32d54fd96da060c997852a936b26d45294b958f1e2e545b48b5b29db147438882c51dbb056476e5249a68614aa4dac0ed0b7a1dcc300865b089e2e2c4da8acf04364a24a438305249126d607685bd0c02196c2278b8b136a2e445c293c729f62e3a9e3c20d0f3253b407393c6936b04e41aa89b4a9f71a74a1054ed8272135c3cc890d2459539e0b4830282eb04e41aa8dcd115622a43f5929702ea076c3ff54d186aa14e29f1c2050f1e135c954d3e3255151fe3cc869328fd1fce1a887f2a8ff37341aa947ea95b464c9c747f38d261fcaa52c13902822ca26b0cd612459523e357836d0ee6182490f92c918823374a41c2c50e221e3ca09d4131ae551e626b8211140214c44d988a911c251cc564921f25922d3c5b086930e221cc2a39c2110a6222a494b8139245a39840ed80e703591c5e1b68716a6634cc4297547198162ec2a17d42f175551be1838702a8cf2c9c5008af6a8bf2d5c5008b9ca04b517c1548bbf204a2f2aa2fc9e713e640960ac9024a8bb1cc43b086d8a8732384954542f94560aa4602542b935a0aa4576501597622d7456b8159202a081409c8176a84f1a4c5d754218ee61e041858702a83b0aac15b89d8a3e724fc8f949c985560adc4e448299052503e15582b7139d501ea0382b705622d1aa03c9d50556270227cc70f09f150160ac879728c251a431e93f98fda23cc05653f18f121e1c5dc8c1b0c4e03341c88c17040210cc0a9945aa7d7501c5084a49827229223aec2190eb94fa654782b313254f7e65093c989aa320a9dac21919d122f645e8314a75f0d3c68453ad88123eca9cacb8b272710cc8e28627170524360ed890ca70b05646b9538180da1eec3de535f84160cfc9af53678f424d9c43e53738f324bd29b6d357197d23b647088eca5eb084497a533d8f3a14c2988c15902ed4c3e34a86d8a5ef0d1c564483f96f62944108883e81db15f4076483f94a22dec5a88b7316fe1e74219883ea5eb51dc26b93ac939b273485d89c316932d245be52f1a2064bb68e28b8ca5c3294452582af14bd4b4654d92cb856a2a2295fc04d08c6359a95cc0b502c14ad626b8c52a55b0ad4219919f0c4e311a952c4d309ae2e82907c5311156229c41d8879082e483c5cb529582520802030c0cf011a0244674806108514a1e2199460a4ef0d1c684525d96f60abc5a3525b96e22e2ca44830514a649265c78a0116a548e626b879902f649ac36c5233917e48ac771522982d20c02907d47716a947e607789b893772dcc15c89baa3e725045c189b916a62e441b686af02b204428edc38b2512086c1b251b7970610dc4dc51b5a1e246d2771c58f1dc546d66778b8ca34f2d4415c89b29fb33f647e250b78b123a127efc34f11d13ece1108451020d32de0c29405284505ce09c817283a7142c5d941b58a160d9a0bec1b503a606da0bcc17d03aa05e250ec143266526d61038dcd0a7222ac45480e70fd64a5ca13480f83b606c23f9cdcd25a2380229ccdcd253206da132c7930fe5042e1e280d5053d03b608580ed04ca26d4407853893af13fc289480f8ee63b6c95885530b0616042bc8249101e275c50e9279216e115a50ec9d70aa6474c8d391b7219a1e043b987030aca0a443138cb7143a03ac7f38fdf1dee3eca85bc62704e9203e3b98edb236914e64da826501da042c407853898af163c028886d046914e62c085790a72315c3c087730e06375c0dc90b71da7314c15a8ca098af315c2a9855125963b4a62bc7810ee61c0c1108c56a36f09d404b840a98af)) (q (ReplayFast.packedGroup 6 0x1a4c3889418a6db00ec0a34b998ba6181a568cad109ae1e5c9b68b61280a20fc0328431086604240678b9895a3135c56494051402019421884330212033c568536d89ae08443cb91f2a65f1dcc414821f071e0cbc75e804701da182499792c9243e1a7c169936d16db2eb45d08bb516da1a5c388878ca6db1e5c7708b4716d22d6c5d7942706de0b1438881590d5e391ca094ee1a54a08447708ba324b62d82770c5170d26540c5ab8ee116cd4cbe3b98829043e0e3c197930b175a2e8456c879d254a2d62985c7971d7a3e2c94392a504224c2c569925b15914c2e3b98829043e0e3c3cb832f236d4a1e5ce8ad516b61b7c59c525b82b21abc449524ba54a492c5d18b5915b5492e108950323e62b4a907d3290db547ce1aa91a6a36f081429688ab11521fac94b880f901e05da8d3c6931b9f55642964b4d97020abc5a64b359b9e0d0c0c18b349d7b3af478850c18a1a052a788c04723893b8e8478ed78b22170a75ec8291ac31dcc6364cef968a0abc5ba4c6d860a3b6a5acc21102724d0c99381db265d187e311861e9053011c41449198f1e1a4436c414991e623ac4248837082e315c1784047808e18745c64047808e1dcc0a484c312322d620a4ca53008e2d64110877302924c2a5d3cb7117222d4c0ac936c8293011c5d3814897531e243c38660974f137c4918b71170e142c0ad936d17212d660238149124633ba4ddc349128b0d5456649238446521a0a4c0ed008e26ec0a48221019a1dcc2288fb324be1bec058892302c7058c27341498c3a189407680471376170c11080cd0ee611449d68fb30a1a497c37d80b1016a139c0b18021126a25140a4813b1825058e313878125f2058c3544b55971e29645294b3982b21abc1028892937733bc529861d008e4b3c11188b118da26ec52cc4d5170926ee02386270c1233bc5c191b727d626e445892cf0a3a294c5a9832f02b247cc964835b159e2ce45b24007841e001a48dc8ef0eb61a24a32489382821a54a41483f82b20844925482b84720aec0b48f23060613cc6ff480b84720c249144047808e2e2a003c139068e001a35bc6b702b21dec3c087e70fd620dc449884f05de129ca2b82c308b22ebc34d86868577033411c92db045e040400981e7271e0b34181416784720c2412d404794a6011c2698b8482bf12f425c81670789011e0af804705764e54108879d16a60564916841382822e121d7c3a1073a12e215dc6210c4a03b43c0823906120bf49148b7112864e4c5c38563059a2d9426683311f0d011e3ce815f0c4e202c2098fd9008e18f42198b73172e2d5405688f3115e0eba023c4131fb2202ca3182110f3a48b441584131fb2084499e88ab11de202ca31879d02be4e4431382910c1220fc06d804705761f347c3922b12364bd474280ac92370844ab88b58907f28048d3482b82822e82209c499101608443ce815f0c4e0a44304841301b62d4c9c98b8f02b24bd4a3086af09ae543c916804b115600a4477806d0dba3af43e645cf82b2501497a8d6101590aee3ce82bb16a220fc41294051e2202b2209c2110f3a145c76b89bb234e1abc94384d708660db40ac933d25ea48b445588a7044e315c025802911de21e445b8963082601b405686d90cca173c48d87cd0b52169c402480b84221e740af86210c4a03b43c0823916e2250c9c98b8f0792158c4059571170d202e0b48303059a0cc45b247d3a5b60412279c3a10d0a158a1d9c9c5140226ca0afc6272aee43040af8b8b0f3a294c1d983b5899a2e1a1d9d4891372521c3b9830b07160cbc10d9473159d057e5c590c10c4e55dc45883790522182428b879d02be2e9c5308b971f8a2d7c0ad821106da1adc29888ab114e225441d88b7094e12a422c83b5076613cc405948a89e7145c3bd8609018238543e483cb09e605fc27f8ba882bf1e7486086272aee22c41bc86210c4a0a44076860902be036c15d8825105648ac3e9804714aa2934ab98a5909963b8c34486930eb6298c45592c9267a082c51b40479fb20844a319391245a00a40368047009a012c907415f8f3a430431395771162496c28b877b0c122954526897d14b20db40af86af042a030426585311c2a22ac45383cb112a22dc3e484a709e605fc22c84ff14b5496e86086272aee3f64458877314021e741089463245a14c445588ef16b21ab4a3286dd05c218d4a3c48b1860a4dfc11c88b0a183189cabb86210c4a03b43c090c124b65224a43820303ce086cabe8b8b0f3a55e2abec3c52af7004411755798a2e12fc26084c3074214c45c18a5316a626e456788a70ac60db40ac80c108e21f240c28b88a4b72e3c313925b2aef2e2c2198b82a4b72e2cabb878121821dcc1bc862714a6496c26b8797042214c445388792af14f9e97a946127ce02b2abcca011366258c5aa5577971612641488c570f2e1e048608a5325ea2d4aabac6df254a295a92dd25b1db555ce4918562a1830c14860475b8d6e057c3bd8781112a20ec3ad5571aa1e22ac47784d702b65194170922ca687134c108813b26864c9aab7c4d302b60514a32848b245955b633c8700aad73e2c52b8143146d55a691084be8eb7129ca06845905861a1a36fc4d509a2297236dc6df0eb61b6aab3cbb325922b5aaa0d54117bd5596ab282a72ab955965e782a913ed2d2e4e282ad1695558e5a082ad1371) (q (ReplayFast.packedGroup 6 0xd9c0a58f8b0d464754834905916de0c344da89bb1271074e4148b7d15ae2e7c26a81d3104b04ec107834f11d2203e427885308b31fac3fc880e84c7061438781b1120e4c12101c01f0a16007c111820314b2185c96792b106f220a4023814b1f161a8c8ea836508b20c3c06d84552882409c1608825248e4b7c83c83f31f5a0414131824d0526406222cc01f23aa1a8c7c58203256203b4182845913322b6c564820d159511663bd8781040a24ec59f8ba316c205640bb87e70fd220dc4478d73058611643434b3f840a1e3c49a8b529277186430b893912762b2e3c7893582b21abca4142039052007c95892cf173e13541829014803f294c00f8b8e815b079c25e401f815a007c1018b7b126a144456a49358f36083c1a3837f10a61fe42508b9d000e076c9694203803e1444101449590522e32101c0ad040624d424a879909ae08447c58b4725ee0564a9e493d915614b224ac799092a2b3249ac0ad09ae1e64414804701da24f459f8b4915960cbc30b877b136a4cac1a389349693135c6844acb868e0cc45654b479f16135c10883c910fa10c442788530fd620cc3fc817702f2076c0328105013606b48228ad2967f49dc56b493d8ef62df449e8acd0c2e4cac09c91b7065e0cec4da8b62803f007c5c549b5859a0c9c75f8328803f02b400f84d7061a1a8c8ea8b3e803f20a405689b50406011c076801e967f13ac8d9401f8ef6185c59f821923aa1a8c30c84d7003e0cbc1b1819316862e0449c83c9059a10c4a20832c9687540c5c2401f803e2dbc27591ce967f475435184d702963e2c275908a936b2df45d98b9f0692540a056ca53015a2e3a4a3c7931d7902b60568b8a8fff07dc08440ad8ee6080c10f838f1052251c4da87ff0862135c3cc8211167e4b24301865b0b4a2d4c5678159015a04e4a8e4b3f8ee6087c1c7832f0f321dcc3048b3f24951ffe10189470ffd24ee49d932a8fff1dcc10f838f065e1ffc964921f169d1ffe26b87fe967f487c77049b5865e26d2563c1f7020d29563bd8781059a3c4418149b589ae1e645cf950316b2559a4a3c77318da080a49cc9470ac51b7e22981048407080c4dc43b38422543c99486de8407011c1018ac7167e29544da8211105203b43048b490c362d0c06084352a1e22ac45388ef10f2105c1d989390dbe0ab45a843b3808e0ecc59fd4a912f92b1e5a58b7e94ab26e410183b3061924e6108950f1156135c3cc893916764cac97a891b18ad12565ba930b16a10ece02389b50766295402388291692186c5a1843501da2b1c24a832f003d125602388291692186c26b879904221824a8788ab114e22444778879158e2b6415680bf16ea2dcc0a086952ade105c5bb83b11bfe116622c849495b32cf41988b3e958f0844a8788ab10660f248228b74803f185c3bd819328a20ca413a82cd003d0ece02388291692186c26b87990766296e1a38b7094ab2b341568ac6949f0cec07146df89ae1e649f3401f803e4caa1d9d473086a2e0a101c77304064b2499c921f065e0ecc5b68a6087671dcc101821b25124ce4197921f2592128441480470c120ecc5d58b4714ba2ebc30d836f060a2e521d9c3b312fa295c5318a4f042a1c4434a941887671e641828ee084071284414877307664a241c58203065e1b7c5d889c514c22e845d68ad90c3604ec5cb84350a5653f4454835b252e2ed40be80e702e91b7e1d984a114aa29745ce8ad50276052c36f4a558ee60ecc1c5832f251207943cc84a110521dec3048b5f14be25f452b8a370c36050c34a93272666295445581851c2a224452d83cb2aaa12525afc14b09423e2c36fc4eb20a50ece1d984a1894229849528bac89431b7caba8b9c87670c1441483b3176227145308bad15b22d7c30d8215027205645cb843524910ece18280470ef60ecc4e08b4714ba2b545ad820d017e0dbc09c928702b21d7c3c78177175e1f9c41b87c91ae605fc0c182c316d20d6c19443b382961e641d98a3715a62b24108925a87671e641d98a57149a128499343b3a3e61e644148139265e4d041d9925d04b213ac4dc80ef1e850ecea2f93c707654d065cf930b16b94cbe5b08ba3261705649a1525d8862180c32d51f38f1e47ca414c82914a547ce10591f2975308845d4803b1f65494e1b78879018e4e2c9e087c9009a021c9c051c5878a37fa414c047105247127a7c18306764b4a0dec7890f0e040405981bd015e494a568d3410a5920a6568948910513c460f7832c969b08647784ad19e222e3c4148047169a156c315855f0c52087c5688ef1819e02dc223810695a32b44285930a9d7b04e48db4ad19052011c5a6855b0c56157c314821f15a2112c3b9838f1db6497c6bd941295a32b4426b8b8a95a320a43b9821f18da3af435781590f2e2b4456a94271dc7081409c94829d7b087c5688b5a99df135c8f94b4d808e3af47718ef1265e4e4c92e850d008e3b8c7788ebd265e4e4c92e8f4f19de142c5a64cef808e1abc0ac82050f2e296467786910276520a9c9d39314014fe626b821102b21e5c50081390c7a4fe40bb532f96760abc5a84ee3a65e142ca2580ed0d422ed43158b99265e2e8434b814121823b8aa25d32f0a1a4cbc28580ed0d42504e076862b17323e2c0a591d51dc718ac84886351dc52d3e26b821114022d3a9cac43128952d3e5b08b4f26ff) (ReplayFast.packedGroup 6 0x2c437d816324bd0b9e0de81490c3a326a0dec1bd0a16007c15a813d0292313a0dec01f056a04f40a481bd0a1a313a15dc01f027a187487841bd81da007c0a4813d056a06f415d80cd0c3a2e641738b1118ba04ec76b8ba914350b9e076813d0c3a2e6400f85eb056a0d9c545814b06a6419a15dcc67161a31a462c820506ae135409d86911c02240422c8904837b007c15b82b5027a05247cc89ff140a26848f8820506ae04ec3488e01120a1fe40d881850a0227f209ec0ed027a1dcc4188eda82a7060c34a814305ce3b340d6413d8c3a054c09e8a9a82a70aec09ec1490c3a054c0de8cdb0a1a18740a48153037a336c95892cf0446189c65d851d01da2cdc09e8831a5b6094c3e7413d865e0de451888b1185604f40ac813906b6293c62241bd82a6052441889770a1a03343b9933904364a2490f92c90c1225d466f8c4311621e443888c29282e335412981bc92ef1dcc076861d25922e6490f801f056e28d44fa88b10bd627a41628a1f0d46050434b917f284a4242418c9771062054c524814b0a1618740768b991dae286e2288c12940f4a3c20087ce92ef05240a98c9c9063007c15b815314211fa609c8159040a05dc3f482e390620b8a0a9c15312ee0524286861d0c4e32d428e89ef1162309a4f7c159291d25de4bb81530c3a142c31b49bb86b630ea4bbc1490c3a054c64d491b8f1e246a31bc0ed1732007ca52814b08be1a8c84892db0c6d054e0a988b102921dcc90f92c90f2e189c304850d105730e464f8c1b18ea0daca7641539056054c0a48976936b04e40a08af692ef1e5c285895d98362c6464089578d5e0564102895589aa224a48dc20509aa04ec3488934905703b430e8b991dae007c0a586a320de321c58a85eb0d2604e484841538ee631b400f86270ee618240a992c9243e22c415b892d056e277c3578797140e284c504891b13d9054e0a488b102a6007c41592cf06b60cbc3cb82b712861d6c496c4d514111d6e0ac875b125a267c4d38d730d2a050441c883105cd250e15b89de905703b430e8ed7173220ac00f47378e6e1b62415c2b702961a8c83789a7027220aa496c75b058a267a48dc51d1f1a2462415ca2102961a8c2f5869321211d6e10281590d5e04e4449817713de1f9c162955a82a71e5c00f82b713ca26ac102815309aa286a0a9c1590d5e224c50d414982a6187454d814902a61256965801e8293054c54e81530c3a2a6c0a9862702920e462198a90829303b40a984951a7624b497c88b114f61e643b9821f071e3b6c06687890f0e255c039824d072208040a4816b152a007448d938f290a22ac1ad8a3f1b9a2a7a0a4ca7b0d5e189c54887990522182424c81490db21a5454944958c3a054c54d81530577007c15b898682a7054c30e8ca102a6007c15a8c5302a622c43ce861d0c4e513460f81590576019469d939085770aec076895685774fac0a9c01f092a054c15d861d183a075462842bb8c3a1d6c0768ed70f0220ac4a182530575250e076861d092a257497c41538eb6033426b879904221e243c38773043e3b6c1c78943251e019412683910402054c5689468905708e412d8075045d125600f8977255a0ad43ad80db052220ac24a8c10905703b400f875b12ee4ab44aa82b50c4218943138781057620ac032945b02b6312a4aac2b512aa4be24bbc75b09ae149c1488773043e3b6c1c788b112864a3c032824d280a4fc24a1c7730eb6087c1c78edb019a03b4218894312af4b6c3e749438f121e1c032824d28b60e449be475b8c3a007c3ad90f08feb00f4930475b8c4e18743ad88b10a4e5284630475b8c4e187429394a1003e0adc458951e8d6f1adc144827b21d11ade872827f2315173e87a8fbe89ef1a2417544958422543c45588ef09ae1e742e741d7a686076c09d933283ab135c108879902be0d14427887c82bf056435790b2829323cc457853103ae07540a4413592ae0ad44bb404784221e4c269852d115620cc1a981410d2e0baa00fc0ed008e007c24a85c10ee61e0409a89bb09ee1c2438189430ac219ec33c86b702be138a35bc4550cb614349d68409029607c40fb80c9020a04bc354415f8b82057a27bca5309ee130ca4e8b8a89ef17044da83091286057c5c286b7293a1bdc27b820f174e2d4c5c3850f0a061d6c5678b890fea22861a3943689ef2d445bb875b0a1a142c28088a1159a2e0427b8b788d6f518c5bd8b5b174a083c0a086b702ed057e30c861b17161dcc3c084df2ada057a09ac0ed008e007c24a89bb14a6185c30d861914b2149c2e087810ee61c242718acb136a2e14261813495971e040b2929102d234d427984c094b32e1452c8ac989a6294a52cca53136a0c245c2813596e2170409a84310cb654143018b90826b1e8406d861b0c1208445c18b41128224fc5a981590269250e30c8617128526ee0768047003e12540e989b58b82186430d861706161dcc1c587810e12521c10d81e703ca508449184e312861e0434d867906ca13049718ec30789250e4a18562827f2124429413589a6145c298922d2722229c09a813f24a524ee104834706fd24e610a84350a61007e529801f171d241e0c287c883a7558c5b8401f803e14340e94829828224d2407c55b0abe18a2101c2050405074e00f850b03a5080e407837e83a7007c10181d30c32185c02380ed0ef6)))) (q (q (ReplayFast.packedGroup 6 0xb8e07183052561038e189813502c60b8c963835b092a4b24071801f163211641738c3888b3135464042e784be04e4173431389ae058c17192c706b60cbc96480ed1ac2116457e8af502b228041628431270a20f43f6946900ca1f4a173c14b09d6408a171c1910c36185c0b1801f01c60aa409a82e3142a147406392c9003e0aa44d5820506de04e41a882e706b612544f8825f030613cc18289e502b20b140f18847062513ce07693b320390b9e96489ab06a204e41b7877b0ee60e2c1c7830503ca2794173849513e2097c162901f284a438a173c9e502b20814195931904ea025c161881109fe4e14512883d030a078a171c4d70f3206440b192c9003e038c154813505c613cc197835b05ce1d6c4ce42e785520b9c15d89e089e704d4071816303220b8c26b87990c2e4b2400f82a901da1dec3b9838f03ca13cc41a899d133e0ce43ad44f3865654c413a42e3a592007c15480ed0f121dec3c387730f0213cc24a82e3065e0c1494481e705fe0c0422c8917133e4c8c12f867b21d61a544d344f38ee60d6c171c305071506460b192c9003e038c1548149026a1dcc0c892c7065e0d6c1718b33188231b412f8183184e0b149c2884506250b8e26b8799042235841718c1c857708443cc84d705c50646a1784d70f324b244d682bb003d058e0c880e302c613cc3b98d611126487c64f861b0c121e3c4154893993e1e3c4ae44f3803e0aa450642cf8ee60c1408891da8323058c0a481350ee650bc10f8c6d184e06444f7851d1de232d20c8c14919ba1a4c3c78b33040a04e45ed893482c724cc0718149026a058c30b8619059e06441978893092a13cc26b954f003e03b435184eb21fe09f496d9006912704d40a481630c2e18641678191065e1dcc90f8b1f09e7135c10886930f32373a167c4d70f32084400f82a901da1dcc16791db060a13cc4f586af02b2224c51044f389ae1e641088353234d0b3e26b879904220aa43b9921f122e158c08882e31339058e26b87990422145c3b982cf043e0e3c19784f318da058c61686af02b2224c6674163aa06309434982110d5e05645008163247113ce26b8799042231b457c82e382be24f2167c01f05520dbc3b98609135a28cc10d921f251227cc1828711204a3fec4f341658516508a088c7730f020c14166928903ce0bfa071c1112592052409a801f01da24dc602894d15d6185c30d86190ac60d4409c8bef0a3a038c5de815902ca2754963835b29f635cc171883882cb4b245758139003e0d443bd87730142293c5e4835b071e079498c832b059e09d40478013028e3e8a071c135126e0524602861b0222007c07686190c2e1dcc3c080e318da2752071cbef0a3a4b24575813906a20c140b292890716079c1ad82ff179213cc071815b238a2ff249bc111259204d4108879909ae24cc49b8add0d5e05644498ae6926f0444964813512660524576861b15ca03b430c861709ae1e643bd87730c121e0463692c9133624e470a8305114e0f2c944838b108207940f3832f06b60bfc56f82c309e645bc27f8ae89267007c41ac4d70f320aee1a88ebc822304d40a48111106a24dc30d87730c120aec6048aeb17de1e3c90f851d17920dac3888933177a53ec76e42bb826a04443b9821f071e0cbc3cc84d712660aec5f149378ee6087c1c7832f180a2bb4606821109ae487c9bf8bca906b1dcc088821f071e0cbc09a8be508b31e6422c48319b6608ba414c4d723e504460a48135003e1dcc3048933106220d430d811109aa24dc99c832f129227546048bbd041a1e3c3488828929313543cc82ba926f266c5788add15d608543e0411193a22fd44a4894b17f62eec5f684d706da1abc0ac8435022120d66028c0d17ee20d45df483190620b9c604891b177924ce09a8773126624dc18292890716086c1978af12a062baa49bcae704360c149444933826a0684418813b02961a8c182869520b120c61028bf517f61e6467742e78f3204f20a4c1350292467c00f41af84fe3f0a0a4c135003e0aac5f481af0a1606bc09a8149003e0aac173877318da4b2410f801f055620c45758add280a28040328431086604240678ae490631dcc636801f05564b1c197835b10622ef4a7d87e890631dcc636801f05564fe45dc445989ae3af20d7c135003e0aac5f48459003e0aac09a82b5035e2f7c286850117a655045708bd7040a0d5c09d92e5030a551a22cc135003e0aac22c84d517c512562ee827288b306bc967832f0ee604d40a48edb0f2e03b43158b99003e0aac228850d0a7635ec636845917f62f0c59c8af088b317ac34991fb0c7a54d20d7c62b026a007c881801f055606bc173c4d717c906be3b981490f2e007c15581af181231b45de86af02b21a4c36c88eb106e0bbca7d921f1dc62baa0d7c7730292007c10f838f065e1e5c1558c6d035e0aee108950324b62f0a0d7cbfb1776251ca028a0115ce058e03293948293503c00f413d89ae08440eb813b264e4d0c14388a903b64a5c0d74135803e03b430e8149027a04d415d8a8f157a0acc4c9861d1266058a15dc135027a125209ac1350a160b9a101c34b0276080a0decc65056628aa09ac13d0c3a007c07682e7057606f409a8162837b03b430e813d037a0b9c15d8459279218742868163126e25a4412897888b318746284163844203343b984511f66) (q (ReplayFast.packedGroup 6 0x317a49bcbd505722ffa22cc9fb055e288a0b2cd3b08b20592499cd2b1a5124b631e8dd0924b0b1459a491d88a6102a1c8c3911531246619d8c2e922f1e243c38125252924560cd8af2920f2a2c60948fda39618d48e448eb819e10a218ac315186a0cec58748bd8f321e6c6324893a36218d48d7486fa19e18f431c91fe908b085c422484798ca3db461348458416084451e483d89aa133c63e44c795262a542638a9c906b088492f482b803a0b5a3ffc79d236d1fc62cc83c08fdb079c91b44f98aa213e2171cf8705c51fa616d91728fcf463482382df22d918a63148b068f830ebcab4478d86620d1c1a48b048eb7079c3ff4717951a081458646db82b6001a347cab71a7632b231bcc4f05c70b8c64d462996360abc571456199060abc5f141b7868e24ec9e781b688ab048422a45398ae63b5a27cc5530c51115622a949089e715bc75244558ac20b521a0c34706622b7a18ac34706622c0a09ec7890ef61e1c3b9813c85c70abc5f242cf8cf64b72046c08d01160802153d00704fa43fa131c05d078906462ee827482c70254100413d8b36091209ad57b0489011e00f8047026a04f40a4c2ab14d504f6023813d153504462658aa881c707949f04047808e04f409a80e3003e4b2488140e3827a007c07182a70292058c0888c6b161e20d4632411182c6011c09e814902221dcc10f838f18da06441ad832f166e30ac6228cdb058a3b243f441638a16011e09e801f026a440c09e8149003e098c0b18cdb19c2011c66642638a1a03b409e8b990292007c1318b37027233840a586a3199a4b6c34b868e84c704f40a48636804300849c1932a82cb37b464e413d8222114c08880ed045e4b6c03a810481c7038c09a814917cd038e071813517d1038e088813d01c61dcc76d845501da094c3e9413d826a2fa40b28135027a1444571413d82ca142c09a8be5003e135c09e834b1a1104f65e98799027a007a0b2c13502ca2fa2101c1e7158d05960b28135003e080c286850115e22b845738ae90f1e083c1a695270d221c3ca364203826a098c1018bea84c704d45f2420382ca044409a801f04060d34a818be28407114c30b877b2a822f4c5708219288205dc5e29451065e540a0bbc71106821e320b2c111026a007c0bb8263293a130c280816517be2fec3cd820282cb08143c78357059e2f4c5f99527030a214c42687f911c205940d942cf8f1e081409d86910bb6552c5eb4263840a007c5ec8c090696549c427883302721a4c1754177826a2fac00f82050f32135c29688b310aa549c454929706ae55045e993e302760a2c0be4111826a007c0768177035a098c15482ab132a24544c9932b02220b3c2858990859f4b244bd83510c060c544c18183143a262a088c26302ee007c15482ab1326186c4c4851d01da2454995899506de04d40d68609132e1e3c167897b0222264443789810d5e113c4c5853b0986140448c84f9131d0b3e4cb878f0c36262428e836f0ee6182490f93bd13060cbc167871104be260435788bc822305dc00f8263055226543c782ab132603b448a932b026a06b410582e3130604444c087c113150b8e9d0875b108e0a2c3fc935e84c704d40bb801f035a29dc1718a730a16098c2868a3884c729e4967832f12fe081c53781430a02098c53842e381da249400f897f056e29d499581ad05c64b2451c83510c060c545338183143a29ba18ac77b0ee60d6c3ac93bb0cf6079498c42e38c3629b43cc851d124a4cac3b9860914f20b8c51c921f277a299c19782cf14ca1abc38b850914e10b8e10a861b14da10d41ab80a10a72050c53741adaa2e0aa41598a6882ef04d400f8149035a13cc17194710c361b6c1b782a91432031c18a81770a1a26ba0bbc86f13d2056428e82050272113c29d84c30a0205dc51489070fcd0c5607681ad026a13cc171801f0db60aa40a49471123a4cac51a861b14321dcc55f87ed135e487c9de89f5065e0b3c388825f13d2056416283150a12211c514818b1be11fb60d6813509e60b8c00f86db055228d4516879306ae287c2698b588eb70d5c9d0921d293d1b6e09a8149035a13cc1719471003e276436d92cf10de0cbc5e081590a1a113c5778a490a76028426190c88db704d430d80ed129e4cac5f88c07086a0b3c8d044f3803e13cc15482a713ed176e26a882489e7557400f41ad89e6007c09a81ad2ab913ce00f8135035a0b9c15482a709e6142c4ff44f3803e0a9c15489f909ae084434a814111fa22ac3f5889111de05dc0bc84970db6055c20bc56b1d490b9e17389d905662f72173c2a9054e280a0d6c149026a007c3b986090f024b2417394710c36142c55f84f315de27645f88c0701420d4409c94110a3a10d42ed8d2f0716079c1ad8bcd06d6060c0d687f110f21f2420b815b02b20ec46008bc12522478426045db93b2186c5f8843525922bbc09c83051782056424a8bf889e70b9c00f82a914211256269924885cf142c07142e3803e0b8c1548a1301da038c00f82e305520b9c49692b1060a4b3c197850d06de1e3c30d86090d46052c24a86af0626402c48b89a5134e23ac995851d218620dc45b84e7270a1c3c16189a908e2176a24ac99d136a0814131850113c50b9e00f82e30552052450742e381c604d4171850d05ce2b8a189c139040a1e3c349893485cf2ee45f1891b17d5) (ReplayFast.packedGroup 6 0x119a002c0051ccd0ede045809124a1001600283b689b7147428c85cb07a10ede2bb8c091e41001600282471bb900162bb8f21110a231444387d5000a36ec26d8d3100520edc757804b0b1a01b445280e9180915de0028dbb09b634c4014851d0a2e093c7168ddd01de012c21e806d0faa221a26dc4db0aee221446283b71d5e100c79386330ace16b42c6824d1bb9303628e851b29d115de60484db84b23c821dbc4db076e3c5a26dc0051b76146c28b848f10ae217c44d84db02e2399c1298d30876f00146dd85771e1a147428c851b0a2e0edc42c885b10ca4934440843b181a3c9c3198f21183e3b2c2558c8b0a02322260fc51d0a360ee43df804d1bba09446984c0d8a3a14641f884091dce360c600c08107a50ede0028dbb0aee3c34018851d0a32146c28b92bd07523c9c29f853d0ad63c841f884091dce360c1e8887110ce22041db843d1d9603a42ca84ab29c634c22bbc03109120e9c97d84698a32146c08a8468800b00147578c011e4215dca554c078c6610ea600c0051d5e30047738c0710fe302628e8517087618f47164c078a3a146492683d107a6172c0408c059e4e101c6c14c01800a0fac75747d18a3a145c63a439d809a0ee2134cbc10879001628e85190a36145c01f87d11b063004790856b04d234c4716863d087621fc4408865249a222442d83a90006001492083d31d963b9c1ce80590122008c09181211e1a391c338846e9803095c1348d308fa309a4698802f0a3a145c71680eb087a220412b885b27fe3c82134c02b0a3a145c13487d100da012c6ee843d1102216c6d7824b1e411f4628e85170fa2220c21e426981de38b20c3d247010a09a40c387b897ff1ea41c54bfd804e01b2254d33d27a612a25fdc79d0a5d2fe610b936697ef1a6c34e861e97eb0dd435f878a97e71aac3c082f104620a925f8c61d15b92f7e0318bde8b7716ec2da856297df1af43814bed99b209125efc5a107892f765c88693171d2f6636284be97af0c8ca144bd58cfe0b4a5e6d54f0d2e1a4c6424681849e498a33ec6810cfa1e2a5e4c6c10f161a042604bbd8c3a1ecc5de825525612f16986859504c6018c9314bc388822f06441885c977b113c32f4bbb8cee19d43c54ba98dea4b5a0d9c20706ae02840d94ba78b021a9a5d2c71f06592e6e063934a972f397472d8200972b15cc2e14b798d761ae42b14b778f564cdc35c869b0e052db615c89e48893112430d87b10cbd2d7e3d78eda96b34d5c4f24b4b8f3a2d2a5a7c7670c892d2e10a84390a612d1e34d892a967f1af425f4b398b3a1e2a59bcd7f0b852cd68b282dd22211fc69fa82a50c4e1fc2588c44328912c16109838096071844321881b052d2c0628e836f0c2a374c14b4afd8af6544c3034a738ab6170a50cca19068a0cc45b34a19a4322dd250aca731432285257ccf8315eb0d147c44af38ab6098a578c5510ab2181a577c437294501761e083c700ba4942576c20706ae028465b4aeb8baa181a574d20d22652b9e2dd85b50e312b96000808295bf1eb492f4add8b822b5e3d5865e95a334bc0f492628b231644a974acd993e313c1a78b18959700a46d34ac78ad638aa55fc56f1c55235615588d4940b072c5024977841a25da45ec7971179202e35f880a957718549c54ab7805637f2554c6c924512a461ae943c94f73f147ec8ff6820700bc08183a894e72854246848f207d29c6484906b091e120484249fda6ae0dea2cfc59f10b127664fe89d922c129be3f6830094b303340804a4f8f3a4d4c32149e193c22792519d577171912565b888f717150cd6105813b092904460888334946327849ba439187222a6a4f0d35d13c128b604495009457044c9ad4a29973e2e742198b9294470a4c7764a21a09241642439050943b45ac249903c9437286c24984892359286e8cb848b231d28668b28493207128568a59145092240ba502c03b267d280e42c924d07ad27f68b0848b0926450a4fdcc8318de10cc64049f99916132454c407191ca00ac03849f593e2406a4a4c04d0096427a342c685129127c62e6828500fe4f140534335866a2c324f7c3331233246458349eb8956138a4d2d0d7050a44e243dc2812412437a38bc9a50e2d20f63cf936126ed0cfe43d93c0866b30cc19f8b7a86670ccc1a5833516c90cce567833315f91c5e4228716898f131c41e8c850992323a4eacc4f13aa31424f4cd3b02ca2a624f2c79f0705278e25f868e93c31e7c32149d9a4ca40da4eac433188d274e3ce935893a3085c3d08531246a4dc2088c11116020ccc56a49af82e2411a214c3d9085118fe3cf863f26ba4dd2088c34b066a2da2062c0c5265a044455649ad81624ae24d5cbdb158526a658c84d7147d2696422820f041229124c0c4c3130126863cc8b9a933f35cc0ed8316933b1a442689418933710d462349959fc6039c7b94983a3c237fa11bc051046d210e905884e8db7133c36d4839827205641628183149e4e143b28843107126063e0868e836f04e40db4979aaae402a4bbc20f040a26824bacc5721a124961028139124925a68d286d32351257610b8530929f10e454d4917922e008a4a6c12126d9252e3cc86ad09962aea4a4c12d08f924f6019807692731a4c34a8a20926f081409c917a8a7347cc651421d843a497a22cc6490a710ab6156845913a50ab649b82b1055a))) (q (ReplayFast.packedGroup 6 0x7e40ccca970a32325c00186890ed207640f0875f033107e6056843d09d50666a41813b0a1a2c5a056c0030a32145c2188199015a1e040fc8679097a079c92f8c9283f31e041d780030b02187a056c1990006146428a85170862494421681f9077e0f7c1d885e5073e15d432b8c93043a142c218853b0a322a5c6268b17192a326409d86330bb636c464b931f01590e7e1cf872087bf0e7c2bf872087630fc47548f13091e12046da931f1e1106662188199097507e65dd86790cea07e425e41998742000c21881990cf21e041d7861e8743160400141998f0212e425e84211109000e4388501000500160cc80228007147428b8c7510e20ec40018883000a1dac28a81d90ebe145c2188867074221fc2388c810c3e226425b83bf0b26158c1ef925524a22f940fe80cf0f16283456f8c9b0562221c2838c9f0d2232743d78c4f159a18fc58285e51096178c95393a495bf145428b871b0f56327c3488c9c9133187c213842d07be07dc5ec856290ff146c28b8c8a90cf146c28b887f10e200144338697197922160f781f7187e13fa43fc871076210c425c887f0f021dec2109499097921fe218887110fe07dc25d487f88620ec425c8871097a1de421184bb87b24942211c1f1084613fa25cc4bb097207dc3c0842c815b2b7c35e80ac90e30fac28580050a3231fc28c869719311c861ed856287630ec428c851719260ec439085170a0e327a433c51b0a2e141c66b47218e421a5c0024725833e4e22390c3b10d83145c64043b18a02307c00284df0a16146428083b08b271c84392856288f3033c216443d8a32145c26f8c92887715c460443eb8a32145c64943b198fe32643488c968737164c360856280070ec4002800307360fac6ab8c330c6630d21f5c3b1000a000c1cd86330ad2147428b843b1102221446588c507d6150c2f8828b1c210fae7128e108763220c6e0439b8c6615a46038c35113221fc440886510b6303493983a5257a2394243802f18820fcc62f4003800a15a41cd80031d52226478983eb0926121c6da8f09087a12ac7638c0d10ca0ec442c8ee5075200bc602443d8246146c28b84790a02322a1f5c5691d522264789851b0a2e0e9442c8865111230342338ec71e1212ac6168c1e8007102400143d3807a02e21d8c51d0a323092001c43d073600142b4851d0a320fc41f58867076230bc606886910ca21cc42c83a9000600bc1e98d62876300142b4848710e2124c261851d0a2e0ec42558c270c5610ec440885b075223940178c40984f00142b4848710e2124c4418c2718ca34dc61481230abe11e42838606984f001424988831896369430381230a0e11e2438cd6d18ca3b52433cd571d1a3004438888118d2310c68843eb87360fc421e800507d6355c7468c0110ea21c43e288671102119c6348e991a22311461343eb87e210f40028569074a21644328889181a119c6178c670a3631941f58ed4985f35746328eb4887b0e6c002840907e215a428e851718fa22646ab8e8d180221d4438889b10ce22046178c0d18d210f42488e871a22036c6cf8035275131f674e8d7118d7319476c4c698a3a145c63443eb895631f21cdc8830a3a145c201840507d635f47728c0110e2220421e80e9073634b2634c0e9087930161e58c0498cf147428b885b110210ec31e8d4498cb00bc60092850751312e2468493090e312a620cd6d18523574679855b1881317e6b18ed5140a3692625c55f0bae3b5475a8ed9296a3692622c05919d65394255855b273211dc9898199002a049c03b84e3044233a2621c2531c9d3106a728d70986b147428b84db087622044384c2f8a36145c76248878a32145c284850d1925220e2c1857d1106147428b8ea9185e30d443f8887087530d692684db18670fcc7464c2f9106355c2bc8ea31d5218cc2188e110cb60a2c5c6494d83922532613cc0d1d0d301e28e8517180d307e28c851b1911220e60f80050aaa159428e8517110600bc44c8c090752216442d8865249a22046068c01087618cc2be8f091d8e3b9478984fb095611da441c0050aca220c24384670f8a217c1d24883800a307c613840911053096434886510e621641e980030751220e0028c1f184e15542b2851d0a36145c4418c0d11323094249927310b6220421d86331e123c4c76384ab08ee30b62808cbc9133146c28b848d0da60e9444c84d8984b15542b2851d0a2e30941d2885b110230b2441c5650a3a146428b886910ca220c439885908760ea4319800307a63012612c5550a3a145c6128c2d887618cc7848db51e2652d47634c258aaa159428e851910fe2204926885b0752000c1e98c2d184a0fcc76a94b51d69309e2aa85650a3a145c2be8d7d0c6610ec43f888110ca216c6069273074a12342438c289803147428c8c00983f001460f8579184d30b61f98da498571a344024c299ada34dc6ae94b51ae1309e693856500563024782855518524c7c6d88493184d30a628e851909f63b7c4728859249a136c1e98f1d010210246bb4c1f800a159460f8579006e30a424984871b6252c47824c298a3a145c1d2885b110210ec31c8e22984f146463f4c25891a3c046f78ed89813121c6044c1f8af215f478e4c0987564bec2334c059afa0fcc77244678a32146c3338466914b024401148878c7238422bbc5190a36121c33383ad25f6) (q (ReplayFast.packedGroup 6 0x1eac2e087029aeb08649a2438d86b20e32086c02b021925761078b6c8c8710e415b86428e271c4c4ae4d73842248b26b0c0470cb132de3d48eda8e2308543884905842a4b0a481c0cd13051cd61188b9a81bf06143878519196e1cd4482890303c6236406f86428573183c15c4d5d8e1e1e543994d55856602846ba4d3b8ae215b48f24d358f5e0e2a694c56f11c9349e2b782850be24a74472410d821a01ba68cc69322c908de2c782369a23422c24491fc94e3130c5384cf389c63a442604cef8436521a675c21b28f90d7e10d835f2629155e30789d2802f155c00b822e99cf050c34b95488b6b10c4aa64307860e1afc17f81e725150b662a8855b0b6a0b6249ac69109aa24d266fc81d1a6a0a9266ec74b0e7e1e2a66cc57b192d335e10f928a97832f0421f4cd58ee23b6a668d1d723ea124c83d4b6996d20e7c5ad4ccf84164cc265ec20b26f532ee2ce86bd29c509e62ef832304f132d67ef834f28722132656c5d30baa1e2a603cc07071d0ec634b84d30761325e97c85630bb20a8a647d4a50286291a645c7a30e11322627d851298fb154ca894c6997ae0e1c3c54c678f021dcc3844c5f8d361a742b14c4b83d20a8a622cc450c7a3e6a622d1d90c7247a2621c221020d31068de8c4120b612348344c41891e12448e148fda41a23f261fc7a91c5130d661a9089091a424261ac48f0926480a2e2c5c504e930ce13a8271185f177c1944c2d874a16347794c29a76e1c1a25ec6bd0979309e3d581f8984b0a949318c1f81da2e6229fc5d90a7d30260fb82a4980f07a41524c0580620ea25ecd0b10526439a5b5c56b1ded2d3e0178b3d8ad6163477e4b2f8f4a197a055c287015514fe232827301260a92133c0eb005e01fc05387d70fbe491c43182670a7e0ea2595d1e125212c168ae9159091a4502577c0cd05492b7e10a950c95b3180c47fc7a5267521ee1978fbf11fe21ea566c01f0cb12ad636494e68d171a2c6d74a9789f61a1240bc8171c6128868b58fd7050a4382409c813104e0af250dc41917bd267e2ad85550b8511f633c84fb08f9260e11c82a492db0564a90938491db0a0c2fa922f25bd23a64c19290914b148c9e1489f843202dc6c342b9857210dc518489982d21b2411c8302885749640a640618442024421587730f12188c030883488b3094422c82a490a31e5c427885111de23645a786dc911f0db40ac87fc8a5b14b424b888f115122163ca81851ae9220e0608aee90ff186c222865e90e31ecc1c5486797be36223e8c56b2a551dae2a8855b0d4d0e7e19e839e82c709c404981628ed31afc384472985621844390c79d169610e49a847118f3a2d2c21c8e548d83286c5104657841e4f72323c5b90b7e158a31fd3ed0149178e2b7856b0ae248122edcc6f179a493a2bfc5590aa6170a28ad3cb03a10b6699586588593385c11a41fd81ce029a055c02d035602aa0f5ce4d04aa176c70781eb055e0dcc1bb851504e6157c1ba8271003a0b6471b857f1d4e37146aa828b260e3a2c1cb85c500ae089c3c487771d4219642c68ddb0ace2d745b582c9119107ae707857f1d4e14546e28d55051607f40f5837706e2178c31a90bb1d42096408045e386e2383c2bf8ea70a2a37146aa828b0f121ddca678b7c8bb70ddc707857f1d4e14546e28d5505160dd459d837304e6157c138801d05b238dc1628b3c8a2b15fc7538e0f06e60dd41bb8de90a2a09fc59e8b3b0bb650942f145db86ea0ddc59d8373167a36742ed85e3858a38da2edc37306ea0ddca5f8d191d2e3ab42458b448aff383c1b9837706e215fc6df8de90a2a09ec56c457f9cd60dcc1b88de08a2b015c1498de8897749646c544b9841e084c4c84471845201fc3dc443d8af24eca214c49b0f7d02b629185250159108e203865c88434fbc47243df8f2a23a442788ed10990ec63c992a8875f0454245866708d90e7e16287110d260e7c41782e487431ecc32c439f906e21044cf4343969648d45b6421d83ce4a220fcd32b0cbd02b62ca83c08007000c28e851918e61404056419d8a0e32c2002c19d0009065601988a4815b1f44001c3a1015a065400187470d4d078610f8388832b02b40ca87a70f5a1a8c001419587d6000c33c80ad0ee61dbc21883d90329067e9cb8380832b109c2119250815b065405686c0832b02b428c850118fd02b60ca850b0159065600181950d9a1a8a056c1950d9a000c35185190a2e146c056850719a106660cf8729065106560ca80ad0a36145c55a851b032a145c05680031656066459785190a1233420ccc13b0342146c28b896d0a3233443b2851503be07643af819919ae1c745fb814b19ce365c372878a83331a240f041958a02307c056c519086202b40f4819503320fac92f84df192d06660ca85190a2e324c05681e90862497c26186cd033206560ca80ad0a0e07f428a800317764b740ca850700061d940ef81d90ebe145c35e889f0a021a24284821c832b02b40fb80030d121d940ef81d90ebe145c3c08425097e065426f8a990a12141c58c8c9f03c30d540fc41958f0202b40fb8425097e140427540ad83c210c425d81e10ef602b41a1839f09561084392819500061a243b281df03b21d7c28b8507043b327c54c8b19043a30e21cfc43108510d0e28081e0843b0d0c0fcd3fd0c8d066628c819883c302b42618519087a) (ReplayFast.packedGroup 6 0x1ad4309822705921f1c148880d285a0bb4a0682d5003a510c32c8e0d071e04041564485801e3a0c2c0867b015a1df40fa832b05e70b4c184943a801f07ec22d82e105e6354c20b8de70452003a20bc03d015a1e1c0ff822f0aa6091c152854e801f148429180ad1db2105ca6081fb08b60b841798d5329a639fc73b848b022a199c1cc80830ad21ad42428547100621642148d0d0052184c460800f1cde02241f78e708853094c05642f38a42148c0568ed9082e53040fd845b05c239dc08a86670732020c2b486b5005a0bcc6f3822900fe121440087c70c2610a2242c5cd0ba239fc1f88e7085e707ec22d82e105e6010c73742f38a42148c0568ed9082e53040fd845b05c251ec7388081005a39dc041856919f20bcc214c2531a190bce0fd80830c26216c91e88590a42148c0568ed9082e53040fd845b05c239dc08a8399010615a435a877503da1ee4113803905e60e3c7434417800238d41708d9283f70954056c0ad1cd207ec72582e11b3210f422d41fb83f60004719878703fe15e420b831b045e092c00982a504e1105e0fd857925b6378c6a682571a161e1c0ff81ed0496371c1528e0902020a4c13e80e7136107ee05687830eea1c0c29181ff03f6147c0f681f50d1e13945cb40ad800238cc33d878303f602b4572823106022272056c1ff03f6147c29181ed03ea21ac5cb868f03fe07b43ba82572a6617049448e09020246d2000c00105ba0b6c05680df9dbe4edc6cc40ad9b7a36844b3400185861df40fa8ebf05be000472583291d0653541298e771a1a00a412a808315ca1ad402589731cf63b44242806f0f9a48aca1682c51509000675f82df03fe07ec0f681f501be39a4a6a8e590002020c4358b97090a02b41258dc6815b535472c80ad0852394a000c2df1cd200042c087ef27c9037e1298ebf04aa105c6bd81ed03fe54cc0808ebf02622b943aa94d501061ad4089822b0a3e010c67b85830a82348c6898ce31a4233d4471856b0ce20eac42c885b111248f4235846d0b5e18ec2d6849f099e132c31e86350c5e34445608991034e037a2a0c04b118e15042b585671ab23a7c75586d507e21f347648e8e918f012c35a851f0a46384c6ac8e9f01ce05c436a8991131a1f5426588c70b5d384e35a8d4b159623042448f028b07020c6828e131c3e012c2b58acb25661b5220bc25501060b7c1618d33048e377c717858325b6361420b80431d61105e073804b082d160e35a85650afa160c7218ecf1d613afe75f8d991dbf095422d4edd802250226d0c2551cd1345e1e18d169a9354cc6a4489d913a0b5267bcda1006200ac67b4da19b4200a4689486b8de64c72214c49b085221aca59442387f6108a76cc25512cd3b5e07484209da334340b88e7a9d9b0b5400a822e9d9302043dc4ec580961b52761c553045d3afe9d9857912cd35ce0ad8d729c87390c16f8f2886830abc1a04613809601343094e9b9d3654a471c4eb98bf618042b14eb58bfa18145bc446b822a12242354ead90be216c469923d12253a9e386832c9d470284a194ea18fae533274bd22b247a386c1768e868fef081c05087f681e308540784e938f5a494421381e924be137c1e34e8b899e1ab48054e87a97a16ba0d9d297036539f62ba86a69ce715cc3034e6b8f3a4de2720c0a10566390204bc0970bc209d26adc0d70045309e1a59368933b08544ce4b3988720854962481384fa204c6d5446d822a11b2474c8e917be2aa2436c7810ee61c0a2d9c5630e36170a11bc86d046d16c62d9853d0b611b560148d5a8c7718ec36a85b28b33166459c4017802e309a64bc017192d336600b8cd898bf005c62f42d9802e0b62733c0172105191e00b8646832b005c0ca4593802e164a1cdc0170735001600b80048a2b005c28a41f9802e07e272ec01727992b9e00b8ae696ef005c5bb4b79802e2de272dc01727192fde00b8bf68b77005c2dd4917802e245a4d6c0171359245600b8914831f005c0c7461f802e187a69ec0171a79395e00b94909cab005c8cc4e4f802e4be2121c0170485393600b9336921f005c4874e47802e4aea71dc01725551c6600b871882c3005c0b04e37802e4882354c0170d51008e00b80228ac7005c2b14c0ba83a302a718c3931c5600bc9ad406b8ade01aa442c77b0cbd112e1058f4e874f00bc1d34343869e2212030c44b00c1085e10b83428b2315d42c846db8f361b6a4c1c61d130512e610b84b896db084c5b64b478d722d1a6d4c0031b5138a60018e929a3f000c68f4e2380063bd270bc0031c7538560018e569be7000c6f94d69800635a2707c0031df538060018ed09bfb000c7754df180063bfa6f7c0031d7137b60018eee9bd31e3ca2e4839867620e20bac20b02e9378626b9404836f083c0db41d78f32075a4a3c355128d374e10294d091430db473e45ed8412228218cc56f0bd9062e0c583189037033c92846438c221e74966881b0c85373e0018e729b8350c42974ba5974a0d8215cc21305710bee94b884d06f5087617e82fb0ee20872398c7910bd61cc26dfc4ab27e91b8e37186ef0f1525962a189649b77192c3298bba94e300c45384db38f021dcc3804d1180620454538d2d507552426835890914e234426d8c61b15ad369e2758d889b3b1e7ca7a4b59841e2d6465f47138f421c4a6cbc3ff03a110be21784569b0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dea5e4c57d15652eee3d2865901da011c418869b10d92e5e14580e71efd2d7616b92ee969303bc7f84441850e29cc5658fa10532176422082e11fd52b965728289050e3fa2038c56b00e12b2e565827b050e3ef259bcb37056a4fa259bc985056e2a3a4d7cf71135e461a596c23100ae10a417c85830ac52b967ee828b23152b2e7ee827d21c92b06118805701be05842624ab78f461d62553c0ed25b52a562b78bc111c929c63bc876f0e05105e20b880386a22c1a20bc34d06962c7a121ca71069a0d2c596405b819a0ddc05981931522105c121805b1c6e200a538cc5d06ae2c2a006c48f02e22b2c5388863001a1f5436a4a738f021dcc07680470ba62e6462f870294df00c446649f996360d2c628482d94260adc651444186ee15ec66c89670c0d0afe2b580e70c7a38ac038886310b620b491e8881057e16c45a48440934f1dec01980f900e6245448b83289337118c15b8eec93334c0c8da45ed98920acc50442c98bfe1e942f687390591265e4fb8a1113be3db44c3498f99060ad4624498d8c7a2daa4b9cb790401240648087a90616011c60348d591aa115a4b3c745099524061c48bff03d23092476c6d3091a3ab455b48e78b162332471d4a111ab4b3c8da47cd85ee1e1a29ec04b005601b43e687d52456218c11a853d11c923362b58efc88c7012c2c6802b0ad6118a463c551048916b62b58f0a88c745e42d682a908c5228610f81068fb7012c2c687da8b7719242dd489b8f5e2e52164c2c90ac521ae78d87070af62de22ddc5b70ae6193c17d8562802f114c30085fb0b76005a41bc8370282050c4bd4837931604e44d34809a5fe542a400c8011371200e092816a90032e0c21a8b8a8faf02c435447bd8162008a26cc89b09b11e2e00e8e668f0f10a416a47838b9a23b23bec9df086a305a3bac99b13ed1cce5098c7b086a327a0cdc19b0e37065c01141fd804e07f219fc33f1b991c2e3d585c126750c9e6db83268dd331b41828d650ee24b6c53746e38432105a35acbb916a6308446a8c0e8cff134c0a087a1068e46da33ec30b0b82361ca1086bb0d723ae4341405f84da066c9d182a280b7017c02d80de88d7199c235467580563b5a330c569244d1956a778309252118ee30d844524a24954aa9462f8d7e51ba0b9c20902e5184e10d819306b207422fbc30b10e1166634f85990cea19dc326865503111666539869e800300042cc45b3800216ca2f6c0011b7516be00086e28b3700045ea4583800232b22a0c00119b914960008c68885700042154523800217da0b1c00102c512ee00084ba8a4300045e4451f80022cda046c001011913d6000867c899700045dd44c580022fb224fc00117e912760008cfa891700046bf448580021c2a22dc0011d6510a6000867e882f0004a29439980023952095c00102550bee00093be80a7000402942f380021c6a164c0010b350ab600086e88403000472341ff800249ba0fdc001119907d6000866083db000492c418980021e2a06fc001040103163c79560815b08241a382fb0bd9028e5bc870481070d3c5fc4045a47a359a01cc9f9098a134c54a400f8a9e154c96d4001815a09540568001048e00e2000c0ad0002003c1298d04801f000424e8e1f015a3b7c0228e2f09222a9a000c00f0086127402287750a3e148c3c1800103f61c043474001815a3b7c014849d008a000429185211e3238fc74f85712982384c12a8082801f010c06f8043015a003c129849d015a3b7c02280010a3e148c2908d231a66028c68985710cce144c062872b11ce1a62007c043001e073c056818904a633d20c4c49d015a3b7c022802d04a609546918d331a26020c35a86d31d11037e0568ed9008a0004291852101be3924a60932481bf02b476f80010916124c74d40ab94be28045ae40a38a46148468394c11a4101460c488a0808b003c3aa80450cf62e9a022c6890002003c19782e51066240406f8755015a35ec0ff851f03da148471f8d4904a654cc6838e05020205c40738997131e264438787930e65003e000800f008a5354a948e48808b003c0568001008a392471e82531a0e07ec0418ae500a2010c71c40518d6a02b476c80011b2600a42b584891182352c7024045815a09543be81f5008a0cac00780a30086116c0168429010602b476c80511e1e380c6998eb1264a0e6408a822900fe184c9ad88c0814702b4129877d03ea0114195800f0086020c35a80ad1db201447878d851c0634cc75893250732534c46082471e5221646ef922b0a8e50b433182ed05a50146056867b0b020bca022c2ad001e02b476c81ed03ea105c0e881fb0106116c35a80a304a62b940228d4719ea35bc01480431ab215ac2448d4b1181011657281ff015a07b412984170202089c22d947b0a46149401682c91a42346c6828399022a020405587d70f7201140288d1685932b9404186b508b651ec309848505923862242c45b03560a1c0738998859302041cb802d044e19ec70e81150f7a2024a1682ed1139028e20b825d015a13d46c280a304a634ca051c1ab005a02047878115073202b430982471bbe38bc113828701450ab600780ad1db239dc6cd8e830732045433d82ad0dea5312156c485082e354ca3d8e71010202b476c8d9b001e3a0c1298d0d00520004172882f106e19ec3c381ff0eea148c0f6808315ca) (ReplayFast.packedGroup 6 0x1b4c7f340458bc601124f6cfa10516415a29bc1c70a6e08924eec1cf24c1266e644840a923b51d48d846a1804a15f49eb891d131e26646038a07054607a4944874d25b61a824c7c57d2a62263a4ccc2470616011c15046a1804a15f41178013131e2e6430382a10546157c12381e9290e1a8417d8942931f2f241ad8464931b24b449c8f5302e209f479849759f4a09f481049439fd609f48754939a1ce09f47f2492d9f4209f480e491d923a24b46038819236924b648e82471f2646d248ec0250eae2f22000c001078924063ff8b0a8d8f009419792d10b76263c7c381412a9a3042361c6c70d86158a471c97523dd23564c382b71535117e1ac92c9089b11342ae882d073e30ec15b89ec808b0134460952b10b60adc02242b58d360d9a0dec1bd056a117a3e6c025065e0ad47c387cc908f30d48f246f18aa6256a35bc7970f32326a2e7c5cf0d6d1b9637286f1031110466668b29155e331c2088cc28f9b2af44238cda8d6f30747b68c508b9f0ad41448c108a7f14fc15045bb989e0ad464d455d9286307229ec4d5028205e2242c9dd056e305222fc2b713fd113650882b7194110a60c4832d08521b2a17dc2fb089a287c15b8ccc889b24e415b845e85f71a5c34a8a35056e338215fc32101bd0a26496937284f720dc15b8191a94a323c54940fd8dd61bf40c4407181da0a92012c071004a03f42e78097008609ec12a819110e22474ab2419181fa01c42e7802504f615e4117801304ea15640c882552206170c0f0853c850f12c40c4427b804a03f403885cf012e010c13d803704a608bc2a98275050e559448e9102850f078493c427b80e203f413d824715c909ee03880fd00862d22038c07104aa15f41178037004a03f413d865110e20414ab2427ba2062ffc2ae838a80e300942be822f0026510c01b80fd008601c46898bf51a22118c60b824704f618ac438956501b604142268d071a1909ee03880fd004a15f411780132886010c6898d11006e2fd42318c17048e346c00a801122062ffc1c4838b15d6181c57881e503ce1dc4195855f16b901c6012857d045e004ca21803701fa010c4c682471595009607e802500e209545724071804a03f4572802504f60a4407e8043048e094c5cb8c24804b15f4117801300e2092c2dd80710afa08bc12580250d6d01c607e8025159603f42be822f002600dc012825b047a0a1c17d861d0c5609ec1bb80430bb211942b187231fba01c432988a527ea460c8c48f712302039c683407190e2096c11c823117e22f5450889f713be3db40384287804a301c144857d090a08ba012c57d045e00dc012827b052203f40218255048e0ff415f427b81fa09ec572857d045e004c143824b0f9a16ee90392630bb211940f885ba8f9b0a1c2be822f049609ec35bccfb090b00dc07e91b508830ff408242fb8c3a206406681051e2a119464b865305f50a1e143827b10e2180c57a428997fe312a143c27b0afa08bc01b825b047a4f4407e844084f703f40218255048e094c4cd824706ee15f4117801504f6187490392630a7e07c40f493bb15ea1e943e6848484f7010c07e8289050e0954123825304f646d44c68901179109ee14880db020a0ff47fc90091f723bb479d40fda5b6534c2a980fd0a9e09ec35b4565a52213a229ec6831a6a273213dd2db0aa603f42a7857929a6010c123825304f633dc6348c5d08c633d207ed2db29a603f41ff945881fb03f496d80ed1abe00f405c94d30aca15e429e89990522091c129881d11c623548e490b91ef623f48bc453da5b603b42bc94d30a7a0e8432c87a515e914f614480fd25b603b46af803d0172266496d80fd052215e42b294d30086091c129881d11c623548fb8f8f218e14f48bc40fda5b603b46af8579007a2bbc1188247049208e411d8023176e557c96d855301da20644ad819703c203341bb85792a66534c6908707098634cc07e80df024a29c41944d3391fa1bec7b28c51183a2a6c64d8b1b0f42348e0ac80069a43462c8c4863518a230746508f6d15352ede96d80ed15de091c0f0857929a62bd45dd92db0aa603b440c895b007a357c577823b0046065c12381e1019a0ddc2bc94d315ea4c6409280b701be27e407e91d291372edc15489dc8abb2bc444d43c387863c8c259855d01bd346e6a7827d1bc9345e3548e57013134365ef8d0c9a273fb413e90ec9a233fcc13e90f29a1b3fbc13e90ee9a171ddc3c486589a0f00ac2b592be9a0b2de43814071a3123dc48c080e700e1312e1c48bc9189533ee1c4838b03d24ec2671c0ef09e5311682b8f7702e246c229ec2b70a7a31125a4c99b19c630945a4828b23a2118c8e04cf98aa6157c7664cf7a1e609fc8e8427b84f60a2484a91011eae118c87b4cf59efe09fc7aa4c69a1da09fc8e04b9799c631a45cb8b4899c73dfc1458f3298d331a429e80271fd9337601e923a96933fcc2318fec931b09ec1438faf1f863cb42318fc08f9b1f3498c42bf857e26345a48c68995b2f547f84c69809614f403690b7237d26367be8f79131a3dea15fcf4d1f6a42e485e82bf2169266e14482871e7640247dc8ff908c7266c155846298bb424c13f90be984b3ed414590be94df16345374b4997aa2d2260bd09304fa3ed2607c0b9003a0234259816a980f18945394bf59eaa09f47994bed90da1a0a5eac0eb01ce)) (q (ReplayFast.packedGroup 6 0x8fe3d7862e82d70be4022816b004a4b6c07694d31b5a00f49309533060a4ac404d8371065e08fc2838973029609ec3648c13203a4124272841104fe30d211fc16b00e2302c17c804507a6022c04892db01da494401e92612a660c1495894a11332299441682fb28fe09fc87d416b85f2087c0228071004a02c405b80b5135a0c1463686e9048205ac3d4823f15821c6c1b2416b9db61dc43d482ff06ca0b2c72b40459b5a01120a9ca1f05562b145618a87073e29fa022c2f906e201c40128153008a4b2496d83d30aa203b400c801d048a096c1858385011a05ac1ff8371011a009444692c9076e142c4b994a1096a09ec4f4907a808b01c40a982f925b61544022830b19de28d412d4045804a054c17c804506b21132022c071004a4b6c076855102a62234a699533007a0be41b883d30032091412d8385008a0f1460783b708860bec13d89e9211501160388c0b0aba266446a882d05f609ec48d8044946b53ac1e9415385f228d4a4494d301360ffc28582f9259200941ad8071065e2664532820b2a86295461d8c1d1942054c64146b58d6a328c61d8c1d073e328235ac2ab0d6a2fac5e3839f17d128d651a8451086201c417c9489016e026c4cc86f114ca374c54e87f3153529965f282ab193528d603882f9291202dca698999146a295453293df1535299652a8ca3183a32841898a9a94ab01c41558c13027229aa51ac0b70295287e53b8a6514f20e7c533499d889a0d6413d499995c60aac58d497192e208bc008801529ee0f124b8c5510aaa25c41e242f980e2440a17bc2f905ee096a22ac03f08a925ce3a18a34913f3f9414591b08d8717e43d285ff0e821a0e3618188890b1de418f82fe864f0d8c1668326845b1e8c24f41bd87fa14ea0b3c61d06ee1eac5bc818880e301c40de8167240e4d3c0f482471a5d06f60388025037a08b499d87a506c508b60de8071004a180c1b141bd82ce06f4116807102ce481c11c934f03e24cec3b7832d10221ec43b8861d0d0608c406881f726d64d341868bdf03aa1304242422d80e2059c9038239047a4d3c0f8936b113e15f49e880430f9a0cb4408822d121217b244fc16700e2481c11c823d269e07c430e83770afa08bc3e68015065a1e1c3d5889d8f6213aa3e6c5d50f171c8c2b146f1993e1bc46524749914a1b142b146f1953e2804610416782ce01c430e80370492399c99a801b8036201a365c55f04ed0ec62758bef09c50a6610883b082cf01c40b3861d27360ff41d0416780e22b6403880250532059a22dc215133a1d846bc42998c3a0ddc34187ab0afa17645bc818906460d8a0b3c071004a0a6499d8363063609bc0b3825b198a116a242c4e90909116e118802506c609b499d87b10ede1dc432d861d06ee114c2228bdf03aa116c242c03d25b626040dc429980e200942ec836706c6534c286831b02ce096c11882390532227c0eac1d505664bac24241d5941a261c4fb8a1103aa277a0b3c247061a498c0b381f70afa0c0c3b8933a8b6b268c509898710522842242cc11189e314c9b98a8881ab08444c24071804a01c40de80d5090a16d4458845f99de117a350d0eb04fe46e22dac071037a03548788485837a033440c8aa71d750d761ae828b0e9106f601b8249054203b411740d580e21a8401280d51332096c11e8485290e07940f482a301da21b472781bd25c60d92242c3e1004a011c15181f103d2034494483d30ede1ea41b2832d059e1f321f0c8190ee63b6a06ac071004a0d9c06a825b047a06f440c90f0845b4b8c44e41bd808e188462f886c81ab00941b38361008601c49a686a1065e091c7c982a1053e337407680471c9e29540688b47166e130c2858507037a0f846848a8b081616d42424071804a08b4038835901aa00dc12486f081ab08b4012807106b20a6c3e78cef259222c422640718d961e2c12d8071019a0354403478b845a1b2c124878b0fea1a840a588e384f627b23e6c2fb21991e2e94783ff0f9d1b2e1168377004a0e1c18580470d96132c3aa92dc8d9708b401283770616011c12382a501a214945eb8aef0fea397c40e838704a6010c45886a105221e2c145800104f61d2401f93b30de215442aa835b0d960bec24c88e28e932d743a48f4708c641c23c5c22d0616011c1238aef0fea094c02186a1029609ec1aec35d16b901167a4907520e6011484747499f520a2c84646f1845e154c076878b04ed0d767958fa508c63ea2190c4fb2429059e0b386c3008e3024181422da1e200940668071165208b41ae8ebb05371bc496d422d9652033403886a106ee00941b0831b04de0c8401f803d045a040408282211692096c118823d04720a6c2b1897313da1f342618a1f0e92132a3e6c4310f9a2a2a5a4c0cd00e21fb412382a50f02011c7278303168e130c5a44b5d9f3a0a2c80b4b49819a01c408284310202088436343219652033403886a1045e16040768aef048e08ec19081010442052c5a48707143d2d2627584e30f462fba190c02506c209b4011850b02960c8438389e903710c860768555004a0d84190831b16920c8c1bb874f0a0e06242568476969304bc1ff875a965303345948071806e0924038822e965303340128ae584660d9a565c12b262528d63a78188943f247454e8a07940e0a2c6224a07a5e63cc248ed0cd140e0a2c48e4a079fca) (q (ReplayFast.packedGroup 6 0x16f415493b3140d0aa60048a890566261a0d6c01704ae0aa415a80170b7a002412a93b3043606b4503850d002e1704275421b843634ba154c01704aa16f49d982b513da0024229813915c60aa44d144538012261c1548a6a889b0024ab24411812a09da1aec25702090cb62b982aa8013002421e801682a71e5c36e407181ea07b4354400980120cb49588025002e01c4004948905ce15fc0238411196e0d741ac827304ae092c374815309d62632208c7cf04a22bba1aec009196e00941b28edb0ede005c03882e7291215fc10f857904ae092c11785c31e2a040437480150ab6554c230407185ce01c2196c255002d0c9e1258aee860f32dc1b242fba53205f217ccd6525b50ad600b827f8b7a4b6a004c01704ae09fc2208008806715cc5ca8af10e9a1d0428f4009802e095c17c82e70066005c012810508a200240668ebb0b7e09541258aef0f021dcc72782b509c61c1217cc01704ae0b9c0198017020a1144274868f04aa227a004c009220507ee3c087730e0900ce00b8257002e00240fd803304fe041421886ff09be130c1258aa90d8d07ee00b82570066005c2df827f020a1fb42238b3f2af64c32019c27f0066041422881fa84ff005c12b827e85ef1c8c393864685cf4f6400b427f84fe0afe00b82a78b7e4b6a13fc00903f6114437d910283f7011c0048025065e3b4c2dd92d122062bbc11c82310b9d05ae1b9818903f61e2a09ec7cd1149002603880b7004a002403880b708a6005c2e08047004a09fc32e40718dbe00ce12b801680430afc0b14017827a008400b80330cb610c41298249006e4c045f68047074219643b8807105ce1ec4153802100ca01c4012832f24f206b472d83c928c2226a00bc025004200cc0b58017008e0be20b5c033002e011c0b5827d8f4a54220b5c0332aa200cc012827d05ee05aa13ec03304fa527400b802100e208640b58653020e0324a2189e904a624e217cc0fb0cbe4e6c3d2900c85ef1ecc1b3427d802e00cc44e816b8066005c0239506802f00cc010807504a64c045f68d870d72005a019c16b006601c413e42b78ea615ec155c5830c0d09f6a449102832f02bc72e416b80e2503c0cb403380e20bdc01992b1220500ce17b8021006604f417c82490fde154c2c084eb02d6227c48e89aa82d701c401282ab05f610c415b8aa9043a1a3c517816b0c6a401413e90fc856f01c415b8a6a85f727a443741f98bbe07e20cbc071199100ce019819705ee32dc17c42f784a60082019c021006601c401289cd1f6e49e449e8371038a014a0cbc021004a01cc07c80f504a60be41b892b10fde065c1b280af1cba1a3c27481b8832f008412982f91db61dbc1b8819701ea03e40398033122a0cb406f81250f790ade010806500e229945dc946117d1065e038800e816302c471b413da7ae008209ac7a50cb103b62c6858b215d01160cb80df024a0cb2010c071008a008409a80ed0f4a2eec32c82f7008d03b60228135004201c401282b70f56196407682f71062185c3bd886d0cf608bc12d8011002604f413a8307064d0bde1859564856f01c40108045026a011c1d09564826b011415b807107fa04d20fcc32304e504d630087b303f2197c2ad8047061619f409a867b060d0ade03880212ac90a9ea9282b32a4502d617b87868043011436f80b7008a554402286df008a180c02282a700e251140128365043e114caaf80b1016a4e6c08480210196008a153c0250012011213fc7a506cd09ee229955f0fa509163b78884835f06bc4f982a9179506be15b82ab13950526138827300263b0a08fc9c90489047687c82b70556276a022c04505f201c40d7811d259233bc605811f060a4ac40a4827b14ca0bec26b90cd113e0b3c2b24149860a4ac4677802525920d642be93d11792181c117855f002a09ec16b85651319047e0d782f9004a117c08ec071035e011417c8371023a1ea40a3811f060a096c1208149029627b213dcf97056e0aac4bf423f965649c20a4c0250c0a17f43a08a730d05047e03881af028e011408f814904b627b49d98edd118d0526123811f008605220a3c23f06b9047e08e8757004904760d7807105f209ec182827f004a0d9402288e3007e4ecca6d81470aa6007408e811f04ea1214196427b85f20a9c958827b0086091c0a4c14b02910d767cb8139285509ee17c82a712464ac42be93d11792010c123860718fa06bc17c8923008a09ec17d8975211e3d242319018854f01c40d7804505f20d7418582a71332299441688d504f6251c4f684c318510d7603881af18162664532882d10522352153caf1026909fe17c8305008a307c2be93d11792181c575827f0f5e127a13fc071181631f4496823f21f21a4c4a1424593ce0aa45df423f856e0aac83b413584b615f409a41af85f20dc410f8071008a1fb401281af06b2058c964810508a2111ca44823f060a23a427086a3179a1a3c153423f85f252240388045004a06bc1ac92c9020a10c435a41af808a041422881af05f2335c0228105086201c463687a91332299411f82ab17d61fcc5f4423f99422a6c4148ca2835f0114082845105f210c40389489133229940d78ca118c22a6a0d7c2ab14d62ee49fc8be882d705ac0d7900882d709f4145910082930114038899906ba04e40a48a9a808b00940e782f9008a54cc11f83ff02d5) (ReplayFast.packedGroup 6 0x1e44576492d841e2792492c58d0d15080637686e10402132c73e491d80120d14990491b888e11e2480c61113a51c8e004912485af049416b44278c3e109a2abca931516240218ec31d19010d3e2af8722863b057462442f58866155a121c2f5063a037a0e3c24317462dd41a78ad2837f071c0df80de9143228489348e98f3e326a471c00509fd2356319903c918f40b489d82df220d173e81a82e122b9049609285ce914318cc89447698f5a1da244fc57b0b061ce4303489d8c6a47921cdd03b22d20b7c8894129825204941cd82d2913740ac89582df22092236a6f90328d6b1ad486a48858f461c0a43dca9302722c52433c5810e0d20b640784ca879f0f3c549482b951640e240bcfcd229227c486c46e98dd200c40178f9e901317344044541803e1502409c69d04011d363a689bc8fe72c249e08ae08fe31d8c9ce47d3967e0ed23dec00917191e6e00484a084f3062457782788f1b478c843849324011e2e7d98b8a8f0f016478347018ef21dbc380474d973a10e45cf47499cae2282190c32108151d06895902b0926446a396cf2516311c9e88d902b0912448a266cb271646133452147238aaa181a38dd125224e1b4c89546ff9c9e0a92374cfcd005a40ba371d1212132447486a8089223d040e86a856b02051b7e2668d7286970d2c72046dd8f1e24d2363c00915711b1600490dc893f105c24f46c180122b3235ac02f0e591a860048ab08d3f00246ed42c180120b0215ec00905790346105926c80bf034402f4683886e4d9213bc31b0aaa154c4158276884300ac210468186aa339a33ec5cd1a4d194e1b6896c830f08a40c3464f8696355231fc20b196918be1428816803f002400f4619a39a46ec24990608bff1e342ff461782c20bfa2ffd4a718a916f687f8f952402479c8658a2322c9152e2de854b236117b626189e28b9f04a406f45bf9d8223440e045bda3223f948d8919d0ade00bc2f888d11d8116ee14988128b6b2c6464f8a991836249461c42f380ea1aa471b812b09810b662ff87a51c9a1c6445242c98b820bcc16c82c90ac90b663d28d0b05b10bce3d2865f0b6a196a16cd49705b22fb41798c5e859308c402b87a50bfe17e41648d048b6b18645bb45a394a62e2c5c7859787662d4a2c2c0ff01ee037a2b2d3d704b512d65b884b508c115763a481888ab7156c52e449f893e25145c0455b94a2298c9d78a3687bf0d241ef454d94a62e3c5a98a01171514fe5c5871316e114961b386e306c514861b3911889bf2e145648b8a896b0d1c567449f86920d1c56d448599fa4a4a1bec79b06f90ed652983b5171511965d2836688c72dc44e88b8a88c32dc47c38b8a83df07bc04c816088bf00bc31f83a688b311ec4844453818e2c02226d2910ac60b341b1440f8d8a168a1cdc37301bd0b9e5e18e2a857f52bc38142b58aa2156c34f42b397824af2154c4d72a6d02262e88089081e394467242738bbe09ca153c86715690a2e7e49129051a446213dc87b001226947df41af98222a24545954c823f06bc13d827f023d06be08f80fb04ae318a08fc6df27ae047c36f416ba1b23f34142914882cf15ac2b39148828f002491f411f84ae554208ec5850b1a162c1e2909e8127002451040718012009686a9129050a3f2200bc0f900e100260b380170496095400482a1053e1dcc0f49289023d00260b3811d004a4f4400b8255012600244e68371006633bc17381471259059e0128009023a024c4c791b4823f024c08f413d8bae4942049c01704aa005c08e8573004a06bc1b892b10436193c04985fb0c92170427485b70ac622943a0839b02d60d92049c017035e4ac42e089e901260b9c49c4093823a005c32481af001215cc2ec802506e204f4145868101262f5c292839b08ca0d6c0b38359177a0b9c328825909d21a3c49981ac827b06bc1458d2f002e04740f492630b2e079c2b985d90ac6005c9318597046206bc5de837105ce0474324864f0ca200242d285c11162116409e852109d21a3c49989871422277c6e88a0c85170474a21811d002e004c2b9822e83ab0564a6c9476835f04749e88043035d04f61bb86490c9e19442b98bc501b2502c09e87f0835f005c2db844d06ee0474324864f0ae60954125853f240e09bc2b184cb09ea1b0400485ec835b16d4506411d83aa06b4004811d061646d208ec28b035e4ac41538043002e0754004811d0496521c0f4829f103a06b422b8e95002e0754379811d0496207400481ad08ae16fca4381e9054a393c3bd8781053e33bc012831b06b6266c34342a78012005c0ea85bf035a0a2c9d98257140e2352145c017054e075210ec40b0a0248520eac01704aa011c08e81ad0012005c012857904ae092c9d982a503d206bc45892890f520be44ce89ec835f06b408fc0092369047600b8257023e06b400489cd023a005c2df830b19de4ecc145411f857e047600b8255035a00240ea8c0b139a005c012857904964ecc15492c906b204740a481af0d260e7c350811f059e0872154c0090517051c4f641d5802e095400b824b05f106b600b8257035a07543d8854c83ab005c12a81ad03aa005c1258ad083ab005c12a82a9035a005c2e0804709d2075436493f683ab005c2e082a909d2126415a81ad052216dc004824b24c6207413181d518ae466c1458fe08553005c12a82b5002e)))) (q (q (ReplayFast.packedGroup 6 0x9ec25a419980861fb42608811035e144c326849f033234242da41af820a010c2188f15023e1cac569931915de052448c81ae8aaf205c375830929121b342618105008610c43f68247023e0cbc22884e306ce0d8438f80fd003e249425589d918b6178c2ab8c58924b13044088ac114aa0e6c81789251e79178e7c3879f18462ab46918b26835f041421880db0cc206bc3748569158229942f189f5143906be08f863705c606ba40bcf39020915a62b4881695a71dcc3bd875895a31d4457e4acdaaa630bc0b148fd91fa2ba23d3c7a70eb11a9e3838c8b0d4d2b2664088f718912b160048b84921f1d3c4874ac3a652054a560ca87028619863308c8095732f3489d4a29801228a451bca3716ea0d1c5694ab193b20c724e8cc5113a2326a557cc9f13a23152543cb1913a22c1a52dc5e30ad315a48f5856d23d115a62b3856923d9227644e91e292330c54088891906821c4a474cf5d2136012c8968f5d0fa244da44fc7a111d1200e3bc8a5b159d1de61a288028a73328458d8539193512e63bc876f113d0c1e183836081ab12e406a49ff89722a1c10689fe954f45ac550d11505be40f24c7c205131d2a1e25c80d5151914c63c9853094ff0d3c6b54a798b1a4bf24c5d1411316456253bc239103929ce53989c492932524a954a73801250045d84a6796d22eb2532cf9f1fae0b7c7e3464d86ce127c54590651e82404c2c6864c81ab085406a4a55a156403c16f909694933d7c0748fcc94872d5c5d08ba3073e2d9a51bcb751f0e2e7251accaf1479262e247903489ff3e447ff80e722b90ad615a94d709fd25be0738fa68cbb25bc715462395422abc21b898a8bbb002432e41bb8c4606ea214c35b187d0a762ee829c878701641e140b586e610a2057c7710169016e057805a945f01d468b49a781ea269a2ccc5750b310a3e004828e8c1b00ac466460b8c1618344024a1f943e298a511c38b07121dcca4d4a2186a20ccc19c8afa943f2ed45b08a01175d281e2eb8e7293e715f476649f193e20d441a38b7a93e32b541a28b0c85ff07bc17f429d853a554a2aec7710ab925be017896e92d325a48d147cd8f9a0caa4f6c0bf0ca5279e88c912b05ba44124f1d11922560b8481549df824a0b424edc61f24a1273687090ab229e02248aa49cb9ea23eec07490da8da744dc369913a8ac3158462449c98b1a26fe2b58d14937b04e4a338a48881f216c369840e897712ec0e8490f870e1eda085d4ef269a243c5ef8551021526c695b8f5e8e8b03bc0758f348ca328b47a845c18ca2170228fc7390e8a147a4d5c9b1135626f417082df22e926f682182dd20c526c659a9134935b1e6436c49aba00e3e5407385bc934b315465182af17d526760a58c40933318f4507482d80161082352c82d0d4926369fa927129dd25d680f905b20ca3d0451190128aaf3e1c2ab494598620cec585490fa69a2f7c4878af3053d250e8a0915b1ec624948514939a26e3d7489689252135173e2e791328f971f2c70d4911979a16f2330cf87189105865e69164829b24440a6816102420c0a2ffc37106e617fa207d23d0cc10efe6518c9f086631ea0e1c3bf1b11034e0698d5a83770efc20740df838606ec06f46e3956a1b8c93849118026532a428c4ab1289203e428892c8f0b284c651843718f5190627a931a885f19044f243e787ce10ba371c68525464782320d35d0c8111de23b880f1289166e169880f0b3515763bc87810f0a1572094c12905a917c621c8c808b2726642f844ff8b2613fa35dcb19086a2c4a32ec2151d45194665680eb01de3cca0e9c00903a517067e5913301d23d722dbc0151f550f661ec840a8043554c0104287a5023f920fcc25b0b6e07e414386490ca21ec4293811f0c563ae432e859d1372002470384cb0b3a170232ec409050d170688d912122563f242b882e6850f17040fc87b10c56113c35d865d24ce011c10e911b050e44a235dc1f90f6249a40fc850d023e244422787b10fea0f4c32e8091261a011c37141f983f2096a33ec6bb1271193682d868b20c907e62e081f88a9700242a545a3931a0eb22cfcf9f01d240d22a5d03d20360a147cf428b801226e20fcc25b03f219449ec859d12ea047c2a589b883f307e412d42879eb63f2433e90d483f307e44ba828708620a2c197846112ea152e00484eb22490a2e17c828b050e10c44ba862b0a9613a455485a28a970a2c7ba91251fca039c1f2854a850f0be42d2811f0b3a0a1c004911b1eb6426489482a9809613ca143c9c512fa270415486ad0d5e26fc55489b283f3096c4ba8943133a13a4554864d08621ecc94481e924c621c41b882f90b461264004807103f20a1c88d8f5b213244a488e859f1a5126763d9928903d2498c7ba91250012047c315899b1fca039c2a589b1012e2f624cdc1b925b5250e4ba84eb12851dd63ba8c4e93334a741d441ef83ee07ba4cac2dd05c241024b2c3a912ca23324c7c2071321263694e831892eb096c2e089e892db131c0dc494589ea11da4a1d1251eea42c402591912362338c8d143cf9412320421a8c6e807300e41e743d987b2144a49ec50d06cd24d62f58c8686032f7c180428b80120a2a2ced2eb132a448223ac935209212448cb43c18916158a180caa9078211d42ce830092731af41e34935891a123c82c44d990be1b4c26c49338bd6) (ReplayFast.packedGroup 6 0x17fc50284050bc607ac21193b706ee0dc47408e75090e158470541f38bc628140e593b70efe1ddc0f983f308121d644eb45e38136101467885e288471e243bb8dc90f121ddc21181f88bc737140f98371039211922efd2571c35147e2bd83110a3d173e2b98af10b9e170a196c7890ee61e04324832c8bb71ec49a3441192b610440e845cf8df21b9c19645bd921232122dac04303f1166e61b8b8514122f8c12f8009139513ce02580db09e516663a98afc8b2715ec5758b990dca2bf22b4c04d17f9129e44b81e31d6e129a2adc6bf1109155e2ab917284e303a413845578aae445c1298f6f29a63f6c07380091c8a13944dc45578ab645fc12a917d04a63dbc01585568ab7010c8bb455789f2445a29bc56f0b2513e631a8567001218342a1859289e3002479b44ef823e2e32272c253055d0f062ba86f307824d22267c03f296113060408df511a24eaa25ac9950fd2416224ed00309ae483a1e0c7470e76132c1e041f984aa07e224ad1291f921ad488d446d8dee50ea1e6d4cd11a2350a061c1150052162c43288890c162014731846d079a030c20a43118f4a15d439c85f90c92259c1e042c98462015c409418d86160b220bdc311259904663cb86ad099e184405f820d06de056c28d895d1bd6213c429884b0fd622540f188b702f6520404284f102320c44033806903190c5664d815d18a10b4e1b894890d460c52168c2d105a6007436542fd85fa19ec2b141f98496095c0fc44778de6166222ccb8d137210e45c5445598de10dc50442e385c63d9a1cfc3850a6d0e3e6418c4918de0ae4504434193522c72199c4b309d10c9650e914885c705c481d42af80424f44139c2e3020a0ccc157851105c6086452c83150612522401084511e2a3aec0648455186609ec19284df16de09ca199c021039a0aba18fcc7527722f9218ac25506290c762778c70862b0b8c01080db020a1144123803f09d627a4021814b04323aec52c822f0aa6554c2de851117990b8e05b82af8296008213ac5df04e9008612a8020853b2bc455987cc8513047ca2684d7072109ce5c58d0916e109c631987da82230024088412f971e2d4c5b88f6d14a5044608f8b53171e2e2c5298289171900860a394d3004102d62998a14804300840a3803d048e036c088821f290e4b3c963838f0ee62bbc021822f0aa6153c27580b4822309c40108147007a091c0888043045e154c05b811f093e04bc14e86190a9e48345778c8f003e40b2088c2710042051c01e824715a62bbc021822f0aa6153c28580e326122b4c05b8aef023e0fcc40d829d02220ccc510831516e609cc21985ce853b047c06d812f0c3248346478975205909ce1a08906825f036c04488e881fb2e445a9839f16c9022608f8272804303f40a383ff028e477494792db023e038c10f875b19d213e401e81091cae073c2a98021070e0c14a4383f30aa236b412380db011220d405ac9e9122102261b2829d0a020abc004808913b204bc18f8189016a12c42ed408990a22f348a790ab22aa4384044915c855f130c5c88a53159e2e3c1898b52853b144c27284730e4909e62578aca81fb1d3c0a381cf0e5636b413880fd106a09e450a8b15152626c409c8f3d207640fc476903884f3047c00484df10de2e3207ec271028e4b6c2a98dad048e142c28380fd043e521c27540fd8986038c3a181cf07e6047c27184eb09321b3407e801f1562250c18e86850956119452a88eb0a9e0e44148814118ae40c2138c3ff028d06be182854c8333002408f92e0805b009c0168f3c82d700242a64147820a0ff478a8199142e1fb410c8ce914b204140218431048e047c0b592c90c2633bc18283870292166c40b814708a206ba0a3c0090a96024c0a38a15152605c416f9110835f036c157416b820a11440b58f150332285c197821914b204140218431023e06bc00484df04e105ae78a8199142e0cbc75d80c9043229643f6849d020a010c12385331bae1b3437586fd02d60a7413c416b9e2a1fb4674810508620b8c24a86c5028e0474345816a85c7130c08f827180120b8c5b841af942a2b220ccc10507fa06bc0cc80430fda3c541238271043e521c18287cf259e4b1c1c781010ede1164aa98cf91599116608284311e2a036c13d832b055f287c2508a430d2e16f2138c1af0332010c123811f01b609c43808db3156e2bbc24f899d0ac223a2138c1af0332010c123811f01b609c424f899d11d209ce004801f16ea2e7c57782af168909c6082845115a62bbc1868105008610c478a811f088e141c4f4827102924c64342890914522b22138c9ab04f61b8c2508459146d06be0cc8247035e36cc5779489065e041402183670f4624ac35e8451020a10c408f84470a0e11dc48480390cc106be08283fd020a11440cc8043048e06bc182838713d204142188271179a1534004916484e3087c08080cb01923c543f68ce90f9e041421880db0e560d6c3a18271000216f469d854d0012051c50a86e9129215a20d7c30d0fda0d9c4f4832f020a010c218811f121e111c28381af060625cc342801f156106be4f4811f0f021b245778477121219820ccc10507fa205c3758309048e155c082845109c6111ca4486cd0986010c218819912e206bc326849f1a1224e40048a370ab62b544128bae835f04142188f1515a62adc98c8aef04e6)) (q (ReplayFast.packedGroup 6 0x38e02b809b1902156c08f80e30eb627ec5c2850719d231fc10f81850d8e31222adcc8114120f3c21c8c830c061e94933445f87fa2c547b4845f089e143c6418c870aa317ac5c2445f9ed22c542188c8107ee0ffc1f285111ebe41b47978f61190e0e94040885908be493410a83d526c64e9a2a7c1671d49131633c896a86e70a34921430780ae15cc37686e10b72160c62f82aa85170a2c021905a851715447a08249205a15447a090130ab64194145905d006e016426280768517163414590670c6a0024183837305220a4c461901f2536070482f85e10a9e16b47d1455b8aa2095c7a045518516419c2a8902c898b40b400f80090516419c021905b0ade131483080db0ab63d0412b80fb049241947d18aef202618d401785bb0b7e407c04b905e8ab740b4021905b0516419c2a8c42320ca095482344c5823e0a2c833902d06ef002431c8b8c851740b41fe90610516047c204835d06ed0a2e2048fa307fa418481680eb0515099e004826686ef13c48324307a4660dca165c36906de2f4a0e4c0570b2504b62c685de81eb015c07a9533055e015ca998121007a395c06480cb019a07dc0f481f1023e4f646d692db06ee1544262812d060e015c977877125124bb2090c05701ea04849db82ae82434edc16581e902420e2406681d28243015c066800f007a395c09080cb03ee07c49d981c906ee15442328cd525dd0b2e01e8e5702424edc36289e68193033406481f1001200f472b8657048e092c34595330d6e36b4007812d039225342328cd50c2d04b6364889b025a0b2c6ff855b09ce1c6c2de455ba912156c1b146c9819e477c9488307859602dc18346c58392052a35bc05703d207c4262855125b51a2e32b80090d16091c88c468b8cae091c066800f001244a414190d48caf00f4980837781ea4b6c2bc837580ae139412d43718102172c93e42898cae32fa0f5c28912ee28d202bc0430d8a381c12986c500ae0ddc2c681eb06ea0dc468094bd0d150dde1bb837103a61adc71046c586ee0dc40e946b784aa381a21fc0db05ce10fc293840d0005162602383a08ad3039c35b85890ad116ae2a185aa8d6f01342c794148b0f161c2e387c289ff13fc07480ef1fad01b66d788630faa2164915858d00963a1470d89bf292a27b403646758ad630b2238c11f137110ce31c8536884340b4141901a876b10cc801429786aa2b3a0f9c2110bd60bd20d3c4a10d7a0ed20d1c611052d043e09c834705d502d64ec80b513d5012603f856f0cea0e4c2e681a70346009c669853711ca10843c8885901ba491c6d586110c8a23740f1810f009211c200bc1f3002d1ad62da886a80b7086402d41c18ade07021b9c56b1acd01161b98044873307cc1cc465f86f2074a06ac9ff0a4e035229ec20b131d11060a089bc863f159c4b240af8f0202ba0cbc219032d08062ba820083a7074c08f92f0863b16d432f417582ea039c6e943018422134c936428f8f2e1e446524289840a081c1048984833702841474173a7ae534c22040b1a422158c12082d4803b01d4980400384a6010c0b9811f072210c412b806500061b3435e8b5f00ea2754058801d097e130c5198009224e446c18e911d0ad6213ca5b87eb118a05e44308c04803b01cc0cd400382e6000c1808da6800713ac08f801d13aa28cc0048aab117a01d4039817300061ad43624003823e0e44107836907064494427884b1076000a00ec43102e601d40398edb0a7a1dc40cd801d09d61f020cdc3c50aa21fba001d2a7023e2aac1c8800309420a245ed8be5063e184460d825f04ba1abc9c28c39116e0b0c0cd8ea6816302c4101453d8fae1d220b9c11f02e61adc3964173823e14f44ea806502e628ca18ec92d2356326a0b9c391063a056c00481728d6f10c408f8d750722019418e853d13aa00e4107936f0fd6213ca2a889f041e0e0c28889a48a7b5224347811f15560e44032831d0d6e1b2496489fb179a14f493594648d93047ca448aab063a0e4435b80650e5a081448584f104a61b220b9c20f068e27f40b946c989d21a3c89246c58932094c148911d18ae092484c46b5819a01cc1248cde89df2a644a7898683f3201c12d414789de051c848903f0d92423c0fc86c4828f534c82c86b51e9240fc0048db91f5a039c12a8147137119de2b586ca83f31b240fc84ef8d6a3d220fcd03f0cee3eb40fc80ef0dc507e684786771f5a101c8488635001213bc0fc8a0e8dc70fec8404677a11e026c073867721220fe403281f9210204144cc46778c6a159c07380270136002403281f90b7e41e41f18105141d07e631586b51e9219dc848903f001207e47d6802701ce1b24847865b0ace108c83983e30b7e41e2365c82d1d491b2612a9058890b15bc24241f9880a19dc84881f920f2172c81f80090d6a3d243159073005614da362c42320e507e633b81f907d2196a0fcc3ef03f119de81f80090d6a3d2408f867723f2420233bc67708023eb233bc6b51e92047c33b46b584a6416233bd03f00123ff232ac04d29f252ea326c7b11ac1192607491708c33006c6c5460da5222cb4554460b8af6018c2d083c709620f14a7886ef0b06158c33b867b114a189c32a45ffa15a052c2878d2481fb03f45c745f9839616dc93a45e390b23a5c42d44f98ade1e0a211c02b09f107ce20481cb0bc607cc9db877f0f4e) (q (ReplayFast.packedGroup 6 0x35a47008e290ae2124c128cc01250a37da0e0c5451819064e26c8da281c7038c79383fd1be1038e71681931be2070477384190bca147428b80e31a621e1c12b8f2118ea18d40598c7681c737c40c981c11dce0f8c75780e31b06039c1548a1b1bb9038e0e080e31dcd07066f885cb1c5a00240e08eaf07f6360c26d808110ee49343ef88c903fa1a7c69882571e410706716800909b60704926863510b23c8469482571a61070626d92310381064e76581931a62095c0c98d3104a2219445f829b1bba163c7908e251c590a6e0c982491a61094628d87bf181a37741288f208327147428d804d0772219442c8d290536360c0c98df08537147428d804d0772219442c886910e637c401383d51dce4af414d429f8a3a146c1ce429b87c63aba0fdc2910cbd064e1fd8eae827f0ea494284da81c70fa46f840c996da04fc4b140b38f621962044c0470639017e0048c2680b70324084403b85862ad200ec03b17c6016c562801d0d1203341bc811f19062a4c5c2892d109e213441d88e100be30640ac8bf301120c3437a86f7068a02cc118823d05e21d843988c87168e1a7472782c88167033406d8aef0c4a1884a99804318be1fb429288e88113007402f8c19023e320c549892d109e23bc41d879f0d120224642947727ca1b5a044c0cd023e320c549892d109e20ec00e805f183205645f98b8501661894310808918be110488c40b3823e320c5778173047a44a4164893481132e1464187730c4a188415b8c5f126a44a202fc11f19062a4c4968853115e29dc11c8c6f15de1e04312862100be0c246b282fc80bf2a4c08f8c830d46321428583b51901016e5f1803b0166064c02d8ac5020a017c40e800309ca448202fc2490209016e01d8be301122b1402d805f0166064c15780e3023e27ec89040e386f21c5c06d817324aa0fbc206809b06f644847ad91292236214c54a87f9162a32045c288f901c617ac3f28c98811300ec5f181930166017c066837900e601d407c81f50492207457780892326000c48b915d036b443416f9034832702cc02f83790df6092437d80cd18862bbca569193036a269a059c45100b613941bc84310cc2130c4f4870703f60c9a02fc05f06f202cc28883628167017c10c80cd006a02cc577829f0c421042059c219019a00d402f805b047216e46ba80b3055e1f9a059c219031e03ec25d405f819a08cc1248219019a2bbc14f87810ee61dec13680b30636017c12b807300ea1aa41d3812b0d0e1bfc272870309ce25b2059c0cd053e09b4577877b0326086419481250d52017e75d82af01663594117405b865e016c14d844080b70de450c82d3065e017c02d8441868a0d245d1405b8432033402d8a911d76049435442d3868e0d14567429b95de05cc569403b97c6312410f80cd006a522414d4035885600d401d81008537312454985cf0c2e0a6c1298edb0ee60924577429b85a6087c9468431019a04041f081e111624ac422083590535185e65b92c706b6033410f82530202091ca5645cf8b9e2b1428589e90bbf13ac81c45cf8d4612a65e68146828b00242f58a4e818708440ad86ad0f2e4cf425493911156229c02688ef10f2056c3568211095205143cb946512961b7c9c886670b5200a4061907c8b7f4ba45294317a2de0c5c0c18b2480af015c9da45bd80ae173a139c05704e5147e02b851e89cb015c27243c180ae0f02188c0570621008602b8020855f015c157447780ae11da121c057048516ee02b86a484f3015c13c45b980ae277a2d9c0570d8512ee02b84ba8b5f015c32040df80ae037a16bc05705ad080602b8200824b015c09241bf80ae06fa155c0570555065e02b81968973015c25c454180ae150215bc057056d0b6602b82d885e7015c179458580ae16122d1c05712e502be02b80ae8067015c019400180ae00022c9c0570dc90f0e02b83c28b07015c2d9455b80ae16ba2a8c0570b0510ae02b842a8a47015c291416380ae058a046c057011913d602b84f48997015c265448b80ae33a222fc057091504ae02b812a80a7015c02942ad80ae0ab21d3c0571c7507fe02b81fe83eb015c0fa41ed80ae07b20c4c05703110d0e0048b4113720ac45c6418b9412320c61b8c7f03162f8a17dc2db05ba051a0a9c6af05f649ac0a942fb840a4c4213fd0c108ad05d63d9831c81a304e41aa817501a203ac17d40e186863da413f80e086870d0c08f8a0908be3d8c2fd8b850812100c1f88f2f1ebe3d8405083a7162a2164286924d19020f3c21a863b0ca10d0e22f8f63190610247978105141210e4640850d162a02845c2427f88be164c6438f690aa2117c13f865a81c3117c0828a090bca3d8c0708c810ab60f3c21c8c8324ce1eac3518bcd1ed5038622f8f63152617944ac850b0a0214346438c7f162a1c3c1a18f2f020a2824070809d00863cbc0c282051a0633fc7af906d08160f2c46d88a30ffa05540ab8e308687143458a850118fe2a4c2858c8701360d0c62492cf2a8604e479e445f8b46117c1fe81a11ed216e41fb83ff07ca144c7af8f2f1ec213b41d380810b96280a2dcc3fd1ed2168c643844f0aa3154464145a38a1632042d183ff1e5d168e1fe8f6908be1cac21883f707ca141c7af8f6118fe00bc2e5818519a6168c549828d0f3a04e466745939ec6164c58a850f016e156a2c9cf630a16) (ReplayFast.packedGroup 6 0xf0623d8aa9102107fe5c280a11411053e01f8ba70a22053a01ac14b043200d20fcc5b5023e07fc0fc43b995f21182027c04f13650e7622789e886f72f3460c8c37058a155a1b9c59f01de25ba1a5ca53171e2d4c9b98b8a866b1ec4227808886531ec418e43278de616442bf899f07810bf634e869b1c9e08b2178c139068e0a2a166d2db04f50b26ab5903885771aec4d140e3a44a2d2a036c0e300d901260718048856f038c253429f81c6194a14dc0e3111d09fe07188b883c7038c0f1427381c61f2212cc0e30ed9094607188ba840b038c45b41ff80b2096a0efc57d192d076e3d281d98c3a0c720e5c63300560c7a0e0c58d0bc506c626187d3094106660828107019e000a0c9c0b7169a000c082417989861c1c4f4404f857625f2010c00900420664102813b009e270419a84d30a56076c454929703620c141a389b6809f0084182811f033204ec1028021003e00241848903094218dc295867f115622a45be81930fd64a5c3ff809b02f2019478a81a102760cbc0e0801f0012127c33f844b16c64c6438f8173059a08b402782728383002466b92c702961a8c78f814683330084004897d060a007c4818198804300240e582050276008419a84d303b6056429589b311524a5c0d8832f128e19fc5b092c716a1008600489c116b6002408f8bab0276068400f814b03822eb418589f10516094c1b3836100421c7c2c941cb801229740048a4d001225f408f8a5f0f3a39ac45588b311de215449d8a510616128453086af261d064e0c98b7b06160c145d68b5b03831e5c4ab41938f3a243419a413f803e05d2093c801023e28ca07cc34b03ba193a071c0f92a66038a090cd3d0aea2e54090856281f304fc0c9850101f2064c093851d0a320a7a07cc0f90326049c28e85190886143459040f98326049c07187650a3a14640ef81d90ebe03e43aa84430d0232ca07cc127032614cc0e081cb01f207fc6d28c01249a0ff442c8abf1b6907fe0e580f90356123c73c41938a32145c64988870326145c64085070eca077c0ec875f0a2e1a0464f41f5888e31d20e0c1c10a12052a0e0c3eb024e110c228844f04fd04fe1f28127824e04fc6d44127839607fc707856f03ea37f407c8519024e37b4247825105fa3802093c1ff1c1e049c71181c11bde038c0fa8dfd039619e41d184ab2a32102a0e0c0f9039600bc0e0412781c607d46fe80f9039607fc707856f0cf200bc2ba8127091e37b437994d70e561cec3a3875508be373c2b181ab051a0f342608df30bc23802093c0e30aea07d46fe80f9039607fc707856f0cf2147428c82511c0211f4a8c8127255e0f6c30f855d0ac60f042ca84be83ff038c0fa8dfd0cf207fc711951b0dea38520ffc1cb0ad603e41f88c651c0107d607c81cb091211a444587c510e6217c6e58e0f18020fc470041cb84b2147428c81cb0886140463941cb910e145c021813f1b3e067658c81431901064e28c85171632140458b413fa76e038a07cc0e301f24edc69b40f99ad203e41fb8d5681f303e46b480e3091200c42478d6d1ae219e4299813f1aee15d423b86f30e761d1c270845f095a160a09fcd690ad60ff41f28d7d027e358a090c5d503fd03e607c8d57006235a41f28d6307fa04846be40f987ee35a2071c0f907ee038a090d53909b5038e07c8193056e038c1ff83e51afa355c6b185cb09b621d492687c510b223249398d37033a119c090419d83260adc6be80e3090e04866b681231b223544178924281f3064c0718d6901f204846fe819d1c52124c5028da8833b064c2028d688243121c09040f9832635a407c8121880a38a207cc1931ad20adc70780e301f2347c015856d02420eaa07cc1931ad2038c15b8e0f01f236a4939812190b2493426d83f31c0103e60c98d69007a072c2fc812101f207d20c9c19301c60adc70782c904b206746fe809b0a320e8c249829b05fb13ec63f42c98326038c15b8e0f033a37f42b6851d1b520b246e7828d0e5e37ec7008a9705ba385a164c1231b2106760ce8259808638a20cec02f0aed064e0ce81930a3a146412c8501053f110c65442598a3a146428b8cab198211142838cc7199617ac5ce419d833a064c0718259053e0b241fb812305fa0f9474642fd8a3a172c1ea924d119236441b98e6c85930a7c164849107ee367a164c3f71d390a7e2b6848d07ca31aa12cc3f704b200bc24685771e01096674e84831d31067607181930ada010c12c819d0a3a0f947468dfb001238420cec25901c6064c2b6851d005e15dc249819d07ca0a7c6d28dfb0012363a0cec533033a0b24288851d0a32145c1f284470a0e3b545128b31014237ea164c5330a2e327a14fc25929ba12bc29984eb053e052a0cec51d0a32145c0ce8cb8853f14cc28b80df053e107c16487a3193d0a7e28e85190a2e142465842598d2e038a0c9c2b703260fdc7544193856e038c2b8802f05fa3c4c24682511dca064c1938ec683270adc07181931e3a12346d1885910ca0a7c69682591cc90c9e28e841918dd0bf601780e30ae20adc28c851718ca10ec7728f090a6613ec64941c183824af20c9c48d03250b2627a85af263e12b427e8188856f100c15b83fd1c510ade16480e30ae2319415b840927a234da178c0091a890b2615b83f127a236920c9c51b0a2e064a15bc0e308120fc420183fd0537))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c0ac879f26860072097c50b004304bc01a8021003e2bbc1188903022104be010801f15de08c448181111a1e0084004801f12062bbc11d8231103203340b9811f04ae01d41298b8d16e22e44097811123a60cbc19b849f044203ec5b2851504da07b201ac14f256100860048a53019a00d401041ed83da0e64354810080430a4400e801f15de08ec066817300120dc47c28acf0276093c6878009159e04eca448021070d093e127804c8043036c83f802100990e1e08f8bab16fa2ecc26993ae86e3522408f800904ae01d41298b8d16e2485c02691d3027603fc07d8acf0a2a0cbc5fc878a8643002400f890316a50bde2da864c833f1e540cf8d5c85b7053c0f042cdaa6613920a7c253060a0c2c272814f0b0254cc11781051e2a1f3c00980150862114490982db18660b342a642db84a61394a998105088e16043e7830b023e0e1c2dd41b58306500a0b2c99f2691053e157830b023e07242cc92c680a3329464e8b1d1bb23282020c04305ee01040a7898b06410106020805105ee053c582832080a30b6c02881b48247009c2b3837080a30bdc0a7915907460144240812322ad053e0b284cf224240d40b282f704aa13148ad915d0086450424980508247048c33c814e82cb05948ae915705ee010c8a084870643014416dc32122b505968ab8165276e0ee481a41b5a99245020b2c165206a17fc890416582ca1bcca62867b221a0b6c8908ba92265059617b915b00860146028903502ca5514886416580a240d48a08f631182216c91e88630faa15ac0159121036a45742ff824722b2428c0258a79038201bc366853b02c906d681a82dd2a8644ca028c13100a206d489040519ec644848a088c110c61f5402883af22b2091c76290a280a301448ae43af8b0211b20dad0351ec606d41d78171077a45621d7d1411ec6091ca4a90a280a3230443187d510b22224915802b07260b0c12383ef2146455c11383ed00963a1408a83af08d61f443dc806f017e083402843ef9022091c1768e1b21450ef68ae858108da0ef21f6c7cb11810ef66bd910d05b644ca1dcc48900864502190c25522410c4624c93f485ef094c89042d787ce10b2160ca09190231246ea8c82857b284c4d18a0d13ee2844349863e856f15cc07542b382960134149c3fb10f509c63a8874b04e217f43028d050a1613ac4f4807a850f052c545804c84e31d443ab874b0e7e117c2b980eb2a763ad42a089e2837355ac0a5804c81df127c29040b38fc22d2a03dc07b1eea06e43f7407b93361c8c07791a31fca03a4059807b235d03be07783fd236103be03282870086464405991af04960aa485840b381de10c413885a5224a224c00f8009171a0e8409a80b3077103be8d180ef224909c68928271234603be077800908e213c2138c065224a00241fc919108023f94143867684cf009c2b3827084a319942a342438ab2154c07541fd82960a2a084c0f5021107ee12182d681d716d42e1409b85ee148a047c5b50c3a2b5c3d583fd26750136026904f011e0fdc824408f811e415c02683fd209d023e026904f011e0ffc7d0408fa056026c82a804d209e00241f2904d0b96023a04dc2571e7e092c815901101ce0aa2047c02f0c6a14da035ce511cc50136026904900d610147d0406b809a4124218806b057a40aa035c06b04ae3cfa035c04d2092023c1f6806b20aa10c404d835d205603a482b863908620f6c507408fa09a40ac004808103fa1f643dd806b20aa03a4125901100962ff2035c04d209210c42d281fb20550136026806b20aa18f4815406b80d6415ca6982c100d6415c9eb8f3f1f4203a4218807b86ba26e2035c04d0c7240aa026c06b1e7e013482b83a304ae0924047905480d7013482b902b01de108c15482b720a9013602694d31f41013603d8f3f01d20fbc82a802f013610c48158105009a412c075901d00d6415c15982a9081a3e0480840eb84ce0a4c15b406b8012094430189c2809b01ec79f83ef20aa40ac218809b020a0024074804d00d6415c0758571028e0c8480e82510622270a190c07b1e7e40ac1f790550ad20ade125901084a316d45e440eb81d23a92035c07b1e7e013400480e9005e15bc95e843300d60b9c42c885d0a86219494d94b92a7e17ca03dc3ef20aa00bc04d83a3086236549eb90570ade40ac00480eb090a4074715853705ce0acc9f9885910c621742a185490b8e1724206800b00f621943ef929b1fea0c8405485f3209641441058793077a128c12884a509360ada1f7c40727ae0fbc82b44079e7e03a481580090ced0fbe1f78f3f084640aa1f7cac70bca216c440856b0b4a10fc218902b0cb6101a047d0490c6640442c6808f0b5a3e82047d0110b1a4124319902b1c4a2dac461829105264a6c80e869f011e1712160c00920550af60fd8f3f20aa413c31e82bd0582196c20f83ef080e3e8220fd0570ace413c31e8009209a17bc465923d1dd20924808440781d6283a160d055209e18f400484071f4203ac2388a0e857b415408f84f1209d07ee82a904f03f6196c27841fba0aa413c077863d0012101c1f68fa1209a02040fe87d9104e0af40fd82c08833052c0a344118d2e051a0c9c4310325100e0048a5287f705040a18a3e84832aa4120860c87d71cec3a3818886e70dcc79e43db8b6a196a1e6c2f725cd035e92880d71d25) (ReplayFast.packedGroup 6 0x94c9e894d3052e0e62028c043037a018c0a780510a22028c085805513d22c540ff8fd08217018c0a780510c0a4b6a051c00903da2e345678305280e044421c80aa80a3014403181bd00864f441fe840907e2015428480a30c2627a400482d91fa249545048c811906062c1408be280a3018c0e483fd27a206f403180a3001201040a7825329a601441b981ac80a313bc00481ad00a204e40ae83411a31028e0a7845900820c142004063a7ae018c3d987a9014615f40de8af10c0e0adc085859907fa1024082825f060e04ec06c83428217028c03187a90f662bc415b825b0afa181c2eb8ab3069e1dcc0de82db07120ab40f281e9053a0f9c085823f27e906be5ee81ae81471ebc031d28903d23b6c2be81bd00c6028c15a85d30bf615441f3957b0cf9018e94481e91db60e2c2be81bd066615642af85d30bf6090c2a88307192e0f9c12d8063078e12dc4c6433387fa0e2c2be81bd066604fc4f4912486671d5c30343078bae174c2fd824324a2166409d42b5a51207a476d857d037a028c2ac855f0bae174c2fd8c9724a20d0c16c40a38556059405142ad856e14ec16d8389144604ec0f482d919b20d0a155c7af0815028e3d780a284bf1c1c020871b288d086e2da8e73065a1754156824282770b64a50800912d22e3a02ad3d104be1d5c1fe853b07e20aac02a85fb0d6a180410d87b3027e144c9448a1503ca0ad202ac2ab04be1d5c1fe853b07e20d3c1838b5f0f5e4a2402a81e90666002456784df08b241ec09d8a528667285416c857b13b50c1e3ab83fd15fa28540048b8d001200cc2508cd10c7a1e32155c25f0eae0ff429d814f052e0d3c18592d9142a0024250845919a10a5e09f8a150616531a12fc3fd0a760fc412f814f06160a5c3018601277604fc9de81e5142a0ad4289429786c22b4450a425f84e234d44388afd052d05962ba85b504be059437086ed0555097e2da83070a3d05de34b81411086515a0b4c69702ed058e1048d8082a31ed490f4035806a112c0b183210ee61b3408f8ca3051e053c458817315de1bc46109129046218cc0a8416386421dcc16d86cd088213a408f8ca3051e087c0a7825f02c60ccc0b4891b077e118212fc32f193e0d6475e8b1e82c72fac5c88c3d02c6097c86a415d993e135c22b8a130882112c64f84d702b9115e64f84d708ae2e44004815c88af327c26b845f1946115c03d445f993e135c22f8461060a01ea230c6cd0de1117e218843502ea186c63d4457993e1b3421c83050de1112e0048b908883053c03d44278aa6157c2eb8426887f1ebc5f7443b8c6a1ef2219c451094110b6274807a88473d140738fa8883f12d43f344198afa0aaa205cb790e11101e4789387052910162c284af29b90a06140828d0c85100609a80aa87f3007c56e814c87df0b8481442fb85f6231a1efc2fb05be0a2a1e4d4d3079107ee0fd82d4879316d41ff865a877b00ac1d541b5867606d20f8c43103e106662188198877300ac59e43af80122b3a13cc1f704f10e66082859a872b0e5432a4387850a20221b8c745149109e60f3827886c307b41a143378a160d3a0eec7f1146106ce2ee8dcd03ba06cc4544335829e32da105c357041617ac0a287631979016e02d81048643053c76d430386c614441b042f78fc24b0216cc45729420102150c02103a502ae16c800901560a84a0342d9801229ca150c009009e0ac45258a0116750a5e23a807a84db211c61a9071092247b2127c40b04e2144a100c14b043210aa0f8c4790005057664f815d18a907160c883fb106e55ac63f8b151266321a0adc18925ce0804382405382b62d6200cc019002207140398fb700a5076e88f8a2d21a907461fe807083770e5c09141afaad610620a6c11f001226e45c88b8f14a608340a68b71035e0bdc2f28b5507bd06be004814d14a606bc5c7414d829a002410d8305277a0d6407e41af80122e2c5c88af9168505360048acf171e2e445298829066a2e2a09ac1ed0b6a007c0e88135029a0b6411e81bb03b5053609a81af001205340f68bb5049e07c49de8296849f17940048bad14c20a645d04135801205345d681ed0b6a007c1d08b7f026a12847c34135801216d400f8135176a0e840f8c34916fd07460a6800914f62eb4127830d16fe29dc7c381db06922ed20d7c009029a2eb4197879b1f0e06bc5bf414d8012053452e824f061a29dc0ed8baf16f6515c42688e1109e23bc1a484a112f10536010824f01aa0024136814d11e623d4457885520065154528414d8012093c13681d1029a2b3a0e8c083105229420a6c24f003e0c3411c82a114ee076c004802101aa07b44c181f704da0c0ca9681e903e2053419081d0860722641818a7b0d5626820e8c1d1065e0d8c18d889914f614a20a6c23900122f7425089ad0d5600fc0a6426d8f32093c1868a7703b607b44c181e903e200840048b8114c60f2426b832f093e09b4190cc8d0bf2365a136c0090042271c53181e903e207440988e610d462f7407384eb200d076e0f685b5004223fca8a81da849f0c140b541ed804200240f6830b060a11642a640ab975602ac5d8423b97422e743a68b571402295a0f6c021236904be31a8f46822300244e2897d138627049fc89b28043007c4818aef04620084097811080430c84010812f291200242888acf023e0a445298b8d16e2)) (q (ReplayFast.packedGroup 6 0x10c00280db010644a488d8f5b01de4464015856f0342086405b8363014e04047e4830f10c603341c387df21aa029404b8081223d020e0758451086202ec041800501d60d9c7ae809502e207f205dc44701d60ff40218451000a10c408f80db016e08cc3f680bb019a032c07f8255023a2abc4e881610bd61e445818f692292459c025854e823b114400284c3007227a435e84bf078a1dac15740ff89be118a07dc0b701dd03ae2289489029e3b6c3b8800507fe1fb410f8f15091603ac12d8bdf01f503aea44857908a200140a7832101d61dc42ca92db0fda03ee2f680f789d601ea053cabf11ca3cc204ccc9b09a60c5204ac4510e2e10c408f849f150e2abc4e8809508c6082c350860f03e9025646e88df115e215499e9377189d020e54f8a3f1512020c54c406592020bd45e84045898e01ea01ac23100120d0c11c834a804700042b2402186160c1450f401d817e0ac459c4005800a130c47d8257003a001408e8432803b1394383400591f6139403a80f701fe10ac010845111f6095c3839489003a01cc03a80fb01ee03fc1d887a3006a144c1f28023000a0494517403589c60074039807501f603dc07f818f074e0f9404c402391f60d9c20f40218046111c228801d00ea03ec07f843100ca047c04a800900422e340e98a53171e2d045c58b83196e0e2419080351bc2400c19787710ede2d4c453884110f24f041e5804505fe07bc5b282c30b0a05fca464045803a03ec07b80ff122a011451740958046007404a83e1196e111c22888fb0862095c08f80a70e3613a40a28be7153631dc64d90030766229c0948c1c828b1144011801d01f605140e88b8a828b111c011801d012a0f8422888fb04ae32dc053871b09d210c408e8a5316822e0c1da83b3114e2d4c094d2a70e6a2aa208ec023003a03ec0e840a7823e2e3c6508a9d18f232740f98ca4812b03ec00e8451004610c40e8853e804723ec272401d8086007401182532235008e00e825708a205cc08f800900422e3404a889d042e128200ec023003a025601084510435008e08f801d03ca095c07f80f700ea01cc47d83e502e6296c228802304a61c1c04a81c904d9025603a80f70401008e0108009005e047c06d83ab10c61f7c05380a900f2068401182750256238c28983350ac1007612b88fb08a2007404a916304a605e204ac1e5003a00bc22388fb00e6095c12982490e360474744401d83ca00bc47d817304ae296c11e83ab10b648f442f88d310c61f7c07f80f700ea111c2288431023e036c00e8c8309d6138c748809505221844366948907860bcc6ff8079014e02940d08717047e04a40a285eb06ae077462c423fa29e52dc8b441298d32198c33386690252443a11ec0f700ea23ec11e80950402276204ac0f701fe04ac20280950d5108f607b807511f6080450a421b89d6085ea4481d283cb094c07d8fc904ae03ec0b9811f04a63f9c21d8fe883b3050420841c9801210ec250878c81470c2c051419184aa34d2048c09107a505d62da83268277183c09d413f881a0b6209dc7970c89049e0008270823333bc0a58b15152604e4185804c81af138c03d40d5842a3702009c14b03220132000c0d500260ff4000850d0a22035ca6183f90215035e06a80010a1a13aa06ac01307fa2b7400f813b023e0004286830b01aa16d46d885110bca1424505877515f249143994051847a2072000c0130c060ff400985b5023e18ac2f280430002035c08c8367093e049c18483f9225a44dc7e5802f057a2cf40284127824e1eac18641278b6a18ac18e81d9003e44b489b8fcb005e233459e858b213653bc89741198026000408f85e506160c143d981750112186c020943f0e66049c08c869306a61e3c02a86af09861cda06bc3c90025000600983c900260ca400f8041008616d422487b10bb6149c122862b01ae0c2c96792d7048e15f4117953100220fc4a218001179a273206bc041093e0d9c89691371f9600bc2b58b3d05ce014684d824d0b81004e09f805107fa05cc8da82550afa010c123825327a24b6c0208013201e3cf481d8f9f205e15ac324401382e601448da83fd0afa4b6c02193d10dd2095412982470026130c50a8a0900820dc40f288571ece3dac2078f4a802705cc06b8051236a0ff4020824705b220742be822f0026510c22c92db00864f44374825504a6072410b8371139607941c9822904c23d9c7b58f4b0ad649cc249858d10b230ac4df421793ee247450641e580820dc427f80e90ae20ea47e981c11f6107265e789cf17ce085c5f241c58ef2144457a41ad884e329a028c0d700a105865e7871317c905463698938827f1d440e440d782e6142c0e4804301ae0c2c0b0813f179a4f4428683fb028d04fe06b816106160cdc182813f0296486c0a8837a827f035c0b0830b0a1a140409f40d78a162bc40d685e5061a071410d850d1b660d9c24f899d071e110c1f880d6838b06b418687ad0dd610620dec50d093d06b60de850b15f206b20dec50b127906b68da83090a162ae20b0c50b0c06014618584eb00a104fe0e284a88277192c020404f809e271208cc77d183504464f7871f093d018e36d811880ab018c18583fd00a9042e4f4816080ab014409f804100aa01443018063029e06f412994d3035a27a4695405580a216d402187b300c64d1c9de921f273e) (q (ReplayFast.packedGroup 6 0x16dc048836500f20b5418780eb01ea40bc16f910881eb0e4c1d28859248e493455080f50cd20b7c807901b0b1a151a07acf592216434c84b917107724b7c49994e081d7051c8a58f6b21c242ac2ab80311bf20e4c02582291455036e00c80cf060a00d496d855529a654cc02885f90792073c2db8acf05aa2a9c2f58b1a819f1cac8ee40cb80a200f44ee4019a7b2534c1e4801900122e341ff91d2803301442fc804d25b6154c02194d3079200f4a9991290e82446c01880192562471c0e78091075a2164926813f03b500660e794d3225200f402885f92a66010c3a093d906060c3c00c911b009a44ac7ad82df220a03ac86a85cd14b60ef442d923d10be234c42c924d248e0be411880310726449c1b380b901221cac03c81db063e244c13586310d9e169c1288452803301442fc804d0086446c01894d322524f6489382490032426400b84dd0081014608f80050006029c0b980510e56041416681010086025e0398075224e44a40e58f5a80eb46541bb911a80a3000c002810502e603d4028800315c901ce0049217171901460b98003000a087c084805080cb056435982050cde0bba030c66b0cda081202bc22703750146032800384a6000a00bc6331679000e01a80050082015c00180cf00c2005c12b8005023e1d7402887810ee621b45fb82bf00e5014647d805080e729fc1ec405180ae000c002881b002e07c465d825714e2221402b800307ba0014067875d00c2370c00b948900ea095c08f805127aa4f6c1b3827b06562e344f788fc80c3005c02b803504ae0014020800300c20fcc40d4061aa6621b202bc50d0a164ac424f80258296032a00bc035000a01040b98057002e010c01a8257000a036c030821d2236449c7e480250205018602b850b256200d407d4017819e015c1108005020e015c067840d0442149c021803504ae036c030911b224e005c354856b009a04ac018872704d20eaa02bc057196e010c01a8257000a047c12480410a22449c2b29129012e18cc5c68ca11536326c58d89f903ad015e05380570006033c10f8257021e01cc0028edb0ee6206c0ca812b076e005c03a8043006a092498083f513b2025e88d9127213244a4319867480af01cc0538003006a001404b81111b86080c02b80ee8223033c01a819701dd043e10f92b10331029e00280a6820300142bc92db06b903fe03f856f0092197207ec8fd190503de01a913681d709dc11740cd819a047c2da8089292e49e401b80bb049207e44c080f6819b02242da88fb17d9032e14983670515030e40e82d8817716d404494fe811f196c044c3c9008616d404780350c5600047e4911b005e022205bc3fd014f00d4020408f8b6a023c0008bdf0ac9023e0538249011d029e00085b504b615f49d984450002029c9fa85b50c36180c56b80b725220b3c01a89e2816f53bc1f89254814f0f242be93f50b4208c42da861b0c06047c000832f0bf611149cd844d15ae16744cb408f800216d42b24089a23a449c473911a80a3033400281051886092440e8002808f05540ab87c6806b00d402382db0541011e01a82a1006a047c004814f196e2d7c9588b8d14a62e445c78b8b008e2b3c1ac8b6503260142023c0350012294c0a792b117162d7c5c78cb710522e4201ac047006a46d2023c03503a616d430e827d03a6023c0a64035806a011c2fb832f19de248c0c687b30b6a00241fc8a5317162b3c3608b91086217946e9829903fd020e0418ba6808f00d42da80470b12000443880890b660532044c0350b6a16243d9808908620004958816a806b029c2018035001202ec06180b7259e0d6c1ac8b8f16a62b3c5c88b550625030e05d80a7080600245b280c3075e00244dc8b8f10722d4a061c0090a2203f205dc035124602da053c03511620c1495880a6816f00245c54051a00622a447088ab11de135c19e86931bd218d424e403580a200d429394a100120d0c5298b8f026a22c42cb4051a90e07a40f38cef006a149ca508009003e0d0c5c68a53159e22c4152879d16a62f7c0d8883e806b002400f8343171a294c40e805114ee2d4c05b8459171607b401a879d19de1ebc567883f0986069c0ad40b78012294c1a18a7716a605644dc820d171a248c5c787970d5e25545c240a7a80e326a04ac5a3037e144a041c67919e501960828005800a025421888f700c90016228811f1936020c22880050a22052c0ce804c800b019404a808301d61144002879f0a221c5c1c1884f10661a2454c810f1631001600282ae812f1a3c216406588a201940758c4e80cb03ac54480830a22030c05d80a7012e084404a80830e5603ac1fe843117f622ac4538891254e21e405b80cb065e044419c8351156e08b4585868917ee0bf454584971612019457087f309f24ee2065c0b7018603ac54587ff160d030e08f80eb18a102ee075811f18a203ac95a821108624cf445688d9115620cc05382ed012e025404180eb08a2001406d844718a6254c4a88c470276169405d8161047214440e28375151613da05dc21105ea4cf44538879254e22ac41993b905062e6c55d9045018608da053c0eb0862029c6088a0118a5029e05380b789a603ac62440a7812a020c0758005014e0abc37b8511029620aa053c08301d602962888286812f03ac5b8409581d60a82041c0eb054203ac57c80eb07fa) (ReplayFast.packedGroup 6 0x4ba201fc089024e2bc406c85bd140e0d3c09081110212000c09d84310ae604f40fb82b7065a017425e800100860154127847301a6041401f8a14820b071c082413b828a0446093808901b239cc2ec85bd00aa4bc49a6813a81b30224093834f15e200040018111027e04d45ef93f5029a10fc97880d903bd05365ef80890af6182c5598055269a4bc209fc037024e0444044813f0af62e6425c855b02122acc9a680030002096c69f898c827f051401b800102221c1c02180890006096c6df813f27a2276209fc0130be2029a088c4eb029a02240938af10006098c06c841d084a000402a87b725e204fc2bd8110829b000c000813517be049c1fe857d027b02243038b99027905161fe80408007022400180090212049c1fe81ac800702240808b8d0bca00d403a8b8b021208540018a4f0c222d0209fc001026a53bc000813504824fd209dc035021104d601b825a8007189c06c80028253304c094903a825726c4095916313924292095c2e3137e16347a58171201d04a646a8040824b127c048408b9516251414540038006022a08fc00309dd030e00180c2809f000c02740a38006028a08ec0030c310446001825e821f000c8da410b8006501a084c00305b102ae00180aa820f000c11d410580060b02081c0030c450406001845881f7000c0f540f580061152076c0030a79006e001801a81d7000c3c240db80061fd206bc003106d035600194a0819f000c4c940cd80062622053c0031411025e0018a1280ef000c4c34075800626e2039c00312fd016e001899080a3000c4bd4005930a000e0028003020a0b34021805080b300d488c405182e6029c08f8051049601d401a8003213244a42798f5a80a3014402c811f171a078405380730006001404b805b22320d5c1a68219161d0166053811f00e6228201cc03901ad00de0018253019a00d406782d9081a00dc03b805904ae09248939099223a0eec43288590086446c2b58c052a220132067c0cf008614cc0018253006a446c124803700ee016412b912701da23ec03d91270e3644ac24689be819f095c01b80bb006a010412991270c664f5489440cb8e821252062c08129be06842e5885910ba493494d83d71bea13b451340bb80be004a05cc633002502b61c992a1157d026625082c8811f32940ae8a9e811b00d47ad4083841a2a2202fc0830b6a023c227805f006a13ac351810a8107017c2da80350a22023c227839d02960a4c2ef405f8176023402f8083011200d41ed843111ee2b2454c8c9f069205da048c14b05260a2a046c05f0b6a1eac43f8083023e1dd4627811f010627dc10a80350b6a1eac43f8c4718aa4e9c04688a7254e4ee405f879301aa02445838b7115f20a14a3585091899024608f808313ee08540468615017e31544a98951006a068419f8dcd286a06cc1328081114e22a4456809f254e4a5c91193b924f61744203849f026d017e2da87ab10fe020c08f85110a0e017c6268775160e0614046811f010627dc05f8511160e00d45b880990fed017e041811f0a2216d43d5887f006a017c58c82bb01324da202fc11f0a0e16d43d5887f006a017c50580ad079d017e08f808d00be02fc048405f941a017c4dc4091810600d42838091013202e49b48b8a8173061401a87f68133144440140919926017c5c4408d8c56020c044870b0f5616d408f89cf179e02445f5851115c621fc5f0850b17ca10d4046409181121c2c0418bcf0f2a047c4e782130b6a00d404783490702214c4578a6b089e2f941808be281071eac2da8089031a521c18581e70446023ca4b83a1019a21b4384844504b62f7c041408d80260224385805f1681004e048808d0a1a004a048cc9b011a2a6c04c801301221ebc0468c8306be0e3405c8ca28133320c54d8035013102e65c6816918750246048808d00250246650808d15364f7c2888ca300f613ac05c881518a20d2404840b995364f7c046807b09d614446518ca1065e02449588c508123320c3488a9b006a0df41078d1d109a1d8447080c4811b00d405c808d1906026454d408d8122023458d4091829e283c04880b919360cbc641851119460c2c22d8ca0811b02e464d8091065e320c0d08143061632842689333011a14e205cc50d16360244065830b18a2320c01a80b906cd032e28586a31946320c0488a9b2a86076205cc0ad0a063252048c09116362a6c0658c51019e02e465140cf990600d428780988173083c64180350d2e0d24a2780b91935032e6418a9b0282024458d851119460c2c0a78a0f041a320c65086dd060a307205cc0350a0a143c64a819f194502460008c83006a06840a18091068e0d5419d8c51194630ec21492cf19362a6c856814b09a640e2048cc83028606840fe408d830626ea045c08916220b5a01ec0512a6600f42fc804325b6155400c8035011a01e41238fb7079202e43fa9193011616dc04881fb08ca0c2c1828c87065e0d6c2858507031608ea048c38506ce142c112408d942a27640e7827901720e7c0464079806a006496d8555008601442fc803d2a66033c1c28079142a27640e78279012101e602893d925b6006401a80cf060a15542fc953300f245a481d82df039e444c2db82d48123023405c40798032033c18280cb0e5600d4123825325b61554a6993d92a66010c52d80510bf200f406d81a10172)))) (q (q (ReplayFast.packedGroup 6 0x10bc14280fe80930f044ec4031811a013488d8fc921aa0124065402984aa226a00bc0432296016c8b4856b028e00c41c9805d13c600a489d8001048e0b0c00790ab044e005c020807304a60fa47b59155009634a406c810d10b2083409981410f72021c0364073801e45a40a3914b0062005c020856b1fae0a340d5865d01020f948aa4061815e02c429a855080bb017487081472256000400785cd0086452c02d91690ad600c40378fd70126018403f8cd3061e197439581a106c901be0e7803c80c3452c0188fd72506050c317405d828e01442ab811322560974021914b00b645a42b5814700620e4c0008253001e3dac12390ab044e012c6028b3d218a45c408688590c5a18c41068171028248ac3dc83ed1d0a02f40af881f0529016e12a912a80ab017c0844029918e0bec1f78556801f003c01b8f68801f44a40218247005242a4007847f1faa459c8a4816700aa45c2014c2552251003e894800f04aa459a007c05d0086059c01b9149072644a481e8f690052301442c922b00c20c9403782472152089c02590c51c363a1402a949505da0a4405f8fd502de016c007829f0f72021486f406fa07a018416f916a80c31a240218167006e452481e8c0510c61f5442c922b00ba0e4c7b480291c4e01848548227009643141dc8e1b1d0a015436a806f0f2e0bb43578291017e3f540b6816f00b61b6400787b911e6437c04281e280c3091c894405da252091c0218167006e45247b491712151016e08a8113222a20448af40558b1a037407280e9004e012c1138e2702ce45241c98e8911ca2cf4086879710b248ac70d823502b2507c46b88dd1076078c9c2811700f9014618d82d1029222c41814047800a1c1a00dc611017e0dbc10a933d00361c44480872900ba229c459806700d24a9c96688f10b9a01fc023818700a23a82023c29b04e6386c023880c80a302fc0c18181080d00e6390933d0ece2b0a00ecf6b05c23cf2002c0050eaa14440484005807200740a080050a22052c01a804d0dee40e200ec0050d361a7402a88311c9e187c30480390a221a24395801d01ae014403980cd019e0cec06380350a160e4402d80ed0a561e744e988a70a5a4a9c43c93b909f2105200ec50b000a1a6c34e80551062393c30f86090a221b341c88089148a291c51c8a41042a1e7400e8c030e5202fc15880608113001434d869d00aa20c4727861f0eaa0cec0448aa3125e24c45368a8301662a92044c207067600e40a183470d361a7402a88310c3e0e4400285110296393c30487510eaa1a2439580c101122a3c53a8abd032214ac45588a7115a00d444892a710f2488c24b93b91736105407984f907724232044c3510d361a7402a8e4f14961b3402a8609000a1a6c34e88310c3e0e4454c82b10182081c3ce94f3003a300c030c9d31a82159c22e40058a16022419d8351068e144403080fb0d361a7402a88311c9e187c3aa89d501160014547408b81120d1c030803909a6313a002ca8d000a29a4493892915021e74045408980c2144434d869d00aa20c4727861f0eaa00e4314850b0e5a029406a8a3d123e24840288a4514720d1417b808881ab134c58c40a5948e134c599406189861a6c34e80550f021d540c8830b0d4d01563aa873b0b2601543d1838a80ab1444169873b0b26029201cc03900aa164c28882b280ab046462480550a2201840a580d7013f1d54145406181c6015434d869d1062320c08c8e4f0ac24ddc429879f17c60b2c30f86090d12018404f927f036e040a04fc0a1172501869bb884b254e4b3411488f1017e082442987f9026e21243f188550f3e10dc15c888324f61a0c4b1883d01f2173404f809d072e03541ca84070d621c5416380610ce5038e2888b1480ab0464288805505a62c2a045c7e10a5d01561a3835100a900e638f81190a2200e407889448073144439e81fd0232144428580391082212c38f873d033a21f404540398e7a046428880390a1603d201cc71f0e7a14440a5808b01e200e414580d701c6461421c8c8315ce0912071c5110e3e1cf404580f100721ce43bd8255165e03f2045c14b011500e6218851102962114293871d0e3e1cf438687a101e20a2c01c81050dee038c18b837f1f0e0b0c42988af02c61a7438c8511099a2bdc0e182a68073052c1458105062e038c01c89b514f90416542813915fd00e61619291007103d662c8b2702960bc455640f186620d1c57f40e3836a506c59240898a221c4c269936906620d1c51d4033811200ca041c2130105038634483de81b30e8c2a740d5844e048a059c7110165034e2b3858680db00ac03640b7804e1fea03bc03501c1017621c80e301e1015608c8b74808b011400082b2808b14340014013816e022406a81270a1a430453f8293002603ac0a3869701e900fe0008045007e00d49e8889a808b0154022800280ab0154288880300aa144400080fb276e23ec3a980890bca0a2c4d78a8b147e294c03b80130f3e066a02ac08915fa05940008c6700061eb42658d6a807f000c01f850b01120d3c4f9404580024ac201fc001007e1da4280868524e2011201fc001007e1afc0b29492807f090c044850b1ce5006e21c89051695000e044812715e203642de8a07069e04440848003027610c42b9813d03ee0adc196805d097a000408f8409007e142469c931f0036) (q (ReplayFast.packedGroup 6 0x5c0204011802201040128017802e02ea012c011006e10f4005912680230fdc23f80370006003c21e80050022451c7e9856f005e00941f2915280230fdc23f80370006003c0b3805507ca10340088393005e21644328027005a00ca013c003001e00dc23f83f702ce0f94008802f10ba4a6c42c839300aa1034aa28005083610744f5802709c612c4259809501be144c39583eb1bea455488582dd2261009e444924d017613b428380070bce0f448859151045619c408d880508de163424c93f52141004602a840d0006059caa2847f006e003c21e8005227e3d7c7e6910900620f546fd802710ee21d439587df0f8a537c0d0851309da00442679142802300dc338811b00220c4423740339ec2398c8a64031a27e3d7c7e6913d0b960204035402f957e2394797402d8006003c2e5954508fe00dc002885910ba219494d8df50e5600947978fc71f9e08ac2c594bb100a126433186690ce22e9c98d9000804b218c3ef802f0189005e022801680471a8c0d7401d8562184441088dd11e2017c32240178c7a008a008cf5f005642741f28057227d002612381c1201d00160228009001e001400385eb0175001628882930a22052c008800529860044018809e8023005c00489e30086226c012801100a2152a00bc5110e560024000953b001e00b400b8009007a036c21040178012000400780170ada00747cf854b0516094c12a804300a23cf41cd902f205236bc115866910be216c42e88d3247a4a6c019805b06321a542d54033801240bc007856d0bd204a4056858b0b4e40c448980b5142900b60048001001e54ec395868904aa00c481d80331f3e0a14129804305d63cf4016902f048e20bc18f900f254e0aa49668ef8806754ec0008031004a0a2a018c009001e0a34a998f9e804b144401e4007953e00cc5c88007082e0092003c00700620c2c65284d5190d00c601c8c9f256200c41b380338072143464f40318072327c0de8058800f001c01b8039193e025c01a850d163e04e45c88f3d014211fc79740078062315401c8c9f0f6a001c61e8033071a0aca019c097041a02ec182830b1842329414786af02b225546434007800e00c462a8097017e02ec308836f041a00cc182830b1842329414786af058a057c14f881f02f609fa019c0392562327a018c0350176001c308809716da212c95388f1109e20ec6f5879f06de08344b0895f006636744f085670b1a173401886cd025a01949fd4033812e02ec5b688530ff2213c3f58039193e03a4019832f126e0182019c3790072327c28681248063025c10680bb0f3e2db44278ca502be308401a80070c22212c95388f1046225844af806319222ad41618833190e2f340a082e8800f025c10680bb17d6014c62a879f16da213c0038031006632940af8a771841001e0298c5517d6001c652803381761e7c01a8033184205641448141190d00ce05d8035101632440198c86800f02ec0298c550072327c01a880f000e01862868b1e800f068404b80bb00a631545b688530ff2213c3f5879f17d601a4106895f093e001c49b815f0db6055404e8c21072a032453b8c7a80a72fac04b8067041a00e464f896112be02ec01a87b5044622c4a438c2125121434652828f06da1abc0ac8001163e003c09c815302be520c0ea85a70b5218b413f868d116a33b201cc03900a633bc0308b1e80bb4d3402a4053806a025c05d843911ee315201cc527007201b402940399842329405d80970872149c01a803917d601741189373153d00e66528527007201b6261808e807302ec30886af06da1e7404b8439042a25844af803515be00e438889011156229c2d385a911de081436c85c90cca1f0a029c097017610e46528adf1166215445392a7042a00d48d5803918aa169418288b117d602fc02981a280c302ec04b8b9106a24d5202fc5a500a708c409a403382821324029402b84b6002e0208001001e00cc0058043228d002e000800f098601042b7800b0056091c02f402baa6611fc8b4903b05c201bc07b400b808200040078633048e002ca99847f00563d2c5378f3c805700ac1dc831f215601e4397909a80170104319856f00c236bc01583b910c6216c18f8fb10fbe48f407485b11d4a0b9c00591f3016d01867a58b4f1e5d017e7b38fd30c92429a02ec05f0185016e02f8c82809f017c5c6404b80be041a024c05f020100ce02f80b88063017c07540238c66003a00ec00f065e005c4f1856d0e5e0b841238f9f04aa403c146903b006200dc00e8023005a099c02080330bea233c1f187dd111900ce2e583e3206500c600b82e1065e278c12a903b048e403c2c68227001e3e7c1468d8d0e5e15b4374902f00620e4c1d48cd3167a1a3436886cf01a64c5c42c88630b920964129922b0fbe208c00e80231d0a4b340544023801e005c070801d05c2091c7cf900f03520694016825520761634133804100460fdc018ce89205d008e81d80170d2a01b4133902f07ee010200ac05f171a07b4087810b19de0c1402784390155004e02f80a3021d00460148001000615f401f801313c6226c958805127aa0c0c9a687ef0022005403080228053169412b802904aa278c00c805104960124018800f0032095c2d2804b006500c62f2929f06d601c4018404b80be320c08c80a700ee31240418369009a446c7e490d525d6) (ReplayFast.packedGroup 4 0x9c01880510646156c44d400f8002001452e804d02722b3c675930306b2299a003c4c3017600141588006801b1434011400980022ebc012835f159d001e0278049171624fc4a0801b14a5000601a800d04aa0034002804f048e2dc403a808314a62794427883311de0004016830d171e142c0038bdd15f23a2c172803b170d00060068043002200dc0028a53048e1b341848001026254ec9db801715f205440e683668003010c01b82470002003c4d8812b0ade28540a09533001100460068005006e091c01580110a6600b2008c4c3001a00141848045002d00360068011000a00dc21e85be8023002c00a400d8022003401b8052801b00fc383804700f6449c077803700864edc0b381a1011a446c006804c8023130c00280110a1614340774053800a01ec016808d0a162e445b88a5315f22f74a2b8171108501162098a52802b05d400a4041828605f421180e7025d002601b8f3d20763e7c8178009157d009e02e8026807b22c4013403984de009a019c2a3004d00c63138026805f01242a6401796a6005c0ac8a5280270014009402d89420042014c439169622bc00e402582720092013c0051681009603d800b009900560218028802700540094017809e2dc45ac8a528023012429f400b806a10f40088533023a002c89380110a66))) (q (ReplayFast.packedGroup 3 0xa401e8a1f0a2206e2004c00500122972005c00500020c2c67781b8800700040028007000a000c00584a100f5002e00080bb000a000c3c8872b19de1ebc69a9487159e0d940f483cd001e10e46e688af003a002c00f8033031200e435c864710ce0aaa005c003006e002c0028a52801f00046778011007a052c00740118176001452e8003056200dc005d2e9087a30a2001c0050002000c003c305061600ba001c0050002001c01e802f0002001405d800b000e00f40078215098610e429888a9252e00dc395800319de34d45678365065e0064008801f01a2026c0208a928023000469a872b06ca000469a800b00aa) (q (ReplayFast.packedGroup 2 0xc00580050019000e2858001800a01d405d8001000a003c21c80070016000c004801300421444a9d80988013001400584a10011003e002800b0942003a003c001000a130c0038008801f000405d800500120c140058a5d175a2d6c106879702b21abc4aa804a801302ec00080050016000c004879d0872) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35590 : (runProg 6 (evenMask 217) (s35590,get4 s35590 0) p35590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h36 h76 h82 h84 h86 h88 h90 h100 h102 h106 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7026,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4856,Z7847,(R u79 Z757 79)⟩,⟨(R u102 Z1966 102),Z5497,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2791 102),Z6344,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3690,Z7157,(R u1 Z201 1)⟩,⟨Z1084,(R Z4991 u76 76),Z1084,Z1084⟩,⟨Z2138,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2138,Z2138⟩,⟨(R u113 Z2955 113),Z6530,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3876,Z7486,(R Z400 u88 88)⟩,⟨Z1392,Z5134,Z1392,Z1392⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z5974 u88 88),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3118,Z6655,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z619 15),(R Z4738 u76 76),(R Z7633 u28 28),(R u15 Z619 15)⟩,⟨Z1630,(R Z5372 u86 86),Z1630,Z1630⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6098,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3257 127),Z6845,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,Z7072,(R u65 Z32 65)⟩,⟨(R u79 Z793 79),(R Z4888 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,(R (R Z5616 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2847 127),(R Z6390 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,Z3737,(R Z7312 u88 88),Z261⟩,⟨(R Z1177 u88 88),(R (R Z5029 u76 76) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2198,(R (R Z5786 u36 36) u100 100),Z2198,Z2198⟩,⟨(R Z3013 u90 90),Z6558,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4051 u76 76),(R (R Z7505 u28 28) u88 88),(R u65 Z440 65)⟩,⟨Z1481,Z5167,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6008,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),Z6707,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,Z4757,(R Z7665 u28 28),Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5401 u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6132,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3274 63),(R Z6889 u28 28),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z7095 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R Z4913 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5702,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2882,Z6440,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7352,(R u15 Z309 15)⟩,⟨(R Z1208 u20 20),(R Z5053 u76 76),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2241,(R Z5843 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6590,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4275 u36 36) u86 86) u100 100),(R Z7524 u88 88),(R u26 Z475 26)⟩,⟨Z1509,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1509,Z1509⟩,⟨(R u49 Z2512 49),Z6044,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3212,Z6737,Z3212,Z3212⟩⟩,⟨⟨Z708,(R Z4795 u86 86),Z7695,Z708⟩,⟨(R Z1812 u100 100),Z5441,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u84 Z2691 84),Z6242,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3321,Z6936,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z7121,(R u65 Z129 65)⟩,⟨Z1027,(R (R Z4950 u76 76) u86 86),Z1027,Z1027⟩,⟨Z2095,Z5743,Z2095,Z2095⟩,⟨(R Z2911 u88 88),(R Z6484 u28 28),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z357,Z3841,(R Z7410 u88 88),Z357⟩,⟨(R u26 Z1307 26),Z5091,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5872,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3099,Z6620,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4587 u36 36) u100 100),(R Z7556 u88 88),(R u79 Z550 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5351 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),Z6070,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3237 63),(R Z6798 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4831 u106 106),Z7758,(R u15 Z737 15)⟩,⟨Z1923,(R (R Z5465 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z6294 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3395,(R Z6973 u28 28),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3500,Z7034,(R u1 Z7 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5505,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2806,(R (R Z6356 u28 28) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3697,Z7165,(R u1 Z213 1)⟩,⟨Z1091,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1091,Z1091⟩,⟨Z2145,(R (R Z5774 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨(R Z404 u88 88),Z3880,(R Z7491 u88 88),(R Z404 u88 88)⟩,⟨(R u84 Z1429 84),Z5140,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z5982 u28 28),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3122,Z6667,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z633 15),(R Z4743 u76 76),(R Z7640 u28 28),(R u15 Z633 15)⟩,⟨(R Z1653 u88 88),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2596 49),Z6108,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3261 127),Z6861,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R Z7082 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4896,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,Z5648,Z2025,Z2025⟩,⟨Z2855,(R Z6394 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z271 u38 38),Z3759,(R Z7318 u88 88),(R Z271 u38 38)⟩,⟨Z1185,(R (R Z5036 u76 76) u106 106),Z1185,Z1185⟩,⟨Z2214,(R Z5818 u106 106),Z2214,Z2214⟩,⟨(R (R Z3017 u90 90) u106 106),Z6563,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4079 u76 76),(R (R Z7510 u28 28) u88 88),(R u65 Z449 65)⟩,⟨Z1496,(R Z5175 u106 106),Z1496,Z1496⟩,⟨(R Z2475 u46 46),Z6020,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3166 127),Z6712,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z685,Z4763,(R Z7672 u28 28),Z685⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5410 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2658,Z6143,Z2658,Z2658⟩,⟨(R u127 Z3294 127),Z6898,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R Z7108 u28 28),(R u1 Z90 1)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z4919 u76 76),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2064,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2064,Z2064⟩,⟨Z2886,Z6448,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),Z3810,Z7382,(R u79 Z328 79)⟩,⟨Z1248,(R Z5075 u86 86),Z1248,Z1248⟩,⟨Z2246,(R Z5848 u106 106),Z2246,Z2246⟩,⟨(R u127 Z3063 127),Z6596,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4341 u106 106),(R Z7529 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1513 26),(R Z5324 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2520 49),Z6052,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3216,Z6747,Z3216,Z3216⟩⟩,⟨⟨Z714,Z4800,Z7715,Z714⟩,⟨Z1817,Z5450,Z1817,Z1817⟩,⟨(R u49 Z2705 49),Z6250,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3327,(R (R Z6947 u28 28) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z152,Z3645,Z7127,Z152⟩,⟨Z1048,(R Z4955 u76 76),Z1048,Z1048⟩,⟨Z2105,Z5749,Z2105,Z2105⟩,⟨(R u49 Z2921 49),(R Z6492 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z366,Z3854,(R Z7432 u28 28),Z366⟩,⟨(R (R u26 (R Z1312 u18 18) 26) u28 28),Z5097,(R (R u26 (R Z1312 u18 18) 26) u28 28),(R (R u26 (R Z1312 u18 18) 26) u28 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5890,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3106,Z6628,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z557 79),(R Z4664 u106 106),(R Z7565 u88 88),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5359 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6075,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3242 63),(R Z6804 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4836,Z7766,(R u79 Z744 79)⟩,⟨(R u102 Z1954 102),(R (R Z5471 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2757,Z6310,Z2757,Z2757⟩,⟨Z3433,(R Z6980 u28 28),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R Z7056 u28 28),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R (R Z4866 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1983,(R (R Z5598 u36 36) u100 100),Z1983,Z1983⟩,⟨(R u63 Z2815 63),(R Z6363 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,Z7172,(R u65 Z227 65)⟩,⟨Z1129,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1129,Z1129⟩,⟨Z2152,(R (R Z5778 u36 36) u100 100),Z2152,Z2152⟩,⟨Z2977,Z6542,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R Z7496 u88 88),(R u1 Z411 1)⟩,⟨Z1467,Z5147,Z1467,Z1467⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5991,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u63 Z3128 63),Z6680,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4747 u76 76),(R Z7647 u28 28),(R u79 Z646 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2621 113),(R Z6116 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3266 63),Z6868,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R Z7086 u88 88),(R u1 Z44 1)⟩,⟨Z917,Z4901,Z917,Z917⟩,⟨Z2030,(R Z5656 u106 106),Z2030,Z2030⟩,⟨Z2870,(R Z6402 u28 28),Z2870,Z2870⟩⟩,⟨⟨(R u102 Z277 102),Z3763,(R Z7338 u28 28),(R u102 Z277 102)⟩,⟨Z1192,(R (R Z5040 u76 76) u106 106),Z1192,Z1192⟩,⟨Z2223,Z5828,Z2223,Z2223⟩,⟨(R u63 Z3030 63),Z6568,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z459,(R Z4091 u76 76),(R Z7514 u88 88),Z459⟩,⟨(R u26 Z1501 26),Z5183,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2479,Z6027,Z2479,Z2479⟩,⟨Z3199,(R Z6719 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R Z694 u46 46),(R Z4784 u86 86),(R Z7680 u28 28),(R Z694 u46 46)⟩,⟨Z1765,(R Z5415 u86 86),Z1765,Z1765⟩,⟨(R (R Z2672 u20 20) u36 36),Z6159,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨(R u127 Z3298 127),(R Z6918 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R Z7112 u28 28),(R u1 Z104 1)⟩,⟨(R u84 Z1006 84),(R (R Z4941 u76 76) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z2071 102),(R (R Z5714 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2897,(R Z6458 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z340 79),Z3817,Z7397,(R u79 Z340 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5080 u86 86),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2254,Z5853,Z2254,Z2254⟩,⟨Z3082,Z6603,Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4513 u36 36) u100 100),(R Z7540 u88 88),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1517 26),(R Z5341 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2525 113),Z6059,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u110 Z3220 110),(R Z6779 u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z718,(R Z4806 u106 106),Z7730,Z718⟩,⟨(R Z1892 u38 38),Z5456,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6276,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3353,(R Z6954 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3663,Z7135,(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4961 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2121,(R (R Z5762 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6504,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z377,Z3861,Z7437,Z377⟩,⟨(R Z1366 u28 28),Z5101,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2314,Z5954,Z2314,Z2314⟩,⟨Z3110,Z6636,Z3110,Z3110⟩⟩,⟨⟨Z580,Z4689,(R Z7575 u28 28),Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6083,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3249 127),(R Z6818 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4845,Z7824,(R u79 Z748 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5486,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z2776 u38 38),Z6322,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3451,Z6985,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z7067,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4881,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2004,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2004,Z2004⟩,⟨(R u127 Z2837 127),(R Z6372 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3726,(R (R Z7308 u28 28) u88 88),Z244⟩,⟨Z1167,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1167,Z1167⟩,⟨Z2189,(R (R Z5782 u36 36) u100 100),Z2189,Z2189⟩,⟨Z2986,Z6547,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z424 1),(R Z3985 u86 86),(R (R Z7501 u28 28) u88 88),(R u1 Z424 1)⟩,⟨Z1471,(R (R Z5153 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5998,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3151 127),Z6688,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4752 u86 86),(R Z7655 u28 28),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5396 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6124 u28 28),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3270 63),Z6882,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R Z7090 u88 88),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R Z4906 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2050,(R (R Z5668 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2875,Z6412,Z2875,Z2875⟩⟩,⟨⟨(R Z294 u86 86),Z3769,Z7346,(R Z294 u86 86)⟩,⟨Z1202,(R Z5047 u76 76),Z1202,Z1202⟩,⟨Z2236,Z5834,Z2236,Z2236⟩,⟨(R u127 Z3045 127),Z6575,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4256 u86 86),(R Z7520 u88 88),(R u26 Z471 26)⟩,⟨(R u26 Z1505 26),Z5191,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2498,Z6032,Z2498,Z2498⟩,⟨Z3208,Z6728,Z3208,Z3208⟩⟩,⟨⟨Z702,(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z7687 u28 28),Z702⟩,⟨(R Z1787 u36 36),(R (R Z5433 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2682 84),Z6166,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3317,Z6930,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7117 u28 28),(R u65 Z118 65)⟩,⟨(R u84 Z1016 84),(R (R Z4946 u76 76) u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2083,(R Z5734 u106 106),Z2083,Z2083⟩,⟨(R Z2907 u88 88),(R Z6472 u28 28),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3829,(R Z7401 u88 88),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),(R Z5086 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2263 u36 36),Z5864,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3094 u28 28),Z6611,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4561 u36 36) u100 100) u106 106),(R Z7547 u88 88),(R u15 Z518 15)⟩,⟨Z1529,(R Z5346 u86 86),Z1529,Z1529⟩,⟨(R u113 Z2530 113),Z6064,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3225,(R Z6793 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z730 15),Z4811,Z7751,(R u15 Z730 15)⟩,⟨(R u102 Z1899 102),Z5460,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),Z6288,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3373,Z6968,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z194,Z3680,Z7151,Z194⟩,⟨(R Z1075 u81 81),(R Z4965 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2131 u106 106),(R (R Z5766 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),Z6515,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z390,Z3868,Z7472,Z390⟩,⟨Z1382,Z5124,Z1382,Z1382⟩,⟨(R Z2319 u46 46),Z5966,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3114,Z6646,Z3114,Z3114⟩⟩,⟨⟨(R Z589 u28 28),Z4728,Z7624,(R Z589 u28 28)⟩,⟨Z1606,(R Z5368 u86 86),Z1606,Z1606⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6092,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3253 127),Z6829,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4852 u106 106),Z7831,(R u79 Z752 79)⟩,⟨(R u102 Z1962 102),(R Z5492 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2781,Z6332,Z2781,Z2781⟩,⟨Z3456,Z6999,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7028,(R u1 Z4 1)⟩,⟨Z758,Z4857,Z7848,Z758⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5500,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u102 Z2793 102),Z6348,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z207 1),Z3691,Z7158,(R u1 Z207 1)⟩,⟨Z1085,(R Z4994 u76 76),Z1085,Z1085⟩,⟨Z2139,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2139,Z2139⟩,⟨(R u113 Z2956 113),Z6532,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z401,Z3877,Z7487,Z401⟩,⟨Z1393,Z5135,Z1393,Z1393⟩,⟨(R u110 Z2377 110),(R Z5975 u88 88),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3119,Z6656,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z621 15),(R Z4739 u76 76),(R Z7634 u28 28),(R u15 Z621 15)⟩,⟨(R Z1631 u28 28),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6099,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3258 127),Z6846,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3543,Z7077,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z794 79),Z4891,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2016,(R Z5634 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2849 127),(R Z6391 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z268,Z3741,(R Z7313 u88 88),Z268⟩,⟨(R Z1179 u88 88),(R Z5032 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2203,(R (R Z5787 u36 36) u100 100),Z2203,Z2203⟩,⟨(R (R Z3014 u90 90) u106 106),Z6559,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4060 u76 76) u86 86),(R (R Z7506 u28 28) u88 88),(R u65 Z441 65)⟩,⟨Z1482,(R Z5172 u106 106),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6012,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),Z6708,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,(R (R Z4758 u36 36) u100 100),(R Z7668 u28 28),Z676⟩,⟨Z1712,(R (R Z5402 u86 86) u106 106),Z1712,Z1712⟩,⟨Z2645,Z6136,Z2645,Z2645⟩,⟨(R u127 Z3291 127),Z6890,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3591,Z7102,(R u82 (R u65 Z71 65) 82)⟩,⟨Z960,(R (R Z4914 u76 76) u106 106),Z960,Z960⟩,⟨(R u102 Z2058 102),Z5703,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2883,Z6444,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z315 15),Z3795,Z7360,(R u15 Z315 15)⟩,⟨Z1235,(R Z5054 u76 76),Z1235,Z1235⟩,⟨Z2242,(R Z5844 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3057 127),Z6592,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4276 u36 36) u86 86) u100 100),(R Z7525 u88 88),(R u26 Z478 26)⟩,⟨Z1510,(R Z5319 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R Z6046 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u110 Z3213 110),Z6743,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4796 u86 86),Z7696,(R u110 Z710 110)⟩,⟨(R Z1813 u100 100),Z5442,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2694 u100 100),Z6244,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3322,Z6943,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7123,(R u65 Z130 65)⟩,⟨Z1044,(R (R Z4951 u76 76) u86 86),Z1044,Z1044⟩,⟨Z2096,Z5744,Z2096,Z2096⟩,⟨Z2912,(R Z6486 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z359,Z3842,Z7412,Z359⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R Z5092 u36 36) u100 100),(R (R u26 (R Z1309 u18 18) 26) u28 28),(R (R u26 (R Z1309 u18 18) 26) u28 28)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5874,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3100,Z6622,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z551 79),Z4637,(R Z7558 u88 88),(R u79 Z551 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5352 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6071,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3238 63),(R Z6799 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4833,Z7760,(R u15 Z741 15)⟩,⟨(R u102 Z1951 102),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2750,(R Z6304 u28 28),Z2750,Z2750⟩,⟨Z3397,(R Z6975 u28 28),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z7035,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R (R Z4863 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1973 102),Z5506,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u63 Z2808 63),(R Z6358 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,Z7166,(R u65 Z221 65)⟩,⟨Z1092,(R (R Z5005 u76 76) u106 106),Z1092,Z1092⟩,⟨Z2146,(R (R Z5775 u36 36) u100 100),Z2146,Z2146⟩,⟨Z2966,Z6538,Z2966,Z2966⟩⟩,⟨⟨(R Z405 u88 88),Z3881,(R Z7493 u88 88),(R Z405 u88 88)⟩,⟨(R u84 Z1438 84),(R Z5141 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z5984 u28 28),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3123,Z6668,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4744 u76 76) u106 106),(R Z7641 u28 28),(R u15 Z634 15)⟩,⟨(R Z1654 u88 88),(R (R (R Z5378 u36 36) u86 86) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2597 49),Z6112,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3263 127),Z6864,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R (R Z7083 u28 28) u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4898,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2027,Z5650,Z2027,Z2027⟩,⟨Z2859,(R Z6396 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z272 u38 38),Z3760,(R Z7319 u88 88),(R Z272 u38 38)⟩,⟨Z1186,(R (R Z5037 u76 76) u106 106),Z1186,Z1186⟩,⟨Z2217,(R Z5819 u106 106),Z2217,Z2217⟩,⟨Z3018,Z6564,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4081 u36 36) u76 76) u100 100),(R (R Z7511 u28 28) u88 88),(R u65 Z450 65)⟩,⟨Z1497,(R Z5176 u106 106),Z1497,Z1497⟩,⟨(R Z2476 u46 46),Z6022,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3177,Z6713,Z3177,Z3177⟩⟩,⟨⟨Z688,Z4764,(R Z7673 u28 28),Z688⟩,⟨(R Z1736 u36 36),(R Z5412 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2668 u36 36),Z6144,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3295 127),Z6899,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z7109 u28 28),(R u1 Z91 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z4937 u76 76) u86 86),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2065,(R (R Z5711 u36 36) u100 100),Z2065,Z2065⟩,⟨Z2888,(R Z6452 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z331 79),Z3811,Z7391,(R u79 Z331 79)⟩,⟨Z1273,(R Z5076 u86 86),Z1273,Z1273⟩,⟨Z2248,(R Z5849 u106 106),Z2248,Z2248⟩,⟨Z3068,Z6599,Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4343 u106 106),(R Z7530 u88 88),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1514,(R Z5325 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2521 49),(R Z6054 u28 28),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u110 Z3217 110),(R Z6765 u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u110 Z715 110),Z4801,Z7716,(R u110 Z715 110)⟩,⟨Z1871,Z5451,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6256,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3328,(R Z6948 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3647,Z7131,(R Z163 u36 36)⟩,⟨Z1049,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1049,Z1049⟩,⟨Z2107,Z5750,Z2107,Z2107⟩,⟨(R u49 Z2926 49),Z6494,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z369,Z3858,(R Z7433 u28 28),Z369⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u28 28),Z5098,(R (R u26 (R Z1314 u18 18) 26) u28 28),(R (R u26 (R Z1314 u18 18) 26) u28 28)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z5915,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3107,Z6631,Z3107,Z3107⟩⟩,⟨⟨(R Z562 u76 76),(R Z4669 u106 106),(R Z7566 u88 88),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5360 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6078,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),(R Z6805 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4837,Z7767,(R u79 Z745 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5472 u36 36) u100 100),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2768,Z6312,Z2768,Z2768⟩,⟨Z3434,(R Z6981 u28 28),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7057,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R (R Z4867 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1998,Z5604,Z1998,Z1998⟩,⟨(R u63 Z2821 63),(R Z6364 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7296,(R u65 Z232 65)⟩,⟨Z1130,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),Z1130,Z1130⟩,⟨Z2156,(R (R Z5779 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u26 Z2978 26),Z6543,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R Z7498 u88 88),(R u1 Z414 1)⟩,⟨Z1468,(R (R Z5149 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u110 (R Z2397 u106 106) 110),Z5992,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u63 Z3136 63),Z6683,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4748 u76 76),(R Z7649 u28 28),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5390 u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6120,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3267 63),Z6872,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R Z7087 u88 88),(R u65 Z62 65)⟩,⟨Z935,Z4902,Z935,Z935⟩,⟨Z2038,Z5659,Z2038,Z2038⟩,⟨Z2871,(R Z6404 u28 28),Z2871,Z2871⟩⟩,⟨⟨Z284,Z3764,(R Z7341 u28 28),Z284⟩,⟨Z1196,(R (R Z5041 u76 76) u106 106),Z1196,Z1196⟩,⟨Z2224,Z5831,Z2224,Z2224⟩,⟨(R u63 Z3031 63),Z6570,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4112 u76 76),(R Z7515 u88 88),(R u26 Z462 26)⟩,⟨Z1502,Z5187,Z1502,Z1502⟩,⟨(R u110 Z2491 110),Z6028,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R Z3200 u46 46),Z6720,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4786 u86 86),(R Z7681 u28 28),(R Z695 u46 46)⟩,⟨Z1782,(R Z5416 u86 86),Z1782,Z1782⟩,⟨(R (R Z2673 u20 20) u36 36),Z6160,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨(R u127 Z3299 127),(R Z6920 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R Z7113 u28 28),(R u65 Z115 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u102 Z2072 102),(R (R Z5715 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2899,(R Z6460 u28 28),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R Z7398 u88 88),(R u79 Z341 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5081 u86 86) u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2255,Z5855,Z2255,Z2255⟩,⟨Z3085,Z6604,Z3085,Z3085⟩⟩,⟨⟨Z512,(R (R Z4515 u36 36) u100 100),(R Z7543 u88 88),Z512⟩,⟨(R u26 Z1518 26),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2526 113),Z6060,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3221,(R Z6781 u28 28),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),Z4807,Z7731,(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R Z5457 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2727 113),Z6282,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3357,(R Z6956 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3665,Z7136,(R u84 Z173 84)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4962 u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2122,(R (R Z5763 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2935,Z6507,Z2935,Z2935⟩⟩,⟨⟨Z378,Z3863,Z7441,Z378⟩,⟨Z1369,Z5116,Z1369,Z1369⟩,⟨Z2315,Z5955,Z2315,Z2315⟩,⟨Z3111,Z6642,Z3111,Z3111⟩⟩,⟨⟨(R Z586 u28 28),Z4705,(R Z7577 u28 28),(R Z586 u28 28)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5365 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),Z6084,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),(R Z6822 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4846,Z7825,(R u79 Z749 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5489 u106 106),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2777 u38 38),Z6323,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3452,Z6989,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R Z7068 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z787 79),(R Z4885 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2009,(R (R Z5613 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u127 Z2840 127),(R Z6374 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3729,(R Z7309 u88 88),Z247⟩,⟨Z1168,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨Z2191,(R (R Z5783 u36 36) u100 100),Z2191,Z2191⟩,⟨Z2992,Z6548,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),(R Z3987 u86 86),(R (R Z7502 u28 28) u88 88),(R u1 Z426 1)⟩,⟨Z1478,(R (R Z5154 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6000,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3152 127),Z6702,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4753,(R Z7658 u28 28),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5397 u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6128,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3271 63),Z6883,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7092 u88 88),(R u65 Z66 65)⟩,⟨(R u84 Z949 84),(R Z4909 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5669 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2877,Z6423,Z2877,Z2877⟩⟩,⟨⟨Z300,Z3773,Z7348,Z300⟩,⟨(R Z1203 u20 20),(R Z5050 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2237,Z5835,Z2237,Z2237⟩,⟨(R u127 Z3049 127),Z6576,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z472,(R Z4264 u86 86),(R Z7521 u88 88),Z472⟩,⟨(R u26 Z1506 26),(R Z5314 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2505,Z6038,Z2505,Z2505⟩,⟨(R u110 Z3209 110),Z6729,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4791 u86 86),Z7690,(R u110 Z704 110)⟩,⟨(R Z1788 u36 36),(R Z5436 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,Z6167,Z2684,Z2684⟩,⟨Z3318,(R Z6932 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7118,(R u65 Z126 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z4947 u76 76) u86 86),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2084,(R Z5735 u106 106),Z2084,Z2084⟩,⟨(R Z2908 u88 88),(R Z6474 u28 28),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z353,Z3830,(R Z7404 u88 88),Z353⟩,⟨(R u26 Z1294 26),(R Z5087 u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2264 u36 36),Z5869,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3095 u28 28),Z6612,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4565 u36 36) u100 100),(R Z7549 u88 88),(R u15 Z519 15)⟩,⟨Z1530,(R Z5348 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2531 113),Z6066,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),(R (R Z6794 u28 28) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4812,Z7752,(R u15 Z731 15)⟩,⟨(R u102 Z1900 102),Z5461,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),Z6290,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3375,Z6970,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3684,Z7153,(R u1 Z195 1)⟩,⟨Z1078,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1078,Z1078⟩,⟨(R Z2133 u106 106),(R (R Z5767 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),Z6516,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z392,Z3873,Z7473,Z392⟩,⟨Z1388,Z5127,Z1388,Z1388⟩,⟨(R u110 Z2326 110),Z5968,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3115,Z6647,Z3115,Z3115⟩⟩,⟨⟨(R Z590 u28 28),(R Z4733 u76 76),Z7630,(R Z590 u28 28)⟩,⟨(R Z1627 u28 28),(R Z5369 u86 86),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2572 113),Z6094,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3254 127),Z6832,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4853,Z7832,(R u79 Z753 79)⟩,⟨(R u102 Z1963 102),(R Z5493 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2782 102),Z6338,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3458,Z7017,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z7029,(R u1 Z5 1)⟩,⟨(R u15 Z759 15),Z4858,Z7852,(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5503,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u102 Z2796 102),(R Z6352 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3694,Z7162,(R u1 Z211 1)⟩,⟨Z1086,(R (R Z4995 u76 76) u106 106),Z1086,Z1086⟩,⟨Z2140,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2140,Z2140⟩,⟨(R u113 Z2958 113),Z6534,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3878,(R (R Z7489 u28 28) u88 88),(R Z402 u88 88)⟩,⟨(R u84 Z1425 84),Z5137,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u110 Z2378 110),(R Z5976 u88 88),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3120,Z6663,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z622 15),(R Z4740 u76 76),(R Z7636 u28 28),(R u15 Z622 15)⟩,⟨Z1644,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z1644,Z1644⟩,⟨Z2594,Z6100,Z2594,Z2594⟩,⟨(R u127 Z3259 127),Z6854,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z35,Z3545,Z7079,Z35⟩,⟨(R Z810 u76 76),Z4894,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2022,(R Z5635 u106 106),Z2022,Z2022⟩,⟨(R u127 Z2850 127),(R Z6392 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3756,(R Z7315 u88 88),(R Z269 u38 38)⟩,⟨(R Z1180 u88 88),(R Z5033 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2204,(R (R Z5788 u36 36) u100 100),Z2204,Z2204⟩,⟨(R (R Z3015 u90 90) u106 106),Z6560,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4064 u76 76),(R (R Z7507 u28 28) u88 88),(R u65 Z446 65)⟩,⟨Z1494,(R Z5173 u106 106),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6018,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),Z6710,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z679,Z4760,(R Z7670 u28 28),Z679⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5404 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,Z6139,Z2647,Z2647⟩,⟨(R u127 Z3292 127),Z6891,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z7104,Z88⟩,⟨(R Z969 u81 81),(R Z4917 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z2059 102),Z5705,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2884,Z6446,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z318 15),Z3799,Z7375,(R u15 Z318 15)⟩,⟨(R u26 Z1236 26),(R Z5055 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2243,(R Z5845 u106 106),Z2243,Z2243⟩,⟨(R u127 Z3061 127),Z6594,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,(R (R Z4288 u86 86) u106 106),(R Z7526 u88 88),Z481⟩,⟨(R u26 Z1511 26),(R (R Z5320 u86 86) u106 106),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2515 49),(R Z6047 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3214,Z6745,Z3214,Z3214⟩⟩,⟨⟨Z711,(R Z4797 u86 86),Z7709,Z711⟩,⟨(R Z1814 u100 100),Z5443,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,(R Z6246 u28 28),Z2700,Z2700⟩,⟨Z3324,Z6944,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7125,Z141⟩,⟨Z1045,(R Z4953 u76 76),Z1045,Z1045⟩,⟨Z2102,Z5747,Z2102,Z2102⟩,⟨(R u49 Z2917 49),(R Z6487 u28 28),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z364,Z3847,(R Z7423 u28 28),Z364⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u28 28),Z5094,(R (R u26 (R Z1310 u18 18) 26) u28 28),(R (R u26 (R Z1310 u18 18) 26) u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5882,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3101,Z6623,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),(R Z4657 u106 106),(R Z7560 u88 88),(R u79 Z555 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2541,Z6072,Z2541,Z2541⟩,⟨(R u63 Z3239 63),(R Z6801 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4834,Z7761,(R u79 Z742 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z5469 u36 36) u100 100),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2753,Z6306,Z2753,Z2753⟩,⟨Z3420,(R Z6977 u28 28),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z7036,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R (R Z4864 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z5507,Z1977,Z1977⟩,⟨(R u63 Z2811 63),(R Z6360 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,Z7170,(R u65 Z225 65)⟩,⟨Z1096,(R Z5008 u76 76),Z1096,Z1096⟩,⟨Z2150,(R (R Z5776 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u26 Z2969 26),Z6539,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z406,Z3882,(R Z7494 u88 88),Z406⟩,⟨(R (R Z1443 u76 76) u90 90),Z5144,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5988,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3124,Z6671,Z3124,Z3124⟩⟩,⟨⟨Z643,(R Z4745 u76 76),(R Z7642 u28 28),Z643⟩,⟨Z1655,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1655,Z1655⟩,⟨(R u49 Z2598 49),(R Z6113 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3264,Z6866,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,(R Z7084 u88 88),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4899,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2028,Z5651,Z2028,Z2028⟩,⟨Z2860,(R Z6399 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R Z273 u38 38),Z3761,(R Z7332 u28 28),(R Z273 u38 38)⟩,⟨Z1190,(R (R Z5038 u76 76) u106 106),Z1190,Z1190⟩,⟨Z2218,(R Z5820 u106 106),Z2218,Z2218⟩,⟨(R u63 Z3024 63),Z6566,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7512 u88 88),(R u65 Z452 65)⟩,⟨Z1499,(R Z5177 u106 106),Z1499,Z1499⟩,⟨(R Z2477 u46 46),Z6023,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3188,Z6716,Z3188,Z3188⟩⟩,⟨⟨Z692,Z4765,(R Z7677 u28 28),Z692⟩,⟨(R Z1737 u38 38),(R Z5413 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6148,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨(R u127 Z3296 127),Z6900,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R Z7110 u28 28),(R u1 Z92 1)⟩,⟨(R u84 Z1004 84),(R (R Z4939 u76 76) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2066,(R (R Z5712 u36 36) u100 100),Z2066,Z2066⟩,⟨Z2891,(R Z6454 u28 28),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z334 79),Z3813,Z7395,(R u79 Z334 79)⟩,⟨Z1274,(R Z5077 u86 86),Z1274,Z1274⟩,⟨Z2249,(R Z5850 u106 106),Z2249,Z2249⟩,⟨Z3071,Z6600,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4356,(R Z7531 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1515,(R Z5326 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2522 49),(R Z6056 u28 28),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3218,Z6768,Z3218,Z3218⟩⟩,⟨⟨(R u110 Z716 110),Z4802,Z7717,(R u110 Z716 110)⟩,⟨Z1885,Z5452,Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6260,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3351,(R Z6949 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3649,Z7132,(R (R Z164 u20 20) u36 36)⟩,⟨Z1063,(R Z4958 u76 76),Z1063,Z1063⟩,⟨Z2108,Z5751,Z2108,Z2108⟩,⟨(R u49 Z2929 49),Z6495,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z370,Z3859,Z7434,Z370⟩,⟨Z1341,Z5099,Z1341,Z1341⟩,⟨Z2295,Z5930,Z2295,Z2295⟩,⟨Z3108,Z6632,Z3108,Z3108⟩⟩,⟨⟨Z567,Z4680,(R Z7567 u28 28),Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5361 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6079,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),Z6815,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4839 u36 36) u100 100),Z7768,(R u79 Z746 79)⟩,⟨(R u102 Z1956 102),(R Z5481 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2774 u38 38),Z6314,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3437,Z6982,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7065,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4879,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,Z5605,Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R Z6366 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,Z7305,(R u65 Z237 65)⟩,⟨Z1153,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1153,Z1153⟩,⟨(R Z2159 u46 46),(R (R Z5780 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u26 Z2981 26),Z6544,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3976 u76 76),(R Z7499 u88 88),(R u1 Z415 1)⟩,⟨Z1469,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1469,Z1469⟩,⟨Z2401,Z5994,Z2401,Z2401⟩,⟨(R u63 Z3137 63),Z6684,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4749 u76 76),(R Z7650 u28 28),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5393 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6121 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3268 63),Z6877,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R Z7088 u88 88),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z4903,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2039,Z5660,Z2039,Z2039⟩,⟨Z2872,Z6408,Z2872,Z2872⟩⟩,⟨⟨(R u102 Z286 102),Z3765,Z7343,(R u102 Z286 102)⟩,⟨Z1197,(R Z5043 u76 76),Z1197,Z1197⟩,⟨Z2225,Z5832,Z2225,Z2225⟩,⟨(R u63 Z3035 63),Z6571,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z463,(R Z4128 u86 86),(R Z7517 u88 88),Z463⟩,⟨Z1503,Z5188,Z1503,Z1503⟩,⟨(R u110 Z2492 110),Z6030,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R Z3201 u46 46),Z6721,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4787 u86 86),(R Z7685 u28 28),(R Z696 u46 46)⟩,⟨Z1783,(R Z5417 u86 86),Z1783,Z1783⟩,⟨Z2678,Z6163,Z2678,Z2678⟩,⟨(R u127 Z3300 127),Z6921,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7115 u28 28),(R u65 Z116 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z4944 u76 76) u86 86),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2076,(R (R Z5716 u36 36) u100 100),Z2076,Z2076⟩,⟨Z2902,(R Z6464 u28 28),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R (R Z7399 u28 28) u88 88),(R u79 Z343 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5084 u86 86),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2258,Z5858,Z2258,Z2258⟩,⟨Z3088,Z6607,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4516 u36 36) u100 100),(R Z7545 u88 88),(R u15 Z513 15)⟩,⟨(R u26 Z1519 26),(R Z5344 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2527 113),Z6062,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u110 Z3222 110),Z6782,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z727 15),Z4809,Z7746,(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),Z5458,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2731 113),Z6284,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3359,(R Z6957 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3666,Z7144,(R u84 Z179 84)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4963 u76 76),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2125,(R (R Z5764 u36 36) u100 100),Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6510,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z380,Z3864,Z7442,Z380⟩,⟨Z1370,(R (R Z5117 u36 36) u100 100),Z1370,Z1370⟩,⟨(R Z2317 u46 46),Z5956,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3112,Z6643,Z3112,Z3112⟩⟩,⟨⟨Z587,Z4716,Z7583,Z587⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5366 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),Z6090,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3251 127),(R Z6824 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4847,Z7826,(R u79 Z750 79)⟩,⟨(R u102 Z1960 102),(R Z5490 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2778 u38 38),Z6324,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3454,Z6990,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R Z7070 u28 28),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z4886 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2010,(R (R Z5614 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u127 Z2841 127),(R Z6380 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z249,Z3733,(R Z7310 u88 88),Z249⟩,⟨Z1171,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1171,Z1171⟩,⟨Z2192,(R (R Z5784 u36 36) u100 100),Z2192,Z2192⟩,⟨Z3002,Z6551,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z434 65),Z4044,(R (R Z7503 u28 28) u88 88),(R u65 Z434 65)⟩,⟨Z1479,(R (R Z5155 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6002,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3153 127),Z6703,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4755,(R Z7662 u28 28),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5399 u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6130,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3272 63),Z6885,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3578,(R Z7093 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 Z950 84),(R Z4910 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5671 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2878,Z6428,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z302 15),Z3774,Z7350,(R u15 Z302 15)⟩,⟨(R Z1205 u20 20),(R Z5051 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2238,(R Z5839 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3050 127),Z6580,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4272 u86 86),(R Z7522 u88 88),(R u26 Z473 26)⟩,⟨(R u26 Z1507 26),(R Z5315 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2509 49),Z6040,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3210,(R Z6734 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z705,(R (R Z4792 u86 86) u106 106),Z7692,Z705⟩,⟨(R Z1789 u36 36),Z5439,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2686 84),Z6168,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3319,(R Z6934 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7119,(R u65 Z127 65)⟩,⟨Z1023,(R (R Z4948 u76 76) u86 86),Z1023,Z1023⟩,⟨Z2089,(R Z5737 u106 106),Z2089,Z2089⟩,⟨(R Z2909 u88 88),(R Z6476 u28 28),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z354,Z3831,(R Z7408 u88 88),Z354⟩,⟨(R u26 Z1295 26),Z5089,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2266 u36 36),Z5870,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R Z3096 u28 28),Z6618,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4580 u36 36) u100 100),(R Z7551 u88 88),(R u15 Z524 15)⟩,⟨Z1536,(R Z5349 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6067,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),(R Z6795 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4827,Z7753,(R u15 Z732 15)⟩,⟨(R u102 Z1901 102),Z5462,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),Z6291,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3378,(R Z6971 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3686,Z7155,(R u1 Z199 1)⟩,⟨Z1079,(R (R Z4984 u76 76) u106 106),Z1079,Z1079⟩,⟨(R Z2134 u106 106),(R (R (R Z5768 u36 36) u100 100) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),Z6524,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z394,Z3874,Z7481,Z394⟩,⟨Z1389,(R (R Z5128 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u110 Z2327 110),Z5970,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3116,Z6648,Z3116,Z3116⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z4735 u76 76) u86 86),Z7631,(R Z591 u28 28)⟩,⟨(R Z1628 u28 28),(R Z5370 u86 86),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6095,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3255 127),Z6836,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4854,Z7836,(R u79 Z754 79)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z5495,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u102 Z2787 102),Z6340,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3460,Z7020,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z7030,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R (R Z4860 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1969 102),Z5504,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2801 u86 86),(R (R Z6354 u28 28) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z212 1),Z3696,Z7164,(R u1 Z212 1)⟩,⟨Z1090,(R Z4999 u76 76),Z1090,Z1090⟩,⟨Z2144,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2144,Z2144⟩,⟨Z2961,Z6535,Z2961,Z2961⟩⟩,⟨⟨(R Z403 u88 88),Z3879,(R Z7490 u88 88),(R Z403 u88 88)⟩,⟨Z1427,(R (R Z5138 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5980,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3121,Z6664,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7638 u28 28),(R u15 Z630 15)⟩,⟨Z1645,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1645,Z1645⟩,⟨(R u49 Z2595 49),Z6106,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3260 127),Z6860,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,Z7081,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4895,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,Z5647,Z2024,Z2024⟩,⟨(R u127 Z2852 127),(R Z6393 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3758,(R Z7317 u88 88),(R Z270 u38 38)⟩,⟨Z1184,(R Z5035 u76 76),Z1184,Z1184⟩,⟨Z2212,(R Z5817 u106 106),Z2212,Z2212⟩,⟨(R (R Z3016 u90 90) u106 106),Z6562,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4077 u76 76),(R (R Z7509 u28 28) u88 88),(R u65 Z447 65)⟩,⟨Z1495,(R Z5174 u106 106),Z1495,Z1495⟩,⟨Z2454,Z6019,Z2454,Z2454⟩,⟨(R u127 Z3165 127),Z6711,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z682,(R Z4761 u106 106),(R Z7671 u28 28),Z682⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5406 u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2652,Z6140,Z2652,Z2652⟩,⟨(R u127 Z3293 127),Z6894,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R Z7107 u28 28),(R u1 Z89 1)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z4918 u76 76),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u102 Z2060 102),(R (R Z5709 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2885,Z6447,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z320 15),Z3800,Z7381,(R u15 Z320 15)⟩,⟨(R u26 Z1242 26),(R Z5073 u86 86),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2245,(R Z5847 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3062 127),Z6595,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4312 u86 86),(R Z7528 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1512 26),(R Z5323 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2518 49),(R Z6048 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u110 Z3215 110),Z6746,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u110 Z713 110),(R Z4798 u86 86),Z7710,(R u110 Z713 110)⟩,⟨(R Z1815 u100 100),(R (R Z5444 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2701 49),(R Z6248 u28 28),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3325,(R Z6946 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z146,Z3644,Z7126,Z146⟩,⟨Z1046,(R Z4954 u76 76),Z1046,Z1046⟩,⟨Z2104,Z5748,Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R Z6491 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z365,Z3848,(R Z7429 u28 28),Z365⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5095 u106 106),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5883,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3105,Z6627,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z556 79),(R Z4661 u106 106),(R Z7564 u88 88),(R u79 Z556 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5356 u86 86) u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),Z6074,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),(R Z6803 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4835,Z7762,(R u79 Z743 79)⟩,⟨(R u102 Z1953 102),(R (R Z5470 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2755,Z6308,Z2755,Z2755⟩,⟨Z3432,(R Z6979 u28 28),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7054 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R (R Z4865 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1978,(R (R Z5588 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u63 Z2814 63),(R Z6362 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,Z7171,(R u65 Z226 65)⟩,⟨(R Z1102 u18 18),(R Z5009 u76 76),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2151,(R (R Z5777 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u26 Z2972 26),Z6540,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R Z7495 u88 88),(R u1 Z408 1)⟩,⟨Z1447,Z5145,Z1447,Z1447⟩,⟨(R u110 Z2390 110),Z5990,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3127 63),Z6672,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4746 u76 76),(R Z7646 u28 28),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6115 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3265 63),Z6867,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R Z7085 u88 88),(R u1 Z42 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z4900,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2029,(R (R Z5653 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2866,(R Z6400 u88 88),Z2866,Z2866⟩⟩,⟨⟨Z275,Z3762,(R Z7334 u28 28),Z275⟩,⟨Z1191,(R (R Z5039 u76 76) u106 106),Z1191,Z1191⟩,⟨Z2219,(R Z5821 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3025 63),Z6567,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,(R Z4089 u76 76),(R Z7513 u88 88),Z455⟩,⟨Z1500,Z5179,Z1500,Z1500⟩,⟨(R Z2478 u46 46),Z6024,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3195,(R Z6717 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z693 u46 46),Z4766,(R Z7679 u28 28),(R Z693 u46 46)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5414 u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6152,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨(R u127 Z3297 127),Z6917,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R Z7111 u28 28),(R u1 Z103 1)⟩,⟨(R u84 Z1005 84),(R (R Z4940 u76 76) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u102 Z2070 102),(R (R Z5713 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2896,(R Z6455 u28 28),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z335 79),Z3816,Z7396,(R u79 Z335 79)⟩,⟨Z1280,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1280,Z1280⟩,⟨Z2252,(R Z5851 u106 106),Z2252,Z2252⟩,⟨Z3073,Z6602,Z3073,Z3073⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4364,(R Z7538 u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1516,(R Z5340 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6058,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u110 Z3219 110),Z6777,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4803 u36 36) u100 100),Z7726,(R u110 Z717 110)⟩,⟨Z1886,(R (R Z5454 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u49 Z2717 49),Z6272,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3352,(R Z6950 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3661,Z7134,(R (R Z165 u20 20) u36 36)⟩,⟨Z1064,(R (R Z4959 u76 76) u106 106),Z1064,Z1064⟩,⟨Z2109,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2109,Z2109⟩,⟨(R u49 Z2930 49),Z6496,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z372,Z3860,Z7435,Z372⟩,⟨(R Z1364 u28 28),Z5100,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z5942,Z2313,Z2313⟩,⟨Z3109,Z6635,Z3109,Z3109⟩⟩,⟨⟨Z576,Z4681,(R Z7573 u28 28),Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5362 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6080,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),Z6817,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4842 u106 106),Z7796,(R u79 Z747 79)⟩,⟨(R u102 Z1957 102),Z5484,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2775,Z6318,Z2775,Z2775⟩,⟨Z3445,Z6983,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7066,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),Z4880,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2002,(R (R Z5609 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R Z6370 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R Z7307 u88 88),(R u65 Z239 65)⟩,⟨Z1154,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1154,Z1154⟩,⟨(R Z2162 u46 46),(R (R Z5781 u36 36) u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u26 Z2984 26),Z6546,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z423 1),Z3980,(R Z7500 u88 88),(R u1 Z423 1)⟩,⟨Z1470,(R (R Z5152 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5996,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),Z6687,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4750 u76 76),(R Z7651 u28 28),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5395 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6123 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3269 63),Z6881,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3572,(R Z7089 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z941 u20 20),(R (R Z4905 u76 76) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2040,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2040,Z2040⟩,⟨Z2874,Z6410,Z2874,Z2874⟩⟩,⟨⟨(R u102 Z288 102),Z3767,Z7344,(R u102 Z288 102)⟩,⟨Z1198,(R Z5045 u76 76),Z1198,Z1198⟩,⟨Z2229,Z5833,Z2229,Z2229⟩,⟨(R u63 Z3037 63),Z6574,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z465 26),Z4180,(R Z7519 u88 88),(R u26 Z465 26)⟩,⟨Z1504,Z5190,Z1504,Z1504⟩,⟨(R u110 Z2493 110),Z6031,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R Z3203 u46 46),Z6726,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4788 u86 86),(R Z7686 u28 28),(R Z697 u46 46)⟩,⟨(R Z1786 u36 36),Z5432,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2680 84),Z6164,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3316,Z6929,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7116 u28 28),(R u65 Z117 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R Z2081 u100 100),Z5729,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2906,(R Z6467 u28 28),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z344 79),Z3828,(R Z7400 u88 88),(R u79 Z344 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5085 u86 86),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2261,Z5859,Z2261,Z2261⟩,⟨(R Z3093 u28 28),Z6608,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z517 15),Z4548,(R Z7546 u88 88),(R u15 Z517 15)⟩,⟨Z1520,(R (R Z5345 u86 86) u106 106),Z1520,Z1520⟩,⟨(R u113 Z2528 113),Z6063,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u110 Z3223 110),Z6791,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z728 15),Z4810,Z7749,(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),Z5459,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2732 113),Z6286,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3372,(R Z6958 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3670,Z7149,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4964 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2130 u106 106),(R (R Z5765 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),Z6512,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z386,Z3866,Z7451,Z386⟩,⟨Z1371,(R Z5120 u106 106),Z1371,Z1371⟩,⟨(R Z2318 u46 46),Z5960,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3113,Z6644,Z3113,Z3113⟩⟩,⟨⟨(R Z588 u28 28),Z4724,Z7596,(R Z588 u28 28)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5367 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z6091,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3252 127),(R Z6827 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4849 u36 36) u100 100),Z7830,(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z5491 u106 106),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2779 u38 38),Z6328,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3455,Z6998,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3539,Z7071,(R u65 Z30 65)⟩,⟨(R u79 Z792 79),(R Z4887 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2013,(R (R Z5615 u36 36) u100 100),Z2013,Z2013⟩,⟨(R u127 Z2846 127),(R Z6384 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z258,Z3735,(R Z7311 u88 88),Z258⟩,⟨(R Z1176 u88 88),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2193,(R (R Z5785 u36 36) u100 100),Z2193,Z2193⟩,⟨(R Z3012 u106 106),Z6552,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4049 u76 76),(R (R Z7504 u28 28) u88 88),(R u65 Z437 65)⟩,⟨Z1480,(R (R Z5156 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6003,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3154 127),Z6704,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4756,(R Z7664 u28 28),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5400 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6131,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3273 63),(R Z6887 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3579,(R Z7094 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 Z951 84),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5700,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2881,Z6432,Z2881,Z2881⟩⟩,⟨⟨(R u15 Z308 15),Z3793,Z7351,(R u15 Z308 15)⟩,⟨(R Z1207 u20 20),(R Z5052 u76 76),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2240,(R Z5840 u106 106),Z2240,Z2240⟩,⟨(R u127 Z3051 127),Z6584,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z474,(R (R (R Z4273 u36 36) u86 86) u100 100),(R Z7523 u88 88),Z474⟩,⟨Z1508,(R Z5316 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2510 49),Z6042,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u110 Z3211 110),(R Z6736 u28 28),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4793 u86 86),Z7694,(R u110 Z707 110)⟩,⟨Z1808,Z5440,Z1808,Z1808⟩,⟨(R u84 Z2688 84),(R Z6238 u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3320,Z6935,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7120,(R u65 Z128 65)⟩,⟨Z1025,(R (R Z4949 u76 76) u86 86),Z1025,Z1025⟩,⟨Z2090,Z5740,Z2090,Z2090⟩,⟨(R Z2910 u88 88),(R Z6482 u28 28),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z356,Z3832,(R Z7409 u88 88),Z356⟩,⟨(R u26 Z1298 26),Z5090,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2274,Z5871,Z2274,Z2274⟩,⟨(R Z3097 u28 28),Z6619,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4585 u36 36) u100 100),(R Z7555 u88 88),(R u15 Z531 15)⟩,⟨Z1542,(R Z5350 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2534 113),Z6068,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3235 63),(R Z6796 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4828 u36 36) u100 100),Z7754,(R u15 Z734 15)⟩,⟨Z1911,Z5463,Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6292,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3380,(R Z6972 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3689,Z7156,(R u1 Z200 1)⟩,⟨Z1080,(R Z4988 u76 76),Z1080,Z1080⟩,⟨Z2135,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6528,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z397,Z3875,Z7482,Z397⟩,⟨Z1390,(R Z5131 u106 106),Z1390,Z1390⟩,⟨Z2347,(R Z5973 u88 88),Z2347,Z2347⟩,⟨Z3117,Z6651,Z3117,Z3117⟩⟩,⟨⟨Z618,(R Z4736 u76 76),Z7632,Z618⟩,⟨(R Z1629 u28 28),(R Z5371 u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2575 113),Z6096,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3256 127),Z6837,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4855,Z7846,(R u79 Z755 79)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z5496,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z2790,Z6342,Z2790,Z2790⟩,⟨Z3462,Z7021,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35590 ok35590)
