import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s30085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309875) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 1080976073842098252) (lf 56628540203047) (lf 56628540203047)) (node (lf 581641) (lf 819754093865517108) (lf 581641) (lf 581641)) (node (lf 16980484325) (lf 127552476479496) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 1974417) (lf 79170474672144) (lf 1974417) (lf 1974417)) (node (lf 925713) (lf 9298023806540972556346) (lf 925713) (lf 925713)) (node (lf 139104933028021) (lf 8560136008302017871892) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161240211) (lf 927831143905607708) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508519) (lf 963856087935942684) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139035) (lf 9298122896727891165262) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 8117333095634495160358) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 878301994975412276) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221977629) (lf 963869282075574312) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 15570821224) (lf 7852564517) (lf 7852564517)) (node (lf 2105597) (lf 108863999754296) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 119857706909780) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455051) (lf 9298023803242437673012) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194287) (lf 6567788564747913576460) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246859) (lf 3506557) (lf 10537246859) (lf 10537246859)) (node (lf 102816619585683) (lf 7084369458605781860368) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369429) (lf 8043699256020504772672) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 828753594659684388) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626117) (lf 98960543219752) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 9150566962934502342742) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 9002839861568947552294) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121508719730843) (lf 918841538581725238) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138589) (lf 1080966172666970152) (lf 106115557138589) (lf 106115557138589)) (node (lf 16577781927) (lf 8117197971152999383048) (lf 16577781927) (lf 16577781927)) (node (lf 3408135) (lf 127555966140476) (lf 3408135) (lf 3408135)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 1135024766928781398) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241755149) (lf 8855401024664405458996) (lf 6241755149) (lf 6241755149)) (node (lf 1153054011731837160) (lf 129751768203276) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 107212047712272) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 9298023783451228373008) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 9150548936441364922432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643491687329514818043960) (lf 972875381952888868) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10134659209) (lf 119857706909736) (lf 10134659209) (lf 10134659209)) (node (lf 12416639157) (lf 9298023790048298139676) (lf 12416639157) (lf 12416639157)) (node (lf 17181671640) (lf 9127583752) (lf 17181671640) (lf 17181671640)) (node (lf 9445872513899808129212) (lf 8560262118987189125158) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778263) (lf 918841538850160698) (lf 778263) (lf 778263)) (node (lf 1564859) (lf 117653516222504) (lf 1564859) (lf 1564859)) (node (lf 136355549880550) (lf 1044909887320260616) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391773) (lf 134153707094086) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 6862891436130552741904) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717255) (lf 7896125297933001785398) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 8117315071340380995604) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 1080971122617221136) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025331) (lf 1116971880478834704) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901717) (lf 8043744298613848326220) (lf 8120901717) (lf 8120901717)) (node (lf 136904835801273) (lf 14496235556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3959660571) (lf 927848737299611694) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 8043744272225569259548) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 11946156082) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 8707691962986127622194) (lf 2105535) (lf 2105535))) (node (node (lf 352291) (lf 105558753960000) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 9150395804158429397038) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 97865662087176) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375401) (lf 134155183489116) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 1135019269370642508) (lf 127005875364007) (lf 127005875364007)) (node (lf 860249) (lf 7527109350565335220276) (lf 860249) (lf 860249)) (node (lf 1957999) (lf 8560262102494514708488) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 1134986279256391696) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222141603906) (lf 9150503897146556252218) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863540) (lf 115458653700116) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46732801187861) (lf 963859940924637212) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1134992876326158364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020867820241050) (lf 9298239990318203011150) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2072701) (lf 6936777503711955402790) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 963869287243235380) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658630518499585720348) (lf 1135006070465789992) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 134156258181349) (lf 16376127604) (lf 134156258181349) (lf 134156258181349)) (node (lf 17249018049) (lf 120958627840056) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 131954482479188) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043708269824413548682) (lf 8855355988668131672116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 7453232280287582666764) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279629) (lf 3408255) (lf 10537279629) (lf 10537279629)) (node (lf 8929043885775664726162) (lf 9297978747454954586128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672078421) (lf 927847081992372288) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781975) (lf 972868784883023908) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175943) (lf 102265520603176) (lf 3691175943) (lf 3691175943)) (node (lf 31339772813353) (lf 7084387479601361141788) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 9298276023513268551766) (lf 16980353243) (lf 16980353243)) (node (lf 139105067049149) (lf 8560136018197622521894) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730829) (lf 107214598209590) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 927847081589604392) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258153) (lf 6567707497755597504520) (lf 7047258153) (lf 7047258153)) (node (lf 3178765) (lf 8117477222917199183932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3490133) (lf 2617434119) (lf 2617434119)) (node (lf 15772115115) (lf 1135026963804553306) (lf 15772115115) (lf 15772115115)) (node (lf 121509793849485) (lf 9150666023434607001652) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986896947) (lf 828743699055018004) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 819744752043212816) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 8855355968876922372112) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415303) (lf 9298239982621621616704) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554777) (lf 12348489764) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14563860617) (lf 136350381572136) (lf 14563860617) (lf 14563860617)) (node (lf 16711622839) (lf 8855355975473992138780) (lf 16711622839) (lf 16711622839)) (node (lf 2097368) (lf 9396019212) (lf 2097368) (lf 2097368)) (node (lf 1056887) (lf 9003056034351061729318) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 981886984287633466) (lf 1269903) (lf 1269903)) (node (lf 70922862567481) (lf 138546787287080) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449960491) (lf 6567788562548890320904) (lf 7449960491) (lf 7449960491)) (node (lf 3522845) (lf 129755928952906) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452175) (lf 702640712344371216) (lf 11745452175) (lf 11745452175)) (node (lf 130855776895118) (lf 9298086854736732602422) (lf 130855776895118) (lf 130855776895118)) (node (lf 68727597867093) (lf 6936741465019331723284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 1135014318145765392) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447573) (lf 9150548910053085855760) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040025) (lf 9150566957436944203852) (lf 2040025) (lf 2040025)) (node (lf 9187586568371679461560) (lf 1044943972181000228) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361555) (lf 107214061338670) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 9150566931048665137180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 12617244732) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 108863597101106) (lf 2023663) (lf 2023663))) (node (node (lf 1466531) (lf 981891934036115520) (lf 1466531) (lf 1466531)) (node (lf 5839118407) (lf 864786791604420654) (lf 5839118407) (lf 5839118407)) (node (lf 13429788193594314408012) (lf 8560117987306438590472) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162411) (lf 7748542346939895201862) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 1080977171206242382) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 9297996781644673400884) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 666609713080860684) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559947) (lf 3506553) (lf 15944059559947) (lf 15944059559947)) (node (lf 92484965266054652776169490) (lf 7527082309176361648144) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020456222074355730) (lf 8043744288718243676218) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 129752305074196) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 1080953531236483100) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669491) (lf 6862999529118679597084) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294605) (lf 1117010363385823316) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366077) (lf 8560090982201348735014) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127537679366701088780) (lf 1116991671687872547) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 100061195714600) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 1062968266563772504) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 8560235107285029503032) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440712) (lf 138549404860500) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679437) (lf 8855364995867386429492) (lf 1679437) (lf 1679437)) (node (lf 7584194665) (lf 8707664920497642422284) (lf 7584194665) (lf 7584194665))) (node (node (lf 13758472325) (lf 10939293736) (lf 13758472325) (lf 13758472325)) (node (lf 33538930286643) (lf 9297996761853464100880) (lf 33538930286643) (lf 33538930286643)) (node (lf 12544308438262711230546) (lf 9298086860234290741312) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 1098969576328445988) (lf 2039929) (lf 2039929))) (node (node (lf 1237127) (lf 112163272884264) (lf 1237127) (lf 1237127)) (node (lf 66524279136297) (lf 8855274910680699322396) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 9298276037806919712880) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653533) (lf 115459861659686) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282651873420) (lf 1080963977066709046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091037) (lf 1135012667535654952) (lf 16980091037) (lf 16980091037)) (node (lf 8121032745) (lf 9002677715489687502856) (lf 8121032745) (lf 8121032745)) (node (lf 3408145) (lf 9002983988851651575868) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 1941675) (lf 1135039058432458864) (lf 1941675) (lf 1941675)) (node (lf 129756131049612) (lf 7527109351664846848054) (lf 129756131049612) (lf 129756131049612)) (node (lf 16846332147) (lf 972858889278357524) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 878307490117713936) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 7896134284241535614992) (lf 33538661720085) (lf 33538661720085)) (node (lf 972895731106496662) (lf 8855365009061525962828) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956283625) (lf 909830483788398628) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14564139157) (lf 810743601377476654) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 7896134290838605381660) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 778276) (lf 942187) (lf 942187)) (node (lf 1007711) (lf 101166478721066) (lf 1007711) (lf 1007711))) (node (node (lf 1564815) (lf 1116994973108994106) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601568) (lf 1080983764853276712) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 8117315064743311228936) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 127557442535506) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 9297861653864642740240) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583948877) (lf 8855401025763917086774) (lf 7583948877) (lf 7583948877)) (node (lf 68727329300533) (lf 7305712375291212873748) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 5570453523) (lf 5570453523)) (node (lf 846777897163571348) (lf 9150666003643397701648) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 104576584825608357357961242) (lf 963883575726997582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1044956066809085988) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 981891932828155950) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 864786790262095912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 13557555274) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 9002902918560800620594) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274414891845003001860) (lf 1116999922857476160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173319) (lf 963865983540953134) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175177963) (lf 8117414143935113560072) (lf 16175177963) (lf 16175177963)) (node (lf 3326251) (lf 9002984000946279481426) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 1135020366734786638) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 7896071253637961613364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449731119) (lf 846753699786424332) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619602099) (lf 8043591143241168617488) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970752647314) (lf 9298276008120105762874) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 9002983966861419020308) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 1134996726765027356) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 8855247889082935050268) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 1117024657037197396) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419772) (lf 101166210285606) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186389) (lf 837769597188259894) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021045) (lf 1135007169977434152) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638257831) (lf 630578717038575624) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 111063291478076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 1080981571400237142) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625469003) (lf 981883680853753908) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194345) (lf 115458116829196) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301739535) (lf 10939433027) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834789) (lf 7896071233846752313360) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 1116998268757901376) (lf 65426781003799) (lf 65426781003799)) (node (lf 66527500640313) (lf 828760191729549348) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 10939433000) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 864776895999770652) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 1564767) (lf 778331) (lf 778331)) (node (lf 139104127525053) (lf 129753513033766) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221207) (lf 1135014320695902262) (lf 221207) (lf 221207)) (node (lf 516155) (lf 1117004865827602472) (lf 516155) (lf 516155)) (node (lf 1117024664621465828) (lf 828737101985251336) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277077) (lf 118760544075846) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 1941645) (lf 702640709391581200) (lf 1941645) (lf 1941645)) (node (lf 5302214727) (lf 8855301946572114755638) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 6567788569145960087572) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 107212048072720) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93091568025198314593337380) (lf 9298086833846011674640) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 981896874993287244) (lf 1777753) (lf 1777753)) (node (lf 136905641238713) (lf 1098981670956531748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118759605059732) (lf 864786796906020910) (lf 118759605059732) (lf 118759605059732)) (node (lf 32439015923739) (lf 981870486714220572) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 1098969576328912934) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 111062083518506) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 918841539252813888) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 1135043453861691432) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 93467615510536) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 127557845188696) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885902347) (lf 3482023) (lf 2885902347) (lf 2885902347)) (node (lf 1974447) (lf 837748699420753936) (lf 1974447) (lf 1974447)) (node (lf 7583948817) (lf 7527136375461634375738) (lf 7583948817) (lf 7583948817)) (node (lf 112434676543674628493180980) (lf 6936804515414115024916) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161191059) (lf 837759151358033948) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520925844) (lf 837755296490520604) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 138003542139091) (lf 1135020364117213262) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 6789167522324991524902) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 1135002774548742190) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 837768490630152232) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 14497079384) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 7969840217733447778360) (lf 8658034753) (lf 8658034753))) (node (node (lf 25841275035655) (lf 112161125466188) (lf 25841275035655) (lf 25841275035655)) (node (lf 1035945575395639430) (lf 1135002771931168814) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 111059801817096) (lf 16175177957) (lf 16175177957)) (node (lf 3522863) (lf 9003074078436385194076) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 155653) (lf 155653)) (node (lf 56628003266567) (lf 1117004868713644108) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047159879) (lf 9150404814656219037748) (lf 7047159879) (lf 7047159879)) (node (lf 15906676941) (lf 129751499767816) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 3342709) (lf 13624254603) (lf 13624254603)) (node (lf 16174817425) (lf 963849490866176016) (lf 16174817425) (lf 16174817425)) (node (lf 1513271052682756112) (lf 918836584202731578) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 139104664461493) (lf 9002857866071852417044) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161436819) (lf 927848736091652124) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 981870486713860124) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 9150566958536455831630) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 8560054953404329705510) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477269) (lf 837768497676632116) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311925) (lf 981883680853491752) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906709733) (lf 15570108511) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 111063023042616) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 119859854393428) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314800843) (lf 7600977391653600460852) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 6789149493632830849036) (lf 16040943823) (lf 16040943823))) (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 133603213631667) (lf 7600878292670588829712) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 8855355995265201438784) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 846767993437601828) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733704834072708) (lf 107214463729704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 7527091322972686172188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 9298140915524447191126) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067245789) (lf 103365233573926) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386137229) (lf 927841589735833654) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472885) (lf 1116994970222805032) (lf 139101174472885) (lf 139101174472885)) (node (lf 15503777959) (lf 8559919828922833928200) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 129754989428796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 81373256810629) (lf 3342675) (lf 81373256810629) (lf 81373256810629)) (node (lf 12550791339) (lf 1080983768276009050) (lf 12550791339) (lf 12550791339)) (node (lf 7315496973) (lf 9150548929844295155764) (lf 7315496973) (lf 7315496973)) (node (lf 1990771) (lf 134149814779916) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 7600977371862391160848) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748167) (lf 9298122889031309770816) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 1044932977064558628) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416376981) (lf 119859854393384) (lf 12416376981) (lf 12416376981)) (node (lf 136901614297269) (lf 7600977378459460927516) (lf 136901614297269) (lf 136901614297269)) (node (lf 1802456) (lf 1044909887320481800) (lf 1802456) (lf 1802456)) (node (lf 9335178535360133824700) (lf 8560280133385698639910) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 778255) (lf 927848738104918074) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 119852807913512) (lf 1564855) (lf 1564855)) (node (lf 136355549880548) (lf 1062924286098178056) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440925) (lf 115462277578826) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 7084252365015470014480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813078204559) (lf 9150503894947532996662) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 8560036929110215540756) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79724123619464) (lf 1116982327450206224) (lf 79724123619464) (lf 79724123619464)) (node (lf 103915996995733) (lf 1134986279256752144) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711885015) (lf 8855401037858544992332) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 15570108452) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107144219) (lf 95663149137955) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 8855401011470265925660) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 12819300408) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 9002839868166017318962) (lf 2056439) (lf 2056439))) (node (node (lf 417827) (lf 107215269298240) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 819750795330633774) (lf 1663171) (lf 1663171)) (node (lf 68727060930637) (lf 8560090965708674318344) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424553) (lf 129757942218856) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 127005338427527) (lf 113262784577614) (lf 127005338427527) (lf 127005338427527)) (node (lf 729097) (lf 837768492375031860) (lf 729097) (lf 729097)) (node (lf 7584211047) (lf 8560280116893024223240) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 3424633) (lf 13624369291) (lf 13624369291)) (node (lf 32439284424723) (lf 783705505637187600) (lf 32439284424723) (lf 32439284424723)) (node (lf 102157552558725185994768402) (lf 9298077849736501100602) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498612) (lf 118757188632596) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46732801122309) (lf 963877533110681628) (lf 46732801122309) (lf 46732801122309)) (node (lf 93696104730989123407855638) (lf 7527055294175667142684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820175514) (lf 9298276019115222040654) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 70926889558125) (lf 97867675353126) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569877) (lf 963877534721294388) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900736126696767540) (lf 837769590141796392) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7986815079) (lf 16375513183) (lf 7986815079) (lf 7986815079)) (node (lf 2105585) (lf 127555697705016) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 136347495596067) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8634004080183119200394) (lf 9150503893848021368884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 8560036924712169029644) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929061900174174208146) (lf 7084387473004291375120) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133264076821) (lf 7896134310629814681664) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 990883183660941348) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 105564055535656) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136309) (lf 7527109337371195686940) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 9150666044325327929434) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719085) (lf 8707709970787567370278) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 846763051944411276) (lf 963877534855512118) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 105558753935400) (lf 12685058205) (lf 12685058205)) (node (lf 8121098345) (lf 6936642379230459625480) (lf 8121098345) (lf 8121098345)) (node (lf 3244301) (lf 8560199080687033729084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 1135026965952036954) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 9298239976024551850036) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255332403) (lf 846758097832935444) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 9150503874056812068880) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 9298276011418640646208) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 1044936275599491108) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14564139159) (lf 136352529055784) (lf 14564139159) (lf 14564139159)) (node (lf 12953526453) (lf 9150503880653881835548) (lf 12953526453) (lf 12953526453)) (node (lf 876645) (lf 12819005460) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 9003074048749571244070) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 981891933633462330) (lf 1564827) (lf 1564827)) (node (lf 11806208975238779568160) (lf 981902372551442472) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255266859) (lf 6789149491433807593480) (lf 8255266859) (lf 8255266859)) (node (lf 3359007) (lf 134153975529546) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907719) (lf 3178861) (lf 9731907719) (lf 9731907719)) (node (lf 16040452267) (lf 7895909104260166680592) (lf 16040452267) (lf 16040452267)) (node (lf 130855776862350) (lf 1080963973643927606) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727597867061) (lf 6789203541226405904404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 89620666974236) (lf 5570207763) (lf 5570207763)) (node (lf 134702859493557) (lf 9298122862643030704144) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794139) (lf 9150666036628746534988) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 1098987168514752548) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537361547) (lf 963865988708352046) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 9150666010240467468316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 990895278490615868) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 115460666966066) (lf 2023615) (lf 2023615))) (node (node (lf 10773132748219717271556) (lf 1080969474624847936) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630687883271) (lf 918829987132964910) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788191944845590604) (lf 103363220307976) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244331) (lf 8560235114981610897478) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 1080977173353726030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033081294923) (lf 7527136372163099492404) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 6124985642184786214924) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944059559941) (lf 3539321) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031319406406334308386) (lf 7600869285471334072336) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970954113218) (lf 9298122885732774887482) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147507) (lf 134150351650836) (lf 8121147507) (lf 8121147507))) (node (node (lf 83418980840616371454885892) (lf 1080971123422527516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 7084360458003596869660) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 1135024762163740756) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329235005) (lf 8707664934791293583398) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 1116991671687995444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 963870381587218472) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040927463) (lf 1044956066809110620) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 8560262128882793775160) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378424328) (lf 138551552344148) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 6241755211) (lf 9150512901047276126260) (lf 6241755211) (lf 6241755211)) (node (lf 13577380161132323242088) (lf 101164465455116) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13758603405) (lf 95668450910254) (lf 13758603405) (lf 13758603405)) (node (lf 31339638579237) (lf 7527136352371890192400) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 963875879145603136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077785) (lf 828755793682972708) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1499287) (lf 113260637044776) (lf 1499287) (lf 1499287)) (node (lf 35737953542185) (lf 9150422815860589019164) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832738461) (lf 105015306608690) (lf 14832738461) (lf 14832738461)) (node (lf 141304224522429) (lf 118758396592166) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282651824268) (lf 1080971125167358006) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9298023808194401697948) (lf 927853678659469352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108807751488355205487820840) (lf 747672307484622856) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457297) (lf 8560280145480326545468) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 12684976269) (lf 1135039060579942512) (lf 12684976269) (lf 12684976269)) (node (lf 1062970472097464460) (lf 9297996782744185028662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 1044916484390027284) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 918823943845543952) (lf 1187857) (lf 1187857)) (node (lf 64325524299813) (lf 8043708236831480463376) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108004270019068054) (lf 9150512914241415659596) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956283609) (lf 990895278289027108) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14564139145) (lf 878300895061114926) (lf 14564139145) (lf 14564139145)) (node (lf 1116998273120780468) (lf 9150512887853136592924) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942147) (lf 12819152934) (lf 942147) (lf 942147)) (node (lf 974959) (lf 9002839863767970807850) (lf 974959) (lf 974959))) (node (node (lf 104463940632718) (lf 1135009371618508858) (lf 104463940632718) (lf 104463940632718)) (node (lf 11806492703664705568800) (lf 1117012562409111592) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 8560036922513145774088) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 129756465823826) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 783705503087001616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231057) (lf 9298122883533751631926) (lf 5302231057) (lf 5302231057)) (node (lf 68727329169461) (lf 7969795161945964691476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520925874) (lf 9298239956233342550032) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 104576584825608357357895706) (lf 981897974504915022) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1062977062656868388) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 1080959579020197934) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 95663149137960) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 13556768842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 9002983983354093436978) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773348927598900822020) (lf 1135012670153392192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575865442498) (lf 981880382318870574) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484331) (lf 8560136001704948105224) (lf 16980484331) (lf 16980484331)) (node (lf 3359023) (lf 9003002015344788996178) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 1135020368882270286) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 8043645206227906461748) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194347) (lf 9395535884) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 133602945179827) (lf 8855247882485865283600) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 7600977398250670227520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 9003056024455457079316) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 9150395794262824747036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 1135039055815114836) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 8117396146029278461990) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 864791194952532022) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107357) (lf 864793387331960872) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 6124949611188743929864) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 115461338054716) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 1117010366271782998) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132458688525) (lf 1080962874132299828) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177961) (lf 118756651761676) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154239495) (lf 136350381572163) (lf 3154239495) (lf 3154239495)) (node (lf 33538661834773) (lf 8043645186436697161744) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426780905495) (lf 1135012667535818816) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950943320) (lf 846774590507466788) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 13086916648) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617616424) (lf 7896071240443822080028) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778327) (lf 115461539487826) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 134151559610406) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 864793393975787578) (lf 221199) (lf 221199)) (node (lf 516151) (lf 1135019264605519912) (lf 516151) (lf 516151)) (node (lf 1117024664621465828) (lf 846751500763168776) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293461) (lf 120959567364166) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 129754989936780) (lf 6420169578360718196752) (lf 129754989936780) (lf 129754989936780)) (node (lf 7449731147) (lf 9150449851752004452406) (lf 7449731147) (lf 7449731147)) (node (lf 16846315731) (lf 6789149498030877360148) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 963877532305375248) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 963849490866536464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 1080976068271833164) (lf 5973401685) (lf 5973401685)) (node (lf 136905641107641) (lf 13288128548) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118759605059720) (lf 878307492130979886) (lf 118759605059720) (lf 118759605059720)) (node (lf 67623924949035) (lf 1080949679992766492) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 12819185706) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 127554758180906) (lf 2105595) (lf 2105595))) (node (node (lf 1335331) (lf 927848738507571264) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 6715425586424339398702) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 8560054936911655288840) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 134154915053656) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033517067) (lf 3539313) (lf 5033517067) (lf 5033517067)) (node (lf 16174669969) (lf 864770297587630096) (lf 16174669969) (lf 16174669969)) (node (lf 925773) (lf 864793388674187322) (lf 925773) (lf 925773)) (node (lf 139104933028083) (lf 101165002326036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 864776894657396764) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 8043744299713359953998) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 6936741474914936373286) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 1135014320159031342) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 864790088797028392) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 14496292952) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 8560136028093227171896) (lf 8657969217) (lf 8657969217))) (node (node (lf 56628003282983) (lf 112163272949836) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489704943750) (lf 6863008549512073887796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091597) (lf 115457848393736) (lf 139104396091597) (lf 139104396091597)) (lf 3162419))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 56628540137479) (lf 1117004870861127756) (lf 56628540137479) (lf 56628540137479)) (node (lf 5973270537) (lf 9297978767246163886132) (lf 5973270537) (lf 5973270537)) (node (lf 16980484301) (lf 134149546344456) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 131954281660560) (lf 1080943082922639376) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 7896125300132025040954) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 108861583835156) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7748434236364146507923) (lf 89620667334684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 1080949679992406044) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020867820241098) (lf 9298140911126400680014) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846119099) (lf 9002776811174164250662) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477261) (lf 864790095440904244) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 1080962874132037672) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 15839256684) (lf 16443580645) (lf 16443580645)) (node (lf 17249018097) (lf 115461069619256) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 57728185999397) (lf 131948912214051) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410416439435) (lf 918833285667848244) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 6936723446222775697420) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (node (lf 6863008549520194945170) (lf 819734302656217104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 9150503900445091135552) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 11140382756) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 100066497314856) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7896026204447548293148) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043788) (lf 9150666042126304673878) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 139105067245757) (lf 7453331373773036159014) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572181645) (lf 927848737836482614) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 1135009369000722472) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266164902) (lf 666607514057605128) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 134153036005436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 1080983770423492698) (lf 15772016811) (lf 15772016811)) (node (lf 59929625468941) (lf 8855419039062914973748) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 747678904554389524) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 810737552788455440) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286629) (lf 918813494458548240) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415315) (lf 8855419045659984740416) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 1098976173398310948) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14563860629) (lf 131952334995496) (lf 14563860629) (lf 14563860629)) (node (lf 12953526455) (lf 918820091528314908) (lf 12953526455) (lf 12953526455)) (node (lf 17181671640) (lf 1044940126038065160) (lf 17181671640) (lf 17181671640)) (node (lf 9445872510601273245884) (lf 9003001991155533185062) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86441664369572614215221262) (lf 102265520816186) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 131948912214056) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 1098953083654012936) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 120959835799626) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 7526974222785304559632) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130855776895174) (lf 927841584434233398) (lf 130855776895174) (lf 130855776895174)) (node (lf 68727329415253) (lf 8707610881700160389140) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 1116999919636250640) (lf 1204243) (lf 1204243)) (node (lf 134702859460787) (lf 8043744265628499492880) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777879) (lf 9150548943038434689100) (lf 1777879) (lf 1777879)) (node (lf 9445854497302812360888) (lf 15838576676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959644179) (lf 95668451049518) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 9150548916650155622428) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 12348809272) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 8560136024794692288562) (lf 2056431) (lf 2056431))) (node (node (lf 1368227) (lf 963877535526600768) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 837765193840148526) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 9002812823478508863496) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457321) (lf 134155988795496) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 963883583041880142) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 860169) (lf 8855274923874838855732) (lf 860169) (lf 860169)) (node (lf 7584211023) (lf 8707908112678497615880) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 9297942718657935556624) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438002440724053245970) (lf 9298086856935755857978) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980596) (lf 120956211920916) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182836931262867980292) (lf 981874339434151964) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 783712102706954268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020317460381850) (lf 981902372551442516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 70926889558077) (lf 7453286337776762372134) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51131384569869) (lf 981891933230809140) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900734477227950108) (lf 864791188308672552) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7047274535) (lf 1062964968028889170) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 129754720993336) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786378440740) (lf 136350381572180) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8634058123378647646346) (lf 9298077846437966217268) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 9002758782482003574796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13758505101) (lf 3506559) (lf 13758505101) (lf 13758505101)) (node (lf 8929061901273685835922) (lf 7527109330774125920272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610133) (lf 8855365002464456196160) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 1044926379994693668) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 105557613084712) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 837755298235498524) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766861) (lf 9298239996915272777818) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719069) (lf 9002857875967457067046) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990878240020267148) (lf 981884785264377910) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091061) (lf 1080969471201902632) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642281) (lf 81372987424776) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 8560235109484052758588) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (node (lf 1548459) (lf 1117024659922944112) (lf 1548459) (lf 1548459)) (node (lf 129757137707210) (lf 9298276004821570879540) (lf 129757137707210) (lf 129757137707210)) (node (lf 7718199347) (lf 9932406804) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 878304191582781456) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864357) (lf 9298077826646756917264) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415255) (lf 927853679062138956) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 1098979471933243428) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416360585) (lf 138549404860456) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184565) (lf 9298077833243826683932) (lf 136902151184565) (lf 136902151184565)) (node (lf 942181) (lf 9932890132) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 6789203553321033809962) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 1080966176089964602) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601592) (lf 1080981565829988392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 6936723444023752441864) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 118761349382226) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9731907717) (lf 3244397) (lf 9731907717) (lf 9731907717)) (node (lf 11745419407) (lf 8043483056850111528976) (lf 11745419407) (lf 11745419407)) (node (lf 1071970524325265550) (lf 1116992771199762486) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528306044981) (lf 6936777493816350752788) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3422740499) (lf 85766403588124) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025301) (lf 9150566924451595370512) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 9298239989218691383372) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854496202495295672) (lf 1044953867785797668) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550643867) (lf 963877534318641198) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 9298239962830412316700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 13289119814) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 127555295051826) (lf 1958079) (lf 1958079))) (node (node (lf 10773348927599102173218) (lf 1080971125838446656) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98531217821735768159698950) (lf 927837186387722286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314358860) (lf 7305757404690416893960) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260715) (lf 9003056051943247773766) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1117005968225271886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918146) (lf 7600923348458071916596) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927759) (lf 81373255860236) (lf 7449927759) (lf 7449927759))) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 810727103401459728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 981902380672499858) (lf 9150666026733141884986) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 8560181044298291658772) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 1116982328255512604) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 7527082315773431414812) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398294557) (lf 1080983764853276756) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 9002812839971183280166) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 1135006073083625524) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 1080963973643681832) (lf 12685107381) (lf 12685107381)) (node (lf 16577798375) (lf 1062977062656868447) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 9003056044246666379320) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 981902379597906006) (lf 1400875) (lf 1400875)) (node (lf 7315497035) (lf 9298086853637220974644) (lf 7315497035) (lf 7315497035)) (node (lf 132507192107241) (lf 8560136003903971360780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7526974222789667537028) (lf 105564055560256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 7600923328666862616592) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262711230484) (lf 981890277923520576) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 66528306077753) (lf 846770192460890148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1761431) (lf 113262784528424) (lf 1761431) (lf 1761431)) (node (lf 66524816023605) (lf 9297996768450533867548) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353181) (lf 105015709261880) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527069) (lf 120957419880486) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270359) (lf 1116992774085738550) (lf 270359) (lf 270359)) (node (lf 1564735) (lf 112155823800360) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 765686706262540296) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 9003056046445689634876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 11208302727) (lf 11208302727)) (node (lf 1548429) (lf 1135043456478969976) (lf 1548429) (lf 1548429)) (node (lf 129757137707148) (lf 7527136373262611120182) (lf 129757137707148) (lf 129757137707148)) (node (lf 16443662515) (lf 1098959680723779604) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 918841536031588368) (lf 1140973581) (lf 1140973581)) (node (lf 64325524299797) (lf 8855364976076177129488) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108004270018969750) (lf 9298086866831360507980) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956283577) (lf 1044938474622779428) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101165137297544) (lf 819750800632234030) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531963) (lf 9298086840443081441308) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 11140849702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974943) (lf 7453331375972059414570) (lf 974943) (lf 974943))) (node (node (lf 2214830097) (lf 1135014320964337722) (lf 2214830097) (lf 2214830097)) (node (lf 12953559225) (lf 1117024657037197352) (lf 12953559225) (lf 12953559225)) (node (lf 16040943819) (lf 8707610875103090622472) (lf 16040943819) (lf 16040943819)) (node (lf 3227941) (lf 134154512400466) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2885787659) (lf 3408241) (lf 2885787659) (lf 2885787659)) (node (lf 1581231) (lf 810727101253877776) (lf 1581231) (lf 1581231)) (node (lf 925775) (lf 9150666024534118629430) (lf 925775) (lf 925775)) (node (lf 112434676557187077582389300) (lf 8560090972305744085012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10403094675) (lf 819744752848519196) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 810733698323644444) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825607806998102042) (lf 1080977167783460942) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8255135803) (lf 1099005860212703268) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 1080971124630487086) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 1080959575597105192) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 14094426194) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 9003056040948131495986) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368103) (lf 1135014321366990912) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 1080959575597416494) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726093) (lf 9002857859474782650376) (lf 15906726093) (lf 15906726093)) (node (lf 3440943) (lf 9003056061838852423768) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 117653516222499) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 8855301945472603127860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 1044912086343516172) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 3416479) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816485367955) (lf 9150395787665754980368) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076883) (lf 918839882737614912) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130803) (lf 765703198936973348) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147990677) (lf 95668450738216) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 9297969746852769595420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556749) (lf 1135043453861691476) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672121417788) (lf 8560118003799113007142) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186381) (lf 878307492667850806) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091067) (lf 918836583665713192) (lf 16980091067) (lf 16980091067)) (node (lf 16040911015) (lf 6936606350433440595976) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 118759872987196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380318601250) (lf 1117010368419266646) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928551710733) (lf 1116991671688134708) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952557) (lf 120955675049996) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 734172510832263184) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 8855301925681393827856) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151174) (lf 8043744292016778559552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950943288) (lf 11945787428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 117658683621416) (lf 14429642887) (lf 14429642887)) (node (lf 94300641436780481776877608) (lf 8855301932278463594524) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 778319) (lf 127556167467103) (lf 778319) (lf 778319)) (node (lf 9445872513900345131196) (lf 7748542329347709157414) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 878307492936286266) (lf 778267) (lf 778267)) (node (lf 516143) (lf 113255335444520) (lf 516143) (lf 516143)) (node (lf 131957033582820) (lf 9127100424) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326229) (lf 127556637229126) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3293533) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 6641530507245635469328) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9298023804341949300790) (lf 7449731143) (lf 7449731143)) (node (lf 16846315699) (lf 6936723450620822208532) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 981891930814890000) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 981863889644453904) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882133) (lf 1117004865827668044) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185305) (lf 13556596772) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 118759605043336) (lf 918829992434565166) (lf 118759605043336) (lf 118759605043336)) (node (lf 94905178124558541550665754) (lf 1116978477548601372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 11409285162) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 6936804531906789441586) (lf 2105591) (lf 2105591))) (node (node (lf 303139) (lf 105558753935395) (lf 303139) (lf 303139)) (node (lf 614467) (lf 6862999539014284247086) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 9002776794681489833992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 127558113624156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 1581201) (lf 918813493921382416) (lf 1581201) (lf 1581201)) (node (lf 630801) (lf 8855301948771138011194) (lf 630801) (lf 630801)) (node (lf 139104664576181) (lf 9002839851673342902292) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 918820090991149084) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 8855401038958056620110) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 93469628776486) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 918833285130780712) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 14765514844) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 8707709980683172020280) (lf 17249050873) (lf 17249050873))) (node (node (lf 56628540153895) (lf 963882483530252364) (lf 56628540153895) (lf 56628540153895)) (node (lf 729159) (lf 7084369478396991160372) (lf 729159) (lf 729159)) (node (lf 16980517101) (lf 118756383326216) (lf 16980517101) (lf 16980517101)) (lf 3227955))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 90119) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1135019267223158860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047012361) (lf 7084387492795500675124) (lf 7047012361) (lf 7047012361)) (node (lf 9298240007368016167116) (lf 8560235080896750436360) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1116971880478474256) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 8855355991966666555450) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513076) (lf 111060607123476) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220629) (lf 107212853379100) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 1116978477548240924) (lf 65424633159703) (lf 65424633159703)) (node (lf 990912328639266970) (lf 9150666037728258162766) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9298289549712696230074) (lf 6789203551122010554406) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537050976269) (lf 107214463991860) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 1116991671687872552) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443613413) (lf 15838576735) (lf 16443613413) (lf 16443613413)) (node (lf 2105593) (lf 118759604551736) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 131952334995540) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478226456770) (lf 7896125296833490157620) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 91268860657676) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940485) (lf 3383707) (lf 9731940485) (lf 9731940485)) (node (lf 8929061901273753084066) (lf 9150404794865009737744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158293) (lf 9298077853035035983936) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 909818389160312868) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659603) (lf 107214597963816) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558581) (lf 9150404801462079504412) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853197) (lf 9298239994716249522262) (lf 14832853197) (lf 14832853197)) (node (lf 139105067180253) (lf 8117414160427787976742) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730837) (lf 100066497560630) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980123837) (lf 918839882200645672) (lf 16980123837) (lf 16980123837)) (node (lf 1908841) (lf 6124985639985762959368) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 8560181066288524214332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 1117012567442522202) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629963) (lf 9150566944242804670516) (lf 130306960629963) (lf 130306960629963)) (node (lf 7852679219) (lf 801722100888141844) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 878300893047848976) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 7896125277042280857616) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 9150666030031676768320) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554793) (lf 846777889042399268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416376969) (lf 131954482479144) (lf 12416376969) (lf 12416376969)) (node (lf 136902151184567) (lf 7896125283639350624284) (lf 136902151184567) (lf 136902151184567)) (node (lf 2097372) (lf 12818939916) (lf 2097372) (lf 2097372)) (node (lf 1056891) (lf 8707908129171172032550) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 107214866645050) (lf 1269911) (lf 1269911)) (node (lf 1581121) (lf 136347495596072) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 6272640657369000624136) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 127556905664586) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751602697) (lf 3342691) (lf 2751602697) (lf 2751602697)) (node (lf 11745452199) (lf 7600761199080276983824) (lf 11745452199) (lf 11745452199)) (node (lf 113813011087502) (lf 7896134305132256542774) (lf 113813011087502) (lf 113813011087502)) (node (lf 68727597867109) (lf 9002758786880050085908) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1543675923) (lf 1134996725959720976) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 8855401004873196158992) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885015) (lf 9298122895628379537484) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 16375513124) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389979) (lf 95663149309998) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109979) (lf 9298122869240100470812) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 12819333180) (lf 1892515) (lf 1892515)) (node (lf 2056383) (lf 9002857882564526833714) (lf 2056383) (lf 2056383))) (node (node (lf 1400995) (lf 981890282822516800) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 7527136368864564609070) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144652) (lf 101164197019656) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3522857) (lf 134156257230956) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 981897981551394894) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047159817) (lf 9150422829054728552500) (lf 7047159817) (lf 7047159817)) (node (lf 7584210991) (lf 9003056017858387312648) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 63225878437907) (lf 7084360451406527102992) (lf 63225878437907) (lf 63225878437907)) (node (lf 102158438020455122562727954) (lf 1135009369000935482) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982748852) (lf 127553281785876) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10182981046450943836164) (lf 981891931620196380) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 6715425576528734748700) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1080981565829988436) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 8117369124431514189862) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85835946946058649289785356) (lf 1080962877555081268) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187765) (lf 918834384642424872) (lf 106115557187765) (lf 106115557187765)) (node (lf 7986798631) (lf 1098993770618060882) (lf 7986798631) (lf 7986798631)) (node (lf 2105537) (lf 134152767569976) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 10920940888539839889416) (lf 136352529055828) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8634058124478159274122) (lf 927840484922605620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 6789203536828359393292) (lf 1974385) (lf 1974385))) (node (node (lf 10537246853) (lf 3539327) (lf 10537246853) (lf 10537246853)) (node (lf 1482805) (lf 837748701165731856) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 9150512907644345892928) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 1062940778772611108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237139) (lf 112161125400616) (lf 1237139) (lf 1237139)) (node (lf 66524816023607) (lf 7896044218846057807900) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 9298276025712291807322) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719037) (lf 111061815083046) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282651873428) (lf 981891933365026870) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100905971869) (lf 1116998268757737512) (lf 139100905971869) (lf 139100905971869)) (node (lf 7584161833) (lf 8117233999950018412552) (lf 7584161833) (lf 7584161833)) (node (lf 3326221) (lf 8560262131081817030716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79187223900077411688054791) (lf 3490135) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1400973) (lf 1117024662070427760) (lf 1400973) (lf 1400973)) (node (lf 120960038027404) (lf 7084387493895012302902) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577896691) (lf 891794094777729044) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 864780748316999696) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864341) (lf 927820693713305616) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108004270019068102) (lf 7896134317226884448332) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775456441) (lf 12616957988) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563844233) (lf 138546787147816) (lf 14563844233) (lf 14563844233)) (node (lf 16711622837) (lf 927827290783072284) (lf 16711622837) (lf 16711622837)) (node (lf 876647) (lf 1564708) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 6936777505910978658346) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 1080971125435793466) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 1117010363385823272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 91268592222216) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 120960372670546) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79174032212100) (lf 3309933) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 8855139796094808195088) (lf 16040452263) (lf 16040452263)) (node (lf 647245) (lf 8043744286519220420662) (lf 647245) (lf 647245)) (node (lf 66528305913909) (lf 97866467393556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570256915) (lf 783715955829489692) (lf 5570256915) (lf 5570256915)) (node (lf 134702859460757) (lf 9298140877041540218896) (lf 134702859460757) (lf 134702859460757)) (node (lf 104575551798932480008470554) (lf 9298276018015710412876) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 1098997064119549988) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 981880387217866798) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 9298275991627431346204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 13288333382) (lf 1990851) (lf 1990851)) (node (lf 1153058960071049406) (lf 134152364916786) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10773348921001831055364) (lf 1116998271643877440) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 9298086850338686091310) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091627) (lf 7453331357280361742344) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309867) (lf 8560262143176444936274) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 1117005970372755534) (lf 31338833174565) (lf 31338833174565)) (node (lf 99739700883462732043010058) (lf 864790090139303988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 747674506507878412) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 7896017190651223769104) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089988771729391762) (lf 9298239979323086733370) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 9002902902068126203924) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925139) (lf 1116999920441557020) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 810733700471226396) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 1117012562409111636) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419804) (lf 6936804525309719674918) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 1135014320561684532) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399665309) (lf 1116992771199516712) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638257863) (lf 5460866824533992112136) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 108864268189756) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 32438747488267) (lf 1080981569252753494) (lf 32438747488267) (lf 32438747488267)) (node (lf 5167996941) (lf 963869282075836468) (lf 5167996941) (lf 5167996941)) (node (lf 16175194349) (lf 111060070252556) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154255887) (lf 13086916643) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864371) (lf 864770298930003984) (lf 64325255864371) (lf 64325255864371)) (node (lf 47834326425623) (lf 1080969471202066496) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 1044928579017981988) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 5637472291) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 7527136358968959959068) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135028616763637916) (lf 105015977697340) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139104664395965) (lf 127554489745446) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778273) (lf 1135007172595253302) (lf 778273) (lf 778273)) (node (lf 532543) (lf 1080976068271767592) (lf 532543) (lf 532543)) (node (lf 136905372803301) (lf 801715503818375176) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178773) (lf 115462009143366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 13355786375) (lf 13355786375)) (node (lf 1941693) (lf 1135043458626453624) (lf 1941693) (lf 1941693)) (node (lf 1695823) (lf 864791189650931766) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 6272640663966070390804) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957193) (lf 927848735286345744) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 9150512881256066826256) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 963882476215369804) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238745) (lf 1062952873400696868) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 118757323341960) (lf 837765199141748782) (lf 118757323341960) (lf 118757323341960)) (node (lf 33539064487979) (lf 963856087936303132) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1044926379995160614) (lf 1892581) (lf 1892581)) (node (lf 909407) (lf 108863060230186) (lf 909407) (lf 909407))) (node (node (lf 4362346525) (lf 918839888039215168) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151800) (lf 1135039055815114792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 9002758780282980319240) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 120960775323736) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (node (lf 1433745) (lf 819734300642836496) (lf 1433745) (lf 1433745)) (node (lf 647185) (lf 9298276005921082507318) (lf 647185) (lf 647185)) (node (lf 112434528969722038816768052) (lf 9002812830075578630164) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574676) (lf 819740897712603164) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510733439179) (lf 1117005965339295822) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 6567806593440074252326) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 1116988376039227438) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 819754091852234792) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 14093639762) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 103366441533496) (lf 8658034801) (lf 8658034801))) (node (node (lf 30239724216359) (lf 927853686511222860) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 1116988373153251374) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 108860778528776) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457327) (lf 9003056064037875679324) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 117660831105108) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416455883) (lf 9150449850652492824628) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194319) (lf 6272640659568023879692) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940491) (lf 3441021) (lf 9731940491) (lf 9731940491)) (node (lf 133603213615283) (lf 9297969740255699828752) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327403610195) (lf 7896125303430559924288) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130791) (lf 801731996492808228) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 98966985670696) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 6863008536317934354460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995575837) (lf 8855419057754612645974) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792886373586534460) (lf 8707691956389057855526) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 918834390481076278) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559221) (lf 102260219002920) (lf 12953559221) (lf 12953559221)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 120958896275516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 1135024764781297750) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315628109) (lf 1135006070466052148) (lf 7315628109) (lf 7315628109)) (node (lf 17248952553) (lf 127552744914956) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 89619861667856) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 9150449830861283524624) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 8855401031261475225664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 891810587452260388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 117660831105064) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719541) (lf 9150449837458353291292) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248788697) (lf 12818907144) (lf 17248788697) (lf 17248788697)) (node (lf 9445872513900345000124) (lf 8707773021182350671910) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 188431) (lf 918836589504331834) (lf 188431) (lf 188431)) (node (lf 1581247) (lf 1135020364117164072) (lf 1581247) (lf 1581247)) (node (lf 136355080093924) (lf 990866690986508296) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375389) (lf 129755660517446) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 6715317483540607893520) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 918834385179476022) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16309182643) (lf 91269397528596) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 1080953530431176720) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740181) (lf 1080943082922999824) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 1135019264605585484) (lf 8120901719) (lf 8120901719)) (node (lf 141303956185273) (lf 14093533220) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269787) (lf 918841538044854318) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1134992876326518812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 12819251250) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 8560118010396182773810) (lf 2105583) (lf 2105583))) (node (node (lf 319523) (lf 105564055699520) (lf 319523) (lf 319523)) (node (lf 680003) (lf 810743596075876398) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 6936777487219280986120) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 129757136912476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 1974465) (lf 927820693310341136) (lf 1974465) (lf 1974465)) (node (lf 7583932433) (lf 9150449853951027707962) (lf 7583932433) (lf 7583932433)) (node (lf 139104933028069) (lf 103364025614356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013756563) (lf 918841536836894748) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 85767544438812) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 9150548944137946316878) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 7453250308979743342630) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 819754092724666420) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 98961684070440) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 14764728412) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 9002857885863061717048) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724199943) (lf 981896882039767116) (lf 30239724199943) (lf 30239724199943)) (node (lf 860231) (lf 7527091336166825705524) (lf 860231) (lf 860231)) (node (lf 16175177933) (lf 120955406614536) (lf 16175177933) (lf 16175177933)) (lf 3277107))))))
set_option maxRecDepth 524288 in
private def p30085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9485c50878696429282ec5a320b9082e2e690868197032c105505987c6416282dc3e320b5410e1f19042a1df15fc0f9504187724102826c3e3209909ce1e28272885f0f8c217442987c610a2213c3e3084d0c761e1831c86430f0c190432387860c8a249c3e509250dc61e0837086d70f041b5436987820da2109c1e50425083e0f2820e842b079410a426983ce09a2152c1e905490aa60f482a889370f9424d449587ca1252106c1e504190fe61f083f886370f0c18d431f87860c7a156c1e905590a9e0f482a6855707a4155424b83ce092a1fdc3e107f50fde1f083f687e70f841f943f587c20fd2215c3e3085510b61f1842c89330f9424c43d7877e0f5a7ffc3e31ffd437e1a490dea0470f0c81150ed8b0a1a1a875c059209d08462d182108fc722343f150e9826a42fc0ab484f90c2213a405c88d1015439e3828c469e7705b40d54f319e623cea3f0c7f30fc122063dd88808bef0164871904e8bdf17bc2fb8572a1cb07a437e86f70559438e06580c7005943862b28021209d437e1e186a302660c7a745ce8b093e12b47444e8b9f9a129c745449787ca125a799cf33095a397a798cf31094e397a86ec1d706ee436e0b08192a1b3129c7e750d7894e3f4286ac177017e074a869c1610a76433c243885110a6229c44e87bf109a064c0da84bea1a3160c2df47c9905a1f22867c1670dea121c27850cd8dfa0daa865c5990b7d432630e861b0ae536be1e181330635222e446888a9b4302a40d94d9d996e32fc2438cc49b2f36746d0818b031a365a6d0cdaf030e36826d5c5990b7536766d58d9d031237c2863ce931fb612847ea50c58eba1d8c39d44978cbe125a861c16b014206aa860c77f0bfa1cf285fc68f216e42f635484d4892f040c24b44ef82c6121c277436d87820db285dc1c702a91fc640f87f0a17303e424c50b780aa084a85ac5a10b3a1dba14ac1e3052942ce1f280f9092d42c637e836c991332945a58377191142be3c183d6a15b0f9424b47a590be1e92855c133064142a67e084591f95429e0f28599041d42961df83a307ad1e7e05b82648b1f163c32483050aaa081c3cf886686df0f041b750a387821bf41b750a182da06c284fc7710cd61c6a84ec1e100ea08ea312c6290c4a15ca84dc1e100ea090284cc78b0a91425e7ec84071f7110e671e8e41087238da84ac441086e3f12849c7e90f5142463b1875b0dd5423e3b9871aa11b04d4269501387ba17348099086a11710ec7ef50898782194432a836aa10f078403d8240a10b071c0ad508381d600ec16b84a7203642063dc81108f77217c3dd507f8c7e18e43b7507d8e6e1a223dec81f0f7941ee2b085630e0d1a3e2d1868ea0f304240c9420b8ece1d941058272a0ef03142345075877e1e3c1eb50738f1e151a838c60f077a02dc13148759136227443a506f8eea0f3a836c57f0b8e078403a81f3047e1fa43e8506ba0a21df43b750698f1e152236fc6cf0dbe1dba833c07b047d1fee44a87faa0cb03140715063a0c6088c10e8ea4a0c73c6410c8ec8a0c341842c0857f1fcd4186772857d1dcd0c2e1dd830aa0bf0f8402d80cf07f508460f2806104de084282ec30f0d1d416e0418428a0b305bc0b58428a0af20843f9c8a70fe541560e880e28f8322743e05053826a056a828c6f90dee15ca827c1e504214136041842a8d1f079434746ff8bb210ac21380250dfe15ca825c3bf04ae0f5a824c5850db216ea823c16309e5411630781f704c940260679008a087020c21650418dea059c1ae503f87821c143b748978af607c23d1c7d3112e1e8a81ec0410346048a81dc4350bd51bb637e876e8dd31bb43ae86e8a07321b43ea50378e1e11142f550358062110c06b8098a067179c818c55510d6225443141ed83ba07b20f9c1dd007207ca817c5c50bcd40b60ee82d303e540ae2e385e690db2214436502985a6409e3888678a04b21ac2f350238d5a04fc18f502183ba07ca80fc01b002601ba80ec14103a5044e25380eb0225406e2c082d703e520c6356813f09a51ee63eb88730f711b4641888950f511b1e36386d10edd406636190179012229c44346dd8d9a1b743b745ed87c6405a2f4c5ed0a9617a280bc5db011a10aa079c0f501e6074a804c62b08d11d16315846c8e871d0c3ad8744905f07a417390088fbf04cc1a081548f3f1e7c3ef47ff912a20c23c9c793105d00160028003057a1ffa3f4c8950fd13d6609a81d290d3171c2e28f588f2b1e5443447ff86ae191c14b47998f321ffa80ac833110a20fa809c41920231e743f748359062225443547fd8b0a3b9a3f5c0f702451e763ce88348fbb22543ee47b38ffa22143f5413d90f21eca09cc139027a00b2807c13b026e00b2806c131025e00b2805c16f0a111a3e030821287a30edc1e84269810a09a412546898d1e156c3444c5b98b60cd41938333172d316e8058c5b06522eba805c32b066e2e32804c0f70caa0aa2800c13302b53ffe0b5816f08593ff60e481b083df07740f742b185623ff48008ed905663d9a158cfff05920ac41628ec4a00f27fc802c48713f9400e3b0875b02da0db2800c2b7059a3aea7fecffd1fff3ffc15e82d31d713ffe76682b91ec53ff67638f5d05823dfa7fdc05900ba074a708c041024500ce0198ffb006200d47084ffb8066369401c8d96806700cc01b803b1b31) (ReplayFast.packedGroup 6 0xe140eb9117032a44f40b18c4721ce303a229cb1b0b5211e46198431187a2c6c4c88c1f03ae199441087f31052207c3ba8385045e445c8048fa908a62f842ef9071226a1bcc43c4c3d9636264460f81d70cca208c43f88290f8e207c3ba8385187a422a8b2cf2b04323b5a8b1c13302b145860b7852b0361457e0bc836ca2bb15642b4868aa2b719943ba88291046207c3e3887f187945663a087430eca1bdc32091578b0a1a2a8aac5332271454e1a29074a2a30f440ca914f8f8e20a2867c781219d4536036802d02d204540d5513b82c244ea8a5c16902d600b289dc37f2275311e0af8163188d452632990b2a28f17ac8a2c7af10e1450e3c086fd0e814506352876e8cb319643b7479d8f3a1f2a89fc6fb0a521d0289ec16106ee0652332c3850cc944ee379835ea2731e2c2a351378eea44d61e8871d226721fc411511982364462623c50b188d44c62729052a1ff1e0487f512f839a0552896c6f5082613ca895d00f064144a6382850ca24f17e42b95125814e027c01644c18d3604b4260512382660c7a890c0410169447e3e488a2a23b059c37a835ea237059c2795119822a00b288bc411083e20b46235115839a055a889c59922230154827510f8b32413a332c77507a108be117878b0cca43fc8878c2a8ccb08bc3c5910f185643dc8878c2b0cca313460f8775045e1e2c1b98b1b03ae0f444148823103e1f1c43f8547187b143c2938c47187a058c37884f10326129c38d4665845e0a0c332510f845e11f4855510d82de142a885c5a307f108be879822f0a664332884c1c901c508be624822f0f1e1e0462690f30ebe0dcc883d10709022a72883cb1b183e43c4414881f08ea30cc83b8411083e311c882c1630a36440e37884f2a203207c450422f845e43cc87fc5310a8d43f62bf90fba1de43e681c85ea845f43cc11790f78a66151a117cb1b045e31248798c4d06e6120454e85470a1e149c62381630de209f460f81d721e220a4411881f0f8e21fc278819310be423a87ac76909a943ce8638c48a1e3075c874c77b07a1434e2958546a19f14d42a350cd84ae095422a4c438b0a16fa117c22f18862a742a390bf8a62422a621c547045e14c4615828108f6312243dc82b10f508be1178b878a1e151a117c22f13222e1c6218c1ea0cf05140e94c4386e60e6c12a8c0f189a1dd48668a9d00ce07641e88829103e42fc2a28dbf09ca053c6218c3d035a223483350cd850231242a38533218f11ec61550bf8a66422a119c05300dd08be6268b1b0b5208cc58d8c4d170e0dcc4c88c1f07661dd40eb83d1104a20a43f1881f045d42ae1408a9c845f08bc54e85490a8e13946218c3d1806311c293908b88fa30aa601c1630de2264e24384f0845f09544c983c1050209dc8458c4917c2037c2a485af029208bc0e981f503ee0d8418d8c0293270194033908b1539264613e8665953a09fc2408c4884672c6c1ea8233183d16a62908c3c84670dcc0eb8325189a1dd41e788250fc62e1c4c989910a92054c3448c3d04ae093412a908b153a019c119822b1b3236d46e18dc50b1a16a42d780950b8e179c3329030a1170a04624847520ca30ca841c61904c941be37884f0a0cf05bc623405380a2014c0e95047801e1f2a81bc597205b160c2dd5029838a219280dc61f08d536ae2c18daaa027187c320482d8de220b2457c1030cbe0aaa456c011003a048a455c71b0afa1c72454c51521a5229e0f290e8914b0f0c855458f83be163a2fbc1e50bed22760f290be91373a2c86344ef8a7213ba44bc581205122562be9036911b14e48674885887a422a43cc07b20251e7e1de879e90c30edc837485f83ba420a42cc5cd20cd20b629c90468dff00ec80d448d8b0240b220ec1dd112d0a461f186fe83c7078c14841eb83ba07aa1e9c3b707a5098e1de8262847b078411e424183c2090211fc1e1047d0eee1ee841c861b0eec186420783be081a132c3bd04c910661ee841886130eec18441f183ba07c211dc1e104750a5e0f182968527078c14943cf876e0f3a1e6c3b707990f2e1db83ca87db0f7c24643db87b60fb2244c3df091112461ef849089170f7c24544f38a7213ca3d0c82d0f4120ae416882a903720b440d47f9905a1fe23f3c82d0fcd071643081c49093218442447c790c21f1a41bc861106d207e43088588f6b21843da47db903e1f6a3d7c81f0f5d1e9e40f87a69007207c401400f90be003a42ec85f10b920e642f88388f5b217c3d6484190be210243bc87910ed1fde43c87f68fcb21e43f24847911a211a403c88d100d21fe44e889a90a722744294845913a2112409c89d10251f3e45387ce8f37229c3cd4851914e2142425c8a71095204645388109013229c404487390e621fa40ec8731039203e439880e9067221441947ab910a1eaa2aac8950aa91e4644a8790907b225441e4759915e1d62433c8a90eb12196456875890c722ac3ac47cf914a1d622aac8630aa91f3643385548f9721942aa41c58f9a07123d0c7cf03891e6e3e581c4809f1e84027400f8f36003a3cbc797001d1e463c8800e86bb0ee41ae435f87720d7a27ac53909e913c629c84f0897b14ec25e44bf8a7612fa260c53b0981117e29e845e882f0f7420b441b87ba106a20ac3dd0829123e1ef848ea1730f0486650af877e42ba85bc1e5216d42c61e090b0a14b)) (q (ReplayFast.packedGroup 6 0x354c1ab85c700f2078c11e81f71b1d01e60748d53076a0d5c2e3823d04820a5c1c5838d03c61794130825f00f21924325877b03060c0c8144d8f855e0f041df8d8f0219467e3ec87bb0219461e415889297f70d5c5eecbdd17f607dc5bc4c7b889246ca629c7790d7e224c41583d298a31de41e94c4f8ab215a43424b1f87820f0c1df8c4f18a60e1458f4b0f87820f0c1df8bfb17fa0ddc5874b2387820f0c1df882f964631541bb8c508f4b0dfc63d40819a9e467c1438d53010215d48ee85810afe35d48cc8d891b0a0abc17082e70caa358c6a58217007620bc8c387d90f76044425284a11afa1e946bc5027802a008c05a4d8f870a2e6a44bc55b234520be0728d8e8f4b1cd436b86848b67054c2a4418b87820f0c32a82e1054d0206040919f050e354c6a38d751a9600ec2d9818b0f4a20bc0f88219112d20be25380eb21011e9606982870b6600ec6a991991b120b846b1821703e21f643d2882f112f038469f482f808e01a22d9c2af05ae46620c5c2591b0a062c12a8d66831700ec8cf8d7507820f0c81087d10fb21f5c3ea87e90f7621cc436844b1b1219541568015004616cc0be818b016a35f421884491ae220bc434c24f1ab520be2e385eb06fe082a2d9c0eb0219112e2538645204d02062258d5307820f0c41791d11866158c32185690ab60abc16f82e31b02351c6b18081042e356c0f687d70faa21cc4368d671b1216cc12c8d850e2219d435885b88b6718bc31d85b31b091f4e1bc86748f2b0a042de45b38e22171c2f2408187820f14040458d8d6a19da225c28707820f0c22582af1866466416b8d4a8897467c6ba83df1a8e354c2c6821b050e077c1e083c3078a16cc1528c33054e466407280231a96190c2b4803b094e092c20e8d5b0fa220f42aa848f0b8e17342758d851ae2112c8dd45b39aa6086c0f68d47078a0efc3ec87d70faa1f4c3dd887310da1e542068d3f04b216cc31780e1050916ce6c2919f1aea354c2c6821b07820f0c2d988971b120b9c32a8d4b055a00ec01180eb007a0384088810d094a05f46be80b5089210c412788690bcd225e8cf8d750d6a19146b182dd05be359c6a584a7112d22562e38894a3e307b481cd0390bcd47be0568284a3db0d5c3d951eb8c820a128f4c3c523cf0efc82a8284a3cb194c85651e381d604426b6c3571ab5354e6a991bd1ad947862b4824a9b1f03ac1e083c3233e0ab432a8d8ea3bf01d403b8d5b238e35c28eecd810af6353a8edc5610c0d35b66b68d52a3b30eb430351d785f2474417951d58fb607b28e9c5870d0a15a430351d187820f0c07b82ac98db0cb463651cf8b0e1cd434251cd89ee124a8e5c3c3077e0d4a8e4c6b5045d46661e083c31b1246646af4d6d9ada36028dfc12307621a32040c0810495463e03a80989adb35b48c78d3e9adb46fc2038d6ca38f0f041e291c58bb6023412547a38f4607ba8e1c53d017a07123dcc0e9057e1ee2420c8410fb1470600787d8a37f0f0c1e285a300c208528dec3c3078a429a8ddc5d3208546e600d80b4a36f1f443ec87d50ffe1eb44368419013211e42f3514f8cca453c0c951b58f5a026a8d9c4f7208546c626191af80ae0fe220dc07b0b9a106a647c377070a323a8d6c6d9235718ec2e051a98c62179a8d3c7d710e619d28d2c6530d09468e2b185bea34300ec088519f87820f0c8cec1030cbe0ab28cdc5d30c0d220612a82f88f67000400182410f660a5a400c64701d220041978111110219da8ccc655054d30461bb8c10a32f01d404d4e118b8e426a3d5c7ab0fa92c760d28e1096232c4c588837916391ee608887b9083946562cb83f890030a5440087bb0221464e33b88830fb640828c8c6532149463e1e183c5231b0154106518b87721bcc3e746598cba19628c4c6f30e39461e01d81eaa30b02540ea8194a30704d42a2875d09a9460634b84df0d751ede3db8110a2ff04d40ab517d810e01f4228517b8f4607c28bcc1790e0a14228bbc7870dcd02fe05f80c1005945d60b5816922e701b4035802ca2e30584379835ca2df1aac191516d8d3604b4186516b901620528b4c6990619459e2d58bd8a2b704fc26b51598d2e1afa88bc439110a3f1207ec10101fa074a883c16d072e06aa879c7750de2145c89a50e7878205b40e950c782da0dba85fd0bf08ee120468350bf95e211d456b50ab8c56033c2354c0f825a303a850c35f2117204c41145c38dea446a2e0c5c10aae170a7d4c24306dd3136378871c932326440c94137826e0c6a624c0b307364282623c289208130f6144835c986703dc1524c2b827e135260fc13509a9141e1f283e30a0d303e34d830a9637107c2854a9d82e6074a285c75b0ebe142c0e4846893231f1c40c487982c613c22d4c1c90a15114e08a81ae845f08bc2d49138845f31242408a9d08ea30cc22985a90a8608bc23d8c2b015641940a781b28b5316a443c90aa8b5316a48794879a11616a6299845388a6151c3c58c49218e2c6c4c88c1f08a6151c3c08c4d070a1e2c624875f220d114e22990c70a62114c8638b1b1322307c0eb8c4d070a456a229cc4905022a7422985a910f2422a5f0c5fd0c8121e654e822f090231243bf85fb22b116a622990bf1539114e54e8c4d21162a7461e845322723122229cc3d1636264460f81d70cca20a43e3881f08f230cc229808f0b52) (ReplayFast.packedGroup 6 0x4bde1f29179149549ce4278828984711d423d8c22872f0e5c14f9272a5eb07a419152f389d24262978c5930b794bbe00f83f6a4ef07dc6e95017a02e49da727c155022e047c05f4da59b4a100472752ed822e055214dc34105354bae0eb838510c2461c96652e98ee219a496c52af812a4aba1d7c535075e1d02973c53d225a1bd4969515f853e457a972d18b10414b8e18f831d0276413a88fc521223d4b862b5862ca5bf05b41cb92dd85320db296dc1e503d20c7296cd18b0de60dfc96bc8990e354b5629d8c030de24b4e4298866932321641bf816113214b4641487c721b94b3e2c985b8a487189c92152cd8ee219a435f52cba4fa492489852c987ca0f842674ec1865e49da14dc29b22451b161618ec08d831b143a486c0a58f1a5c36152c586f21bcc961c6690e354b0606881d2a57f19bc3358bc8a57b42b428652bb99de19bc616511f8e36447c0c952b5a56a2fdc95cc673045d30be612846f185d4ade335866916fd4ad6335866917bd4a36445887f25191c7e28e86730e3d4a3633592b4a21b3f941ff8fc08a5f14bc8864023804600740684ec3827e0c8a73ac12d097d39c673a8e711d863bd26d2cda525194ad638c874d0d7d4ace15682f49d870b0c16b8ec2a56337041608de2a55f147c71e52ad838e0c8a955d0a521194aa643f88889ce339d47294e4f9ce2393a84bd0971bf94a9e2038edaa2f745ec03452a581fe074a951c17902e21262950c13f06414a7e27086690d8930c654d84771861406680c916ca53b39641608e66a50f03fc943529b83ae4a661c28860a52f214c411529581fa12626f2c039231e1eac0f74db18dc217026d2cda51b620afc6f251fd8eca1d7c8fe4c5986623162775cbad065e2e5202ec05d04253afe1a885c09c9f3bac72782c31d7d4a4e4578322a4df49bc772529182f20dc2947c061209d4a366d28dc4a5170f3c944d1870d8548ae335922a8997017c26583f8a50f0d8415552858ee219ac35f528385863a7a940c4e507e549fe172831ea4fb139460f527b81ee0aa293cc4071f7d49de34c86c2a4eb015c90a527382da0db2938c449209949be2218e1aa493015c1fb47a3806a1e8a8f8c57f23e11ece32687b2a10300e484051f9857647e28dbc435236d200616788008b1b15e42c64e9b83b23a6a225c2d5089546ee16091baa35315dc8d447b980761ee28e1c0ff2491460e01c81ee87d70f041f54d4585da3512089c037022545c61de91c2a25b059c8964c038a2a300a277c51509dd41161de9044a10f13948c1485986fe45c2332c1d70cc907860f08858a037031480d47838f06421a936d26d24de274c1bb8918a4df0de41c288f8a4db26ec4f9837f11f549ae1ff8edaa4d301d42e3823ea4cf13dc216526581e6048a615c6ad1855498e2c286d7219549862c985950edd497e32a82e10d15482e2cc920aa4bb1a64185525b848642c292cc52b2271495e2b2855d0b7149562d885ab1289494e02f83f4a4a337f42008fb8a49f071c0d6524d8baa10ba82bc59b07ed3dc602d81d29d370f2c82b879e9d2f493474b83ff1c013a5e9268df69ce339c416082bf1d2d39c673882d71ee139d674d8f7505ae39d274dc2c1057e3a6a926c40d08023ef23d1c2190f4601a2925d0b51ff6084a924c1cb248f19641555245818a074a16dc28905b5490e3118572a483149c58d8546a47f1e3c2a2523d8caa1a1291dc08b09fe10b291cc77d0dc5435686a8a9d22e544f60eb913ca46f191c14a445d88ba219291ac30f06a548ce02a92308cef16c433b5231807a0384037522f861e0a9a916c49f1a2148ae3378d1aa4530f5414251f586f647d2913c7fb0525489607b82aa83e715ec0f952238caa03dc17382aaa4431aec90fc88b10c51e5e3cb88330831176e04685db085d48768998718a43717fc32052198ef60f3290bd1330e3544d62e98426a217015c1fa50b18e0a05e41b74db78eea1bc489a4da980c2442a376c3992161123e3c286ea87d71dfc376420381fa42b205dc7870a8d013e2aa807503c21fa484d823f07be20f43c8848f07da04ac05d820307d64104409804e9b4b36a416082c31b4936a66d482d71b6d46de03b85c5236d48562cb83f6821f1eec08752138ed21902089c2d5030e044a908c6fb0a09483e2e9842a8dff077437f520d8bb610b28d4c4432351482e133904e81df01dc21e809880e70f7c07780730f2148260a581d2a40f05bc28652058fa207ba20cc0770b8a10f420c484183ba2102901c4011dd1420684090ee9083210437f5201826a13428ffc7630eba47f6341873ca2b71ab48ad51fb803610aa8fbc039006a367a8d1c24702ea0da23d9c0f105720a5c8d190208a9b1ecc2a681ed0fa21fa43fd91f68f670a4c3d987990fae07aa8fcc03b06ae03a412087ed0fd21e643e882970a9a40826a2cd5307860efc10d821906a6053436c8d44a3ef0a4c0f18551001609028fac37f0cf147ce3bc9151879e461c35f4079a2a201e28ddc5810c8e07c48d9c29523471fec3e8515184aa351a6c7c2eb0d112fee332879b104121a617586db20f9192e0eb9150847b1cdc1d9407980f2359a0c1c5870d1901e66a38d4f010201e40408d5f0572354c1e083c3078a093c5fd8d5a80f3352c01d8d5f057234e412c8d850afe40843e887d90fae1f543f487fb0f7621b4434881d01d2))) (q (q (ReplayFast.packedGroup 6 0xeb43a153738b6e16d4828536582660c8a8e0c4e91ed71e1c2a44de98b2e16f20eec1dd0432011c8e081ea9b4703ac0748f6a98fb0de457c4c6387c24ee25b6cafb17620dfc5cd462d86f22db2060c75f0a920a049d08769018201ac6f49397114a037c13b81490ebe1d941d68c630e82164c9b28da30eda31f49b990570c5a435429893a91f922e3c9de537398c64dca9ddc11d22ea06aa631c75f18c61522225c57d08953bce1238ef2a623177c830530f8dee4c4231ac635261d457e382915ea30715fc8c1429b8d4e0a6a1cbc701072d14be37d852ea5431ab4950528f8b464a3a8dfc2ef237d4536035914c98c703049d0875f2775164e3b2875f0b264e249c8873c971f2e3c63193bf1949318e196833918c54efe1988c54a7231a0c9c853bda6de3e2a9ddc547029e3d029c4c63527113d0639c873505f13bb67768225043e3aa2776ceed042e3d029dcc59b0ae53f266e18fc8a76f3e342218e32a76b10d47c1537381820eb49b980e12767079c12d53b184621f8c41253ada75a2bf29d7cca3190e0ddc5a453ad973a0ddc5d353ab947229142438a28a75317542134fc99c8210dc7e453a1a7424e9e3af8548a74b015c82b53a38b5a0eba9d0c15301814e7e02a9398a73b022c281817aa70b129c71c4f4397ca2fa41bb8b0c9de705d499f4e4f9e624e4c727821b21ae3f9272fcf231d9e086c7d04e4f9c9a397c10d8e8e9c17389c70d821b1c7d37a607080c1850203025c8c32f172136fe27084df1a1d1bb66df8de9044e08647a1459d8b3a083a1d7ce0b26d103061d780c104ee31f48328e4e81830eb41d780c104b609dc3af83ad0eca1cf417083af26ba442437685d681830ebc9c480c09c1b0d041564dd5a70a2eb2060c0e320ca3a5c0609056971f2ee45d3832f171d370e21a84431c6d36ce6d98f471de608647064db39b66370c10d8dd49b67089c6d953958986041298ed31d1f39382e43d93669ba316c42d78d189b7f37446df821b1c15387670e82191c55368e1d190ae9b37366c10d8da29de338741108e169bd33bc41108eaa9b973cc410c93949b7340340aa4db39d5e0884779422985f20c3c17b4223843a088c6e08db3043e36e2111c223044a085c6e942239b9637a210ed39d045208741118eaca73b4e7475082211d954e7611382191e394e6e2bd857f1fc54e662ce904ea72f1674137904e9b97086c6e54ddb9f1e129c7c24dcd9b5a38142538dfa9b8f376c10d8dc69b774e5c6f98dbb043637329cbd3971daa088475153978432089c79453959e62088477a90d71ca54e4e76f8e4d094e3b9a9c8c6810b7d4e3e0eb869706724a2a9c6c2ed02ad4e2e2d6934aa713164c9c3c5830b794e165d0837716090ebe14083aea3fb1d943af873d23fa19f4864537186ee4dc2997ceeb17a94c26311904318190ebe13b8259075e164c99785bc875f1db406e875f0a92096474b859b0996074c9848c7d0a8e14a41d78765075a093c997873d0cfa4e049219280a70711d45d95381805207a485c817aa6ff1a0491c537d8b6216bc6754eb79d6e08841138e9c9d6f3adc10c8f02a6f707dc79b4dd99bb210347ad53799bd610347d05377a01a056a99cc65f26714dd6178873705e9451e2e38075228e02629b9c7650ebe1cf48fe867d2485393e31680e326ba393a9b8c1610c954dbe1ff8f80a6db1bd4279534b8ef24d2c1e9536b81fa12521d7c7650ebe0eba9b4c77b07a50c2634c8308a6cf1dec31953658ebe1da49b1c6810dc94d8634086e6a6bf1dec319887b21d14d760e680e2897b1a5c25e535b9f3e10cc7cc5359815a114264cc6f102c6146c2784b3399320de41c28b3299332dbc1bb8c98a5674acc17c53578ebe4d562728548a6a72a7c54a866922194d469a28ac08baf1db42eb824b263202140e95117a4ba22160dc835c887310e488b8885088a3f22880c77506f244b48809188a69f0df463c534d8a6211529a5d1870d814d265608387151d081e0268206a68b4d14531837f15552d061bd837d168120363fb880ca68f00f405a534586f20e14530534389ca05629a0c5cf0c0d4cfe1ca836ea67b18042b9533b8eca4c442fe932f21914ce60818498a66f14a439d5335823a0552959c39525654cce1d5811d05f14cc634c832f25154cbe1d691fca65b0eac179532b8cd619bc5715329a6520e0c1c28a5ca65329c41c08a9ea6431dc429d9320a64f005c01280b4a37300448dc51f18b8e47c2992c3ab023206aa991c1d7251526461448990a54b03ec95253218d2e19ac8c5888723014c6604493188c5b159c2b6862ca63f1de41e74c7d87c231f2970c37916553fe62f18ff887f7166c1fd4c7d87c64b84606c0c508cd2cf66068c1d18fa0dec59e528b8ef24a2a031c0c100c54c767d0840f1bd54c6e1c38ccaa633175c12552cf8b0a4b3a98bc59b07e54c5615d8f62a627332459e837f18f93d767bf8e7905863d72988c3ad0cfa4302980c9db08de276259ac37507020e0c59a4cc19982137c980530f8b064b3a986c38107062dba606d30d16320ddc606530d87020dd459852e18aca4b82985c5d508554c263b6930780fe01f40e953058022004c068530380b60fda980c4db1971330666084e119654bb680692ed00594bfe4fa89db13ca278c47e89bd0ee219a429e92fd8d2e4b6297dc57109314be6654846f1939) (ReplayFast.packedGroup 6 0x13fc27e84e500e214fc3c9846308c21e8c2658d3903a51e8e2cb859f1a7a1dba3c9c3f327e6165c69e467989ca14e429d847b08fa347c1408ae48cef33543348cd28bcf340c3348d048a9f1e04320452587fe35ba261c40d1a81122e1c29136891318dc3b743bb8a7a14e403d85cd0775112e3c0854884a7187c83b40719b160ffc20684091ade35046bd8d5104a635dc03884a70119094e8d884c30ac6168c24b90b3215a35546b08d4d01ca086c01d91bb05fa054c6b2407184a620f443e88430fb619142bc808d007601c220ec6a10dc5105e2e390f8800f001c6c544158a76335a1edc53d0a72105a129c5390a7619142444007800e155c6c183ff081a10246b78d411af604e627291ae80e30b5c33b841c800f157c2ae85590aae160c69c8d87000e10c4221843f086a35246bf8d73010631ec93890431aee13fc038883d10fa0f6c1298d7b08160ff46a08d6f007a118c02b91af005a04e454e43db834a06a46a6844b1ad1094e041855924e231ec6bb904309fe01c442187bd1aa234e41ed8253248a02d2129c02f0082094c6a643db8abe15740a2900d1a9a00bc129c4a705ae478a038c6451a72157c2ae85390a76124407280eb1a9a01040d2802d016a04c492240078b06361c6a8857500e235bc1fe84011af6350420a87d10fb21f543c987ad107221b40038d4907b6120481585e91aba1c441298d6887b714f4241862f009b47042e040078802350429e853b007201348c780991aba001c1ed85911aaa0154905404d8a7a14ec24085e72056153c6ae83db008a01349058d54882b354437f808d829e3532038cd5100e235dc0468d4d094e2104245408d80e235dc2c18d871aa215d42ab808d1a82102c01a8d7b099619e46a4852500c2355410c9205008a191429c853b0ffe20f420a84891ae6128c6bf81a5089246e406987a28cf300d432285390a76035c33c87d10fb220f43d684910016026233cd0ef23060b3416082191aca358482e8d548a4b00d43228d390abe15742ba80410a4a1f4433c9307005919e607b8d6105824082046c6450b06361c6a88d390abe157429c853b24ea015c01f808d1a9219e401680e501ea124441f8833082a35cc231901c8cf349d469c80c90cf114962af855d0a7214ec3ff883d082a12446b980e501f3020c016408d8c8a14e429d885d0fa220f4244849f029e35ea038c5831b0e354469c855f0aba15d4a158d7b0816350493a80570a4a353401f80f9005a01c406486791a9200e442e91b70fb21f546b987ad10da023404c8d5d090240aa42ed0ef059a05346b2467980fe4072292cd510dfe160c6c3942b1af612b429c87d90cf221742928d7e8cf3354401d82d70b06361ca158d7b095a155c2058d41235e49d469c855b0ab215d43e887d90fae1f543ff87ad10e621b420a8d7308c631ec6a486790e2235a4a1691930d6e42046b280e91ac20b749438f58a85b160c6c385750aa2179c240918f049a357233cc6790aa243eaa15c55b0aae130c1fc801d215914963878524882b14f429c85c50829105e03b8416891714e429d80eb091550a607c802ca84f139467d54258f161502a11c78b2025508602384810f45307e27d8499092a1a9460f541f8d6219a43448ff4a83b1c442be85e4a44f085c17e81eb0a9a1f442a89226a54f4714234520d87861a8c3b751278be2449a75ec08d241916de030941c8b6b16dc2da85729cdf3af416b82c11cdd480e6de92a7240550762d183f69d7b39341618ebca83715842ac85bea83319641535417890a13c28c9c5812325265ea0b8a3314ae19bc4cb5417a57228bc3358986a57319a495c54158cb6195c3b754138d4a1dbc32d84d6a823337c612866b19b9503e66683e919ad50362cc821282431944327876e8233046409090e2a10702f4841514d8152430c0d5914d2211502e3c0902309ca20c42a28529267150263e088230795501e34f869d0ae54cf62f9933ca80b1e241a693fe8bdf1e142f7869d0cf61b9286fc1330d46437c1a48159244645da93ec6ad09ca49f4949928f06824a82a01c34f0b8150061a488a48da303bc3688418a7ff0e841eb53fd8afe451a9fdc02508594fe680e91750ada3ffa988d3110bc948e633d9238a7ef017c1fc53f5870a192a9f9c3f3262e4fc62cf876ea7df49842dc52bfa57e4fa61178bc70ce62f629f0c5ab170930c69f0827718614f8e0f282729893005c00f806e98634f841e280b30a6645549f584e909ca151c867875d0b8231249f1868927d204540a28151029e30c406790ab03a636a40cc8321054a088c15893ed94ea12045c24c31816614cc22a844f219a17d48b081b102d610ba549cc31090211d454953eb8a66150a9f0c53327c2150a9f3c05b07e94f86059853327c24f9c9f4d0cd03654f9e0a79109219a06c29f2c1d907a14f8e1d5811d03654f868aa8285016614cc1d2907527bf05440d94ff38a26121c7f953dd826605520f8c03b233e07c29edc60f0f9d4f662d586c2a5df159c97753d780de014402b846aa7ab0fcc9e9c3f927a3016c23453cf80ae01ba9e6cbc70b562f129e5c33927154a2694483d2a79318143a153c7839202a40d59325024202fa9e2c5d9084d4f0e1d093c186960f5a442c8251042202c408888506154efe3b2875b0c814a4e09f8c2b10624a3c94953b9874e42ba9d0c681272f)) (q (ReplayFast.packedGroup 6 0x13642a443bb8cf21ac49aa80070a7214ec3448d0b0d0a194432783bb1a46434c5b388030ede40fc1df83c31926330c6398377065e1492401c53b07764d5429c8d232482187c63d43bb800e19e43588d0b0d0a193c32893550a762b9486983bb19621474401861f08f62d8a401d0d30eaa1d2c29d876f207e0efc1e18b2f16762c942a492c5065e1364248c89f11164b321ddc0070cf21ac468586850c9e194c3288643247a1a2415785390a760eec3b78d531a7634cc07884911086200c14a829705fa0dfc292cd3505d634da1ddc54915ca490430f8d0b2682148400386790d621a1434493550cc21d543a881bd036e1d2c29d84d907760a6c6388caf0a4a0d2c83a83730e3622843e381950886361a657c32f25d531c623d8c708a4b11ec65f43bb95ca490430f93550a76338c00386790d62342c342852507752b9600386790d62342c342923d26aa19843aa87510a721d2c29d8d41086243dc65885210a9213646a681210c3e347c6578481197a09f45724d4d8eaa14e429d83bf0786354c6998cbd18de0bf49754d41a6aa001c33c86b11a161a1432786511a82187c69c876e9a8314e429d8ce1000e347c8e98d3d8bc6361a685d3551a15349619f90749a17001c2c28557098646bc1ed4caf870a423c44f888b195d32c629c853b16c249045a34bef97de1a12657c5ab0d750db60bc870506d932361a883d698d3228c574c82b07a119e69aa853b0cf249048e08ce508fa11ec57482811a4930d62cb91ae8cf34d5429c853b0cf12fbe2c385850c81130e2618d8296ab0f4c8c386bc96a721ac8154833a0960a12406c55f0ae21a123abc7571afd1e8e95486ba8eaf10fc6c346778b0a1a12292c0070c3e118496783db8a4a360a1ddc0070ca61954321847b1ac20eec29c853b1ae635dc6a480f1092240541ed43bb8a7214ec1278d731aee35740788491202a0eea267c6532119098e2238cfa8387001c2c2808d9af610246c14071800e161c5a98d86800f02342a4808d0a86023426780070f021e2c83480710eae14f40db85270a56070c6548cf919ea2d3c66685e30f45070e267852b0a4e143c00387810f161e1c3ad808d20d2362c3ab853d037a07040e1874b0cee32bc41985e3088632c46858b550c9619bc1b98377186a32340bc836d053242c492d828718d208d45f7832f24ba203413148338a7a362c3c38781000e1e2c657808d20d201c44198cb11a162efc3ab81b706720eba419c53d1b161e1c3c08007099e149c33b878b195e14ac046906900e220ca657cd090cd2341a5a9c4351ae520ce3ab853d036e19a42f18caf16a61e8e1c2935e800f001c04684cf10661d749648d3d0f161e1c3d14d3d8ac6159c1f78d3c9067133c04680071b1614f429d88331a821d7c3c3878b0f0233fc6948d252482339423f85e315d241dc2a184f7233636349168d909a8302342a44833811a15246c58d550cd23534267808d0a7a14ec3c587811a02490467388331a8241da6aac53d0a7633c42679241011a14ec66b85490f16354623d8d0e9a9b02349d348338d6219a4419847f1a4d05ce0b9802c9a8335ec254849f1afe13dc6bb4d3da48611942358423039a42f42b94aef9af60ff46b74aed9af6102c6a0483f8392118c28645e78b7e1902267c5390a76133c33c853b0a722bbc2678d2315da362a267cd3d011a20fc2a4878b1ed6133c57780071b16179c1f787a38b721e8a69ec08d1a5b1d742a44cfba7f615ca577c08d08952bb63348d0c90fb0e1442ec0950c9520fe41f808d00e2001c2a490990ec21e1c07e84990ac616e46c1483f811a362c29c8f6b0a921e2c3c085e7018a20fc2408d151a5619a469645e78a7a14e42f38cf2907f2b74576866915dd135e23284670ed2073426b45a988ca119c3b285a88f2705e4894408da3820232129c7811a790236272808d1b1614f429d87930a7e094c2938529107e21f467887bd10ba41da43eccfb1b1619a443e4cfb8a7a14ec67f885d08fa41dc574487d9b1614f429d8d0108fa217483b8832907f3394673866919ad094e29c853b1a42094c67085311a1a19a469142538a7614e429e8cfb08f611f468f825315c91e4e27285390a7621f43c98ce108f620fa43ec08d10fa142c2a3487d89ca362c29e853b10fa333c678853d0a7633fc33490ff1a01179e29e85390bcd34f629485469a0b2b14681c48119b5217603880070eca1db430f93ef1b05105630f8468811b139442e808d1a06105423d85470a761e2c6874d0390ba02346c5853b1a06341405d8ce49a0b14ec8e085470f1611ec6924d038cd2151c3c5878118f7339c23d8d26953b14f429d8ccf10fb14ec29e847b227233f242ec53d0a76139442e841f238233fc6c590ff1a0219a4678485d811a13943c94841818a11aa41fd1391a3d1e4e29d85391b1602ec6908d0d0a7214ec33490ff1a4502366c585390a76139404685270a62343469186690cf34704690408d89ca14f429c853b0cf202346708cfb08f611f468f901b15c9023627b867909ca362c29e853b0f2633c46b78d770802129c0468d408f27139433c80070f46362c27e853f0a521e4c41f861f25e120fe29d846b03a203143b786cd0f7a11f4419caeb0cd22ba23dec47d15b51e8e0388d828f2714ec66b8ce70cd24704672467989ca14e429d86790f26338233cc6790f27) (ReplayFast.packedGroup 6 0x78e17e92270006078a0bfc7d103f2152c0bf41f98ff61fa407882af2136090403c800b05da201414b417f8fa21fec07882af0aa2171c14b80e91a9605fc0a68d3e82ff0f046c282591a8e353c6a9942117420a0406b8a7881e3353c6a983c107860f1454e80f102fe359c15c8bdc82ff03c454e8d4f049a095412b8d5b1a8e361470887e90fa243bc8c182bf05820acc6a58d891a8a358a078ca9d1a9e0f041df817f1a8e00e407882bf05820ae41598d4b1b12359c6b18d45049a095c6ad8d850afe460c3ec87d50f5a21b40fd83b30e121cdc0fc85ea83f7095c6c2824d1ab6353c01c817d034e465c0fcc4451af905fe127825510a503c654e8d4f07820f1407883571ab64714128824f1ae236146a385c5087a15fc87791df21f61f641bf91b481e303c46a98d4f03be359c126825504ae356c6a38d8523be43bc83687d102fe07fc0fb89210f2105fe6a782551a8e095c6c290ef0fa209346ad906d23be354c0ef83c312fe1e440fc8b7681e30f141e18d531a9e2a740bf81df001a0a2c1478bdb01e2359c126825504ae356c6a38d85047215fc87787d10aaa07ec5bb40f1953a03c46ba83bf07860a2c5fe876707821d841e2837306ae0de45878d5b180a4714128852f23221cf20bfca9d1a9e354c1e1817f1b1208f46b1821705fa2dda11eca9d1a9603a403c8d4f1aa60f041df91cb0db21b6c6c091dd1af2086c3dc81f1095605f40c38d7d047a359a0bfca9d1a9603a403c8d4f1a72354c1e083b5077e19842c086470dfe1f443ec87d70faa1fa43fd87bb10e621b414a8305060604340be8187030205fc6b3824d04ae0ecc6ad8d850e120d6c2e39269262219d4130825f0eee40a254ecd4f07820f0c6af9199233a30cc6ba885f1a9521f61bc832f0ce921e607283c10786467415282e31aea03ac6a548539ada359a426c037030e026a421c57f2072460a41fc37f18f120163238d8890070bf46af47578dae310a3a8c03f24ca066c80e474b82660f0c3b788a506460d041b391c28bd7171c2f542d98eea0cd44308825251a208a0b2c3d51d75043e19582890d321bcc3b8866b0e962014443889905b60b6494286bd0e361c6425585770ea2205442c835d02ca16c401d81ef021e1f623a8c66b0de61dc4144832b0e96226438d850f0d32221c40282db250a136408382af05f61ac4405925d024a48fc1a981588e97202440891168e9305bc29581ae8c53144c44644c38a2a21e21ddc7490e8e121c25f84f1037b214c426408d878a18a43b74071815206c2003c53d000e06f429c808d0a76509a003c08d09ca01c4293808d037a001c8e083ba87b717ec32043bba0e614ec29e8cab19e213643aa8cff21fe30c42a386891a022d443ae838525d632bc290832518ce35ac099927e836f165c1f941778f02151a038c071011a13940de8a9c80e302340de800700e2138c36b83db2216130a038c08d0a5614a427280070a761d2c0db853d0ea206f45a88ccf08f611f40388cfd15a21a141dd8283195501c600385870ab206f4038927102ed19e629585428777340467886610a420e148e0868919fe0a6c3de832f18cd05de1dd8d8682e705dc0b940f9807a03e2285c34f0d1902360de8aed011a49d457743bb888635220e1c16f035906f633c83bb000e1e2c3c09241038614fc28584230a4a1d5c33c83bb038614fc3c0878b0f0e06f43ad800709ca1a142c28689248214ec6728ce319ae200c658816f201645241d581ae900714ec67385210b56364a0e1c3bb0f021e1c0e1467987761e3c4218679037a14e429d8803064a20fa421c6790a760eec3c585391086347c3c78cbd15ca001c43e85870b0a36542d68bca908713944214ae5800e19843aa81b70e9618c45aa487d87761e0433c86b1037a1a14003484387761e0433c86b1038706f40e18006907f1d7427281352556056233cc3bb0cf206f400384e523821e040e146798a7214ec3c38d208387070c34241bd8776001c3308655037a1e1c3c0878f0cf21364272875d0eaa14e40db874b0a76348c65e8d21107e454429d8539108632f233cc3bb0f1e1e043c381bd000e19543ae86610ea214e40db874b0a7619e46918cbd1a42150c287883f0f7a210e192832f224631ba41fc5390a760dcc1c2837916c2400c64847bd8e3644cc98f46798776001c329875d211906f61dd875b0ebe001c3298679083e06f4805855b0f0e1e2c3c0878f0a861a248cd84d90eae13943aa853b19ae339c6728b47193e32bc14d8c608cf3119441f8468837b19e41dd80070e5a143c2ad85690ebe06f43a5853b0f161e3c920852b0c0e1ef423580c510862b9465f8ce316c621f45734ae5800e19843a881b70e9614ec69e8b47193e0e141e89133211d210e5758d2708fe339a3dec3bb000e19e432985630ec21d7c3ad883f08d213fc9fb81d28cf30eec00386530eba14fc84645258b0e181a1ddd355077614e429d8d0d2482335c6a89355077614ec292828115b5149629d83bb26aa14e4686924119ae034c3de43bb8a8e149430f83bb26aa14e429d85290a62347c23d8ce08a4b0eec33c9355000e14e429d8525064a151c294873720ea200e65e83391795149668583bb0cf21ac40038525077e04843c1868a8a4b0eec9aa85390a7614941298cbc8a4b1d5433c874b000e198429286bf112620ac0db83d28a4b)))) (q (q (q (ReplayFast.packedGroup 6 0x2134081883095df194c24c4aed810a021c2ee467f8ed21d7c3754577a7363b942bb8ee28cf719ec33f8572818f0f14063808b03a52b9e1c38c8095cb110c71341f983f238fa568c4351f8d2a7635084d292ff0d5c788494fa47a0bc2496c2011c69248653d832f14ed23b6223919a87f7187c1fd4883826a1a8427384d290fb0cc45fe48798e2e21d643a863290a736a4855405d82660172426c6ad1d8506160c28ee6903b13dc99c480f86fa0a24623916b181d20162ec84fd0859200ea0a84988ff7158c2ad85b88fa713f49e247b985820b4c16b8e6c8f131e2415f82d11ecd1e2674182b91ced1c3615792be8e171a8ca00467989ba1b0a33ac69709be4f62324c37721e117ae0b0837f0329172e3c48c8c8aa72c4459a8b41165108168ea888283bf1fec0ef864701d215543c88205246d153632c82ac8a5f156c303426d84da413a255c39524b50f7e4ed89350672285a1e4c03f28510ed62e2903a871b1dd40b1851b0c950e2e1bb90f102c242821c4c5570ac61a321acc37d021d0cf627c84928677376c73d43058c4e46ba181d2b7171107ee0fd8e4285ff504495c92ba852f27644eb802c852b121c7c842938b5a08c2147c7750ef233ba11ec43100e63f2211ac441087e3902100c4371f5507fe21b8edc83f7110c7f341f988863f8a0f8c769273e0c820f6c5d3085907ae7d083ff1f2d078e71984371f05077640682f281db19a47fb404f8cf215243ae806d009e1d8409a92c909a6135402b80ed0317040497d914a830b39bc0bfcf6f057e3a4a089d37d177216ac5db4097807240843d5809681e3159c2af85ba81db037c0e9404f81c2013a040c56d0abe181a039c56b0aba181a027d0990a8614cc867804f0a921d8406f82570102181c2b5856d00e502062ae855f00e74eec3a8914c809f15243b0875f0a8614cc84c86791ed6433c039804f07c60204344880d07564eea040c0df26d60f8c9fc889b010203b423d8d1881db11ec6df408199ae137c66e404fa13241dc7e4804e80e709dc2a185330a921d8484c86791ed6433c0398ebd1f92037c126936b0b82020434481e7023a4eec0d590c30ad605b412540738a8614cc03685490ec21d7c84c86791ed6433c06f85c100e603b49b5808081db1a2404dc3ab04b502060408fd9013616ac66d409b9fb619a42d5937d17ad02062e08ce517723374674937d090e3fba039c0df1f923f641f180810aae15842b18567084e3ffc342846b07e249146d493f9028e01cc00440819f920f8c7ec80df04ee46bc888884108524164213802503a615642b493f9229a051c342807387563f6c9db86b51dda4fa2027c04909b61384672404999b611d4666400d83ce4f8a005cc2b251e4a82004d14b0355000e1df83c3076a354c69c81df1a9e03c415780031ace093412a825707560eb46ad8d471b0a477c01c85c721de41b43e887d904c21fa43fd82410092362400580091ac60ba46a580e9246e0c140ff81f7001e23b4496894f03020f2c38592e48013171c87787d10fd209043ea886d0fae203c3ec87ad0ff641b412f82610afe00e410b8008801701246c48d4f0006359c12a8d4701e20abc12b8d8521de1f442bf824d1ab6171c01c91df1aa6077c1e083c31abe467417188791aea352c1ef8645094e077402740098b8e0d641ad864705fa0a54006800901da163c005807303ae0cea039c09703b22c82024c0031ace09346ad82571b0a171c12a8d4723be353c07882af21de1f443f482410faa21b43eb880f0ff6354c836825f04c215fc01c83ad03be34e41da83c3077e0b9417782eb1abe352c6b1835906b603a410b82fd052a154c32487910092002c0c081f08017071441488650016317487485e480171dd43b8833c800703c41578d4f1aa60f041e280031ab64714128824f1ae236146a385c5087a15fc87791df007243ec3ec87090e221eb46c4884d0136352c0be837f05da0b9c58f88031ac5000e07882af1a9e354c1e083c300060d5c6af919d010235d401c800b1b12062c9118d631a96085c0c380eb233e07aa005c373046a000c1ab8d5f0102023c12d8d4f00720f0c1e0919d1aea03c41578d530b02123432287d90fae1eec439880f0226352c16f91d11ac6158c10b800b00e61ac435a90d11b0101ce3e9833c8017353c00183571abe02041e183c1233a35d401c848d0fb21eec0898d4b01e20abc16f8d631aa6085c3eb88730fa21fa4322858107be477c0ef887d00161554100823e80170f141df823916e1000e0788d4f07820f0c0018d5f233a02046ba803900160b7c0c5817f1a9636243ec87bb0225002e1e183c10006357c8ce8d7507be353c040803923be03c41578d5303be34e41da8d63042e07ac3e887d90fae1fa43d6881d04760904130825f0b96002c0ff830105fe003c03980e5055a19546c481e3030a071443283c90e1a0e2a0f1c38d012e0e2438681d92051002e6a78d531ac6085c1e083c31715000e07882af1a9e354c00580031ac6085c17e81ed0a961532001c00b01e2353c1e283bf000621ac0bf8039006a351c03c8d3f04b203841768d85050a36242e3862f283905fe07882af1a9e4084246857f23ba36248d68d84800703c41578d4f0ff607e42a585512042000c14b400b81e20abc6a78d530fa21fa43fd81e31ac607e40bf8551052e0a4c00581f70475) (ReplayFast.packedGroup 6 0x293e24587770a1e278c8678a3d0dea15bc013801907c6075c1bb8a57016a2cd47e48739239e293c41490e8949f0ddc37a8a4e966b235459a93e494af0ddc51e86f514ae43c459ac8290987207c59a84c294af0f841f18c0d06ee075c2878a3d0916295c047913d0f7e1f044288823225a223498f832f1349295e1bb850f147a1bd42b783e31f921ce48e790f11052293e3e3881f21ba130c2538fa4948f18349734a3d947a29144f189ff07c20f8c5238c0d08e2283a523c9ff08fe23724f1c3e30a62278a51ec3e30bfa28f4298844c947b433c01385fd00320f8c67789fe918f1e0c4634a2f890e39d250bc6970d322dc2502c60d0c3225d24a5c3e107ca1a5c34c8d3291cb177c04784508917122c4728a0518e2149c5238cc3147a122c5178ce7142e0f841f28487122f0fa47db48e589160a042458ce7142e11cc472448b8916281452783e107c6245c6068471142d245e2458a051a9a293a245c917052e09f424549179a9610c448b81d70a62295c1c2848b0a4e291c378850f07c64d642ef91368917352c21889170a4e291c0b1853114ae1bc469d850f143e0f8c47281d5129611442ef89f10a7e342c24582969a1728bc8258d5118de342a6a8c3871a15252e6a58431122e23940ea8527148e058c2988a571a76143c50f808f13e214fc9fa8c61052e252c1b983871a160f5a4a5cd4b0862245c2938a4702c614c452b86f11a7628bc637822f073e252c87092571cbd352e1f18d4b089a353e12c844e9a9705dc6a54d4d88fe23926a5ca05149e28bc52b80730a3a178c7ef451187c614442098fc490270f841f28697102535261c98b609a8f0f546dd4d458aba15942df4d41a42e199269fc75d114934f614182969a771dcc3b88a4e9a7314ec29c8a349a6f09fc303423d8862009c00c83e304fe09f405a823c9a6b0dfc86d49a587c20f944d2915b1419204e34c8812927f0f841f2893f22b6249a648c3e107ca1a5c34c8c909a6728d48ad89ae9a4f0f840708e969a470e141c64d2184fa02d2680c60908c932062048fbc937b02e405b89bc943f287c26d84df1a01287e26c8c81143e13848e08a3c922f245c2998a049a3f0d2c83a4d0b869608ba680d1c1145d33fe3078a1299fb0d141e38c6121c236ba672c1d702c6064a671c6f10eea1c6a670c283258132061f083e5240131ce845885898231a8c18e4801806e20025b0c16d06d12d4e3f48b52966b32346618531200d236e9d5848111b527c62ae856513e242642de49f193e227d61ff8fd893e30f847dc49ed8f2614da4f4c27f052d27965b08b3493c7181422649db89da23444ff49d98c1e18344dec95f180a27da2c8c77d26c1081e2c88206933b0f947458fda92b71d8c39e48139372456c520471d87c20f8c60642978e3a27d414b90ff07c20f8c6069300852f3184142871d13ea008400c802b004e256c14b85310e3a27d401080190056009c4ad82970bf6204a4adc43119ce32044ed48fd8a662346059844e90270f8c226471d8e3a23f4618881319ce4c02409c71d11fa30c44ec83e107c6338c4f6471d982231844ad83bd07c633948e089f118e61dc467e89bd06fe34043e788991026075446880ad26b2113c2ef850f0e39204e4de91c113e21dc46088ce519fa31844ad83bd18e63404433881310b20a1c3ac816119c20f8c1f287a1024a33fc4f2812d133a278c4f485270a0a1d8c870832293c731844ad83bd238227c463987711822339467e8d010eb226f40b08ce10f42278c67f835502fa1c2428d92fe93c733fc4f289bd06fe47044f88ce5248227a428d8b6713c5340629c853d13d249044ed49bd937a2794661c135198526f68e089f10ee233f4630895b077a31cc1f283e3137a1e4c4f492d513c533fe0928cc298230f8c1f286f3182133f6630895b07c20f8c304861908ca276a670cc6112b60f841f180b7017a33844684ce58e1233940398cfd25e627c267ec70919ca01cc67389db19fa278c1f283e30f2626f4630895b0c3214f44ec852318e64ba267ec9d902fa1c2423889ed0a6e44e2672c9d902fa009c00c83e319ca27b4677cfc919d30a0405a4ce787c20f8c5e54ce587c20f8c671c47f11a211c4670cc0d13b5318613b8c60991b14a46464cdb8f721e22666c3e107ca14ec29e8a0d09ca4802661c3e107ca13942684cbd9de2089c70e4cb1a2b62682655c3e31f91325e1f1823c8e2b36cc37687151b75324e1d490ae98c309d46304c9191ee456c4854c8d87c60f949084c8191a211cc4ec4c7b812a17aa639c3e107ca1a6434b899d22b62792630c27918c131c61f185ff089931be0848673223d319e295850698c330144ed89ed08f2234262ec37f231130163158c04982326f4378879313d130161f083e3019e11b2283c16f0a0d2ff628e851114952f762038fba97b711fc5144bcb8c3e11923a2c0cf0e892dc64d4915b143d2d9e3788c030ee219a442892d696c7196c2494b61870a154a59ac553166a304215dc2bb05a61e2215dc2bb1caa0af472342bb85760b547624b558e621c9c3b74b5187363cea59dc133068a0c84598c59f0d5a46ba597c3451b5d2ca62729068964b0de48c445d18b3e1a848d741859cde06122e7c5cf0ba21dba58fce991ca20b047394b118c0617d42b946eb8efa1baa587d3130c5b18b45988385192d18b61bb862c8207)) (q (ReplayFast.packedGroup 6 0x1474334877107721174506912d25ce1864428896d11324b14630445d87ca121c7ea4167891606543b886f30ade157406886850772287c1f083e50c22319c37a89fb13fe19a429c851302ce456c4fe86971fe6121c3148ff110aa214440f853f1116226452b88650d761c5c50086090b4e177c32041678dea27ec0ca86110916287c63389ff13421a6422e81668deb0a0c30846158cd21dc450f83cf0f7a2094289888b12964b32308c1950916039c48386690ade157406885118d0a0f846a2910c8a0b281467f896088bb28bc0de8628832b039c068891b032a2824141c3e311f9065606883e107ca06548ad8a410a76039c48d82830916204c51983b907c60f642828a4b111a207c4918a530eee11744328d011435141606880e718ce246a1ecc50f0a0e2ff20cac0d101ce246c6338a4b09160ee451982831372065450d83d908de282222ec3b90eee291a1ecc0d101ce30c448d41958a72204c50f83e107c60f946028ce712f6294c0ca877710ca213c51784d714810eee4688a0885070f8c1f286ef0dea481c52541958c32183c50d8ce714a5039e24580d10a22039c519819502c205f41aa802b004e0f6414187770ef2294c630829719ce31c4293817b1496077c1df8a1f0042009c1dd812519c10f661f183e50dde1bd452585270a090a0e24583b901a214440738a33032a204c1f083e307ca0a0c50d8c0519ce49044bd8a5309ae34e4525860f08ba2902141c48b01a214440738a33032a204c23a8a5318e2149c525828304f225ea141c53d07721864432881f111a077e6618a40832b0f8c1f2850f0a2a065452540e787c60f94073850f0a36148451181958a0a043e3ad854681cf0dfc24587710de603441aa8a1f0ade00ac4938a1701ce265c15589870e36043c44f89a911161afc19a8cfd052d039e49382af01ce282c0ca81d703aa0a5c46c828308ea28a20cac0e7199a249c5058a1706fe122c3b8851103be25a463081950c1a184430a8ae9124e22dc1bf848b0ee21bcc288843107b2228c38d88ab18ba198c819419586fe1dc4379816107721d6496c87c91056206c33381951a6a4a6c400885883bf0dfc379816107720f8c30c875910ce1f2443f819511ca3172073c927142e0dfc24587710de614440b083b907b2301438e8ce712d2236451481d5016e183c49881c10eb24b643e487f91036199c0ca8d3520e2099442c8075006e039c11c81df0f6d24c61f083e307ca490426b84651a72182481449278ade157406886850de6122c3b8837f0cd21c6c44c881110b2227c445817d06aa24c47d2894707660f1c630893f07ca0cec14390e11b5e3cc426182fd066e249a49fc3c718c2287c4ce83e5064a054c35f86c122b2373487086990b4e372c49f49478ee20dfc37986690e36228c4158947064a0d2c94d8296928f0dfc33487710de61c6c44c881110b20a1c17a49318de6122c3b8837f0cd21c6c44f8847143e24b608384b48e8f135c50d43159466292c66183148a23034428886f30e8e2822288c0d111fe1442491cce710bb11bc50d474781a223fc245851110ba1d1c64b89e912464dc247fc8ff0a46147c51948ff941214844fd451181a2122c1f083e511fe28244fd877106fe19a438d889911461fcc415866518c20a5c4af827d04fe23545008931137a27648228cb10a2123fe245885d01a2325c4f4877926e223fc491c095050223a247fc17d01a20f8c1bf823d052e075c6e1913690bb05840be80270032023c05a827d052e1de41bb864a8a2303442458a0913f627f43b886690a764bf2068cc8d01a113362d6928a8987254c4c081f712451176969888c862b122c1f285111f9e121c5068ce72756495c2d58fdc81a31e042a390cf13c628f4245850f098624b40688a0111fe27a40eb8377099a059e66189fc81a3130c2878a3d0dea14e41dc848b07c20f8c1f280d1180a31843bc81671426330c209912d14724eac40f869708ba3fa20b3c27901a3130c287802706aa00ac867817b147a0f8c0b3897511e2339c4b0912d10b61f240688297227a023c2fe8fc881a3278c86783e301a1059e261850f004e0d5401590cf02f6278c51e83b909160f8c0b389131922339c481861925ce1de414b80d1a1322cd40688fc882cf24b4261850f004e0d5401590cf02f628f42458315052e075c1bb816719ce330c266846f141913363bc888d15d2216a0b3c29706ee1de40b383e107c61334606846f1425133614b885d11c10c564f190cf07c641a459a8fc90e7241d4068827d11c2251c87080951c4e07dc1a289b281a31ce483a83bf0ade0084013856519ce0a0c31b80d116aa074c18a84cd0d5d24b6261850f13c628f437a85390772122c51489fb142e339c505912d103e09e44b4861910ca11cc3bc8d3d11b1130e28789e3147a122c1f083e30eee130c50b892d0c1218342328a0a942f122c1f083e5142d24b64fd83b907c20f8c97388c79416303423f88d88987122c3bb850f13c6433c51e86f50a720ee41f083e307ca130c47f8c9111822194973881f1206223426b890a91830f841f186090c1a119448144c38c5e278c8678a3d09160f8c5278297166a130c7e4873904fa495c460837b08fe231a460c3e308fe23042d6892c8987278c37a85390772130c52b4b35804e00646904a578eee0f841f289d910ca1a5c34c8cb113f9) (ReplayFast.packedGroup 6 0xd341d182f28a2314442e589650ce615961cf89508a2325dc33489648a1707a40f3850b071e0dac3ad93c08a1707a40f38d4911de15c42af8951072242e41b589790eb60e1c1eb850b0a221a342aec1e90f123b62288c9790a1623bc4a883870ae2157c0f2814d0b961a1c48e8f2d1db208646fa450b92a219ac1a8897684f705e413d450783d2079c1cc90b88a0b14844b244ed8ef6023c056827712ba23bc4ab837702c2192c26bc51f12c9130e2af85710a16203225fc35106961a2224fc3b11b41127600c937320fd12460d2848b81064482239cda916622292238c78b219e2fba22ec62103e111663ba9217079910ee12a81ae88270eec92843e98c763f221f2c0b5224200f48bf43e380321c0438185b487c322f403388ea87bf253403388e687b30b048c943bb88160ff46fb433f893e3f3a18ac4a9093a3f5214bc37f18410a0e79284371c4909ee0f481e70e0a0dc211ec1d703aa233a10ac21507060e045af4215987e0e1458b41df8b06181a00cc019143e13a44f841b99b9637320cac69b145d009e3be936280430edc0b18bfa8033330c013801907c20f944f189fd0042065448b89f6832b009c4f1801907c20f8c6738c0d1402120446a4021803227ec802801900420f8c1f289c10f2627fa039c487005712fc0dc906e804f009c519801913f60f841f18283120e00ac5058ce7181a28a424088d88057001c1f283e30042271c3c98a230de2122c3b88a1708ea11dc51488d904f625a41de86190f9e20843328d3c804f00ac0138019091601cc3348533141101ce2b7855d0a2100ae013802b0ade1574342801907c60f9428380731fc2276c7ea40738032122c1f186690775009e015856f0aba1a1424583e107c60f940138073032a077c334891b25ee14547e78fbb090e11643a38a4083bf0f947f08fd509da243c29092f6832b15bc2ae86850042122c4ea89cb0cd2144c7f040738ade1574342802109160f841f183e50f2616a44ea89c30cd242a2013c01900420f8c1f2802713da2702013c02b0ade1574342848b07c20f940138fd51f6e19a422c8a1b0e3a339c474848114a5009e2b7855d0d0a009c1f183e12152149c6618195090e283c38e8ce700e623720cac3e307c242a4506871d19ce236a039c4812755009e010848b07c60f94013402b8ade1574342802109160f8c1f28fc31f96009e33489d50f26292c24381de803300841f183e500e6339c00c879308de270a00cc02b00e615bc2ae80190d0a339c245802707c63f2c334885c804f006401580730ade15743428ce7091610d421b80270cd23f9c12c8e42804f292c2098a1a8033065410a853500e610c4013801919d1085603985fd1955065689c807281cf1bf41ce90c080e706541f283e3004201cc4e787930056122c2b7855d01ce4eac867868514a619a47ea40e780e611bc0738a12832b01cc1f283e30042273c3c98a4507c20654509841319864eac51c83e91fd1065603983e507c600844e787930e3a244c218802700320f9405a88e1012a039c9d58e3881cf0f841f183e509ad01ce0ca807301ce008424583e107c63f242ef825104ae14d4238847f042a303413e827712060a5c28283df126a075c9d1421587c20f8c10a90a30392119c46b421588fe23320cac0e700e6065492b8d26832b10c401380190a6a02d2039c02b0862122c2b7855d0d0a01cc0ca86690bc63f9a0cac0e7086200841f083e307ca27543c98537192e06a42388a1b08ca1d9412790c681cf00ac218848b0ade15740bb868500e6065407383e507c600844ea879300560c540cac43111fe14741ec891a82cf09543a140e78cd23fe2068cfdd1c7e10ec7e3402b81a2339c50582810055034651483e107c611c4463402b88e62362010c48b0772039c0ca877102ce00844838a1718ce288c28b802b0bc628a46738a0b25ce186410a402b82ce065401080e7120e319c5118517142e122c3b886f301a2287c0158997130e1c5c44f888b0d7e0cdc49d402b920e319c5118517086215742b583ab047a181c0158ce7052e4404505423d87c63e8c7e4837901520a5c46c827f17b5085613c8968805715742b58d368043122c06880e7032a059c19f823d18ce15bc28e86690aba1a14308845d0922318414b8fe1004209fc64b40218042159410a802b07ca06a458e8fa51e620df426146118cd20f841f183e50d2e1a644d590a909ae2692248cc6706aa00ac2b782ad0a3a19a450f845d052e1e3c9ff83a1064a4b344488849125a0bda22ec51d0cd21dc450f92c5113e222c966832f135e330c22e89aa847b14743b88a1f192223dc11e8297065e1244962433f8c220cfc1f083e522b6059c0ca851d09161dc437980e70772319c485853b0c521f3c30483e107c6119446089031226186413c88f08c230cfc24580e718ce324219fc2fb02ce06542458669086215bc2ae80d10d0a0f8c19f869712963f2c20989a519ce10d40398fe6867f059c0ca851d091619a42b7855d01a21a147f083e107ca456c0ca848b0cd2059c218856f0aba03443428a1f0a6e184464b81a9034a26747d2853f06f20df414b83d7067e262c22e898c8c2334e428e87710de60ee46738611141e28d431487cf0c3225c4630827b06f223740ec86150672250a314c6690ee21bcc50f888711324564962871b064a0a5c1b990748c23))) (q (q (ReplayFast.packedGroup 6 0x15ba305c001045e263c4be85ad03ee41143f082308bc307a40f388c506fa0e1c4658d49117917262af856d03ce181c2dad32704b515be00081e5122224542b788f48b5300040f289cd13a226642b7c5ad24ed15ae2e581dc8acb172c2dd455d9b5e249229ac1e51a8e088a0eec1e906961e0c0ee4511868214160f481e51b5d0f6e3bf83da801b4d9c43d92188003000413b800c89af49542d78a4c87471454446400d800209e42af85670b7a00321afc527085d003600692ef18923a5a1a6c1e5197a366c6cc41fd89860bda0dec37927c90036067862b001905960de888c80e3086c71a400180e223bc0b28959069a25e41c281fd0002007c0f28017050224741af93b30c7601bc6dd435f869a25e40b2895900e223bc0008281070a1e2c0479327071a25bc1a8c5270a8d0d3600081fd00e2079c2fe825b05020a2e87f932683fb07f44bc828b21fe25720fec0710e1207f41ca89570de623bc0b0816512b21dd4000828b06e6075c31786651052208441187c7102221fc1af8505227a44dc4558b5324d10a2e0008281051605944ac807111de230c04a834d12f21dd40fe839526e2255a0fec97911de05944a883b303fa09ec4b7434d86e605944ac807111de075c28583ad12ae254489e835128110a2e03884d711dd02ce05985ff276501c600082811186455423e895c8003000403890cf11dd01c6000850b12ae01c40b2895912e61dec0f481d7069a0ddc1d682f705e6041c19283cf10521f1c14590dc869b25441a6810912c90d360b2895912a20e040eb89730ef60d441e7882110220004285895702c20e8c1ae86ef0699142e0f481e7073a42e21d1c95103d207941448955069a1d8c9b2434d82ca25644a8838103ae25cc3bd8351079e20a43e390dd0516143c00080710f02095c39d428b8a1e000403887430c0a257428c896f0f02044637d873e800301c40b2895912f20d3447781d7070a00044a883a3105220843e3881103fa25bc13d8957076621640888107058615720fec16512b2075c1d1882310fe20a440f87c7104a202c1a8838503ca058c28d86f1093e427c0c984f112ee0b0c242870b11062554607896a800325e40b28959069a23bc1c281d700e207a4285929910521f1c00082f7020e04444ab827b12de146c672411182ca14444ac400192f205944ac834d11de075c2859299104e21dc410881110521f1c412888b055e0e1403889730ef622cc0ed81e5072a255c0b08859227614d41a0834f123a03c44aa89770b5a0a2c14686990d7a19a433385650002182c0fe8d57231500063e587cd0f761fc411f800100ea04440c745658b921784319453582ca25640eb929910521f1c0f482f5020e144628290dc8a170d34477897900e207a419282f305ea0e544ab8161020e05944ac838503ae2594290914e869b01c40f4834d064a0d44996895086a305944ac81e5066a0c9c4bb870b12a90d36285882310fe25cc4bc834d12a205944ac835112ae0de43bd8c3112ba178c38f89648a1725e40b2895906a2255c1bc921912e50d3603881e90756047417b407182ca25640388979069a0e141bc88ef06a2255a1a6c97300e213b44bc866102ca25643bd850b11de0d441d58957069a1bcc38c88a3105648640f48325023a0bc2285c07112f219840b289590a2225bc285849e8a2305944ac897300e225e4330877b04f6255c37985051a81142e451882b0cc913b62b8855f0d19127e28d8ce2874705944ac838303d207944308325064e36bc4aa435183d2079c1cd8b6080e325cc03888ef06a20eb439b872f12a205944ac81d70a8a0e8c48e43a98ae2157c05d868a87471364330816512b20ccc9c584e912ed0d46038897302ca25640f481e721720d44276825b07431cd4395854680e301c41a8c165050901c61d8897306a215b40f380a904b6181439a895d00e23ffc9ad43518cc205944ac877b03d2079c1b990b912ae0dd41bb895111de1a044bb811d05e20c941a08955123a1a642d686bd112620ac9b481d9118614d424f434d83ce177c2f1825b016625720b2c1e903ca0594597895482cb0d342e58565069a0d442e581650a16255c9dc827f074a09f44bc897311de230c379877302c207546378964869b0e8448e897702ca0cc413f897301e216b41a685651ef50e861a58951069a09fc4b9434d8a16255c4bb835912f20a2448e816503d218bc2d680f1074e3d920b2c1650a16255c2b881e90abe0dcc1a683a112a209fc4b9891d0b960d144bb80f112aa16b4144868b1ee90e861a5834d86e6142c4ab81e9069a2544179878312f20dfc477940510190d36285895706f60df44778c9312f105960f4866102ca0dcc1a682b105e625421a6c34d069625421a6c16506e6172c4b2866f12ed05961a68951074225e4335897706a20d344a8816511de19840f483a505610e860b288ef19260ea41a6895103d2079448e83a105821ee47848219029a377a1d0c50b12ae07a475d8289068a25521a6c16511de19840f483a106960bca0b2c51112f24ee428889790f0625441a6850b12ae07a40f2834512aa24741448165074e09fc3dc80f1029a36ea0b2c1e902c90d3628889790cc207a41a6895107460b5c16182cf06a23ae21d1c6610a2225e41a6895102fa142c4ab81e90052079400b812306a21c2c4aa82891c8e0b34735434d83d2) (ReplayFast.packedGroup 6 0x7740be926d0a1e1234379861503fa24aa30ac50f02fa0774000855f03ca079c04085270a96177c47687171e4a3b447aa89eb13ce098410d85c98ee619ca2a5c00104ba079c8f7825a8103157c0f2856703ce1724040825b01c216f46dd448d8a1e07740be926d000207944dd89cd1252075c30790f11052207c41689c90a4e26fc04085e31e563b5c10d935e876b07740be926d076a26ec49486651052207c2469139105a2724293828109e707940f38c49264e36ec31d825a891b14844e243b583ba098c24684f3076a13d629089de876b24ac1da913889e707740f3808f04b617fc424448d83ba0a0411e43b582c217ac3df88512206279c3e2813d02fa00040f285270502233c99380b701b2389410c8e1884c71e2c5c381fc841707940f3825b0c7617fc6dd892e83fb1994411887f0eea05840f38b250c2a192a0f9c1dd000a05f493689d303e607f40be820b050205840ee89f30abe15b40f38a510ef643c43258829011e207c12d860724824db4524420b8002077412e8285129a07946248dbb07be079c6f78df10c76096c224932683fb28640fe847711cd07f650c828108ea29420f9c50f03e626dc0ee89f303ae07744f981e903ca213451f894d000209742b385470a861d743c3878b09b24b8c52a8a51064a1a5c26641f383ba27cc0eb894d000207940fb832d1e4a0f2c41087f32106286404c8a49083e281c28f8a3081331454518400583ba00040f481e704f60dac1b4869b0dde1d6c0af816d03e627cc4a689b71492246419681d703ee001404c8b8709e5026642a885b101620ac8b683d326d228fc3bc8a512132138c52a4005800207cc4a6869b136e07dc0f280051d4a1f341aa87c90afe082c3f4886b076900161aa81f3129a1a6c4db81e903ce0da40b68919082200040fb81dd03ca09640028efb1d4638941059093013100160f9894d0d3626dc0f3800103ee079477e81f303ba27cc0f481e706d205b448c8381132a0d544a6869b136e0964208800103ee0cb40f2820b0b9a01ec3f787ad000a07f404c8e211c4638b48fc82ed1c2502662af856d007202643038a070502025447341fd83ca385c7508eb1030e0bb4722400586aa082c3f487d10fda1e643f787ad03e607740f481e706d205b448c894d0d3626dc12c8411000207dc13d81e503fa3a7c70b8005031a026429b87f083fb07a40f2848d000a00e471041f383d2079c1b4816d06d61d6c34d81dd00021d1c3c487b703ee07f447d832d03e6098c12c81e903ce0dac3b2836902da077447d877508220e0c479827b03921c7c27a80010a960f4c41087f3210611a4480454b83b21afc45e44f583d207940f38f0f1e023aac78d87cd0b8e01ec38891f91e8a0bb473042638706000413d81f704b2098c3dc854684c709ec1aa857103d200a40f281e71e7e3a9c77f8f0d0afe171c32684991e7907ce0ee81e903ce0da40b687470f121a6c3db81fd11f60cb4000827b03ee057c1b5875b0dde0d5412d81f304c6151a0f9c8fb070623cc0f481e503ce07cc70b8e211c3e38a44098e230b9a01ec3f687e923f21e643e88e1305da38b4002848c83e723ec1c18001121a07a40f281e703e61f8401c88011dfe3c3403a909b0a96184c3d9809709ea1e7c3fc885a900307940f3820b1df91c7e38f890c8fc307940f38e9d04163a9a0f9c7e90fa21fbc3d6855f0ada07943f0803903e6026479b863b0c0d1f860f28ea483fb00040ee81e903ce0da40b687470f121a6c3db81f706d61bbc13d81e5070a279c28d81fd0fc2096c40082631d4a07947138385070e000401c88490bfe02644f587ad0c1e1dcc3ec81f3091a21e2424c55f0ada275c30380950502233a409c1e503ce387c1058e288133000412e81e503ce10c42ff828501a6463c04c80771dfd098e00c85710abe15b42b382629003079c1c2827b13ce146c00081e906d205b43c4869b0f6e07dc3f8c1e51e691f8612c87cd83ca3ce20fec27b03ba0e144f3851b070e079c2ef825b0f9207f411e8281015a27ac2f189d68f9307940f38efc83fb07940fe8ea48f7300642b8855f0ada159c3dc41fd8b8e079c2ef825b011e07a40f2857f03fa3c2a3dcc44919f507f613d81dd13ce26140f481e706d2057c1b586ef06aa1934278885b0f92064408381fd05e1193632691ed0f651ede4cd838511e91e26495838511d51d1e0ee80010e8e1c740fb87888e8f07a40f3836902da0dac377869b04f6266c4d6874711e91e260f481e706d205b41b586ef04f624ac4a088eb0e8f075c28d838d0c2a44da38fc51312091c760f28f228e2f075c89b46f58eea4fd235fc0ad0a6d077613e81dc868f07a40f283468d3707a40f281e706d60da43b192ac8d1b157c2b385648ce721d4626462982c231ba30ac5df011e096a1a3c347182118460f481e5165d17860f281e71df6086475a41dd83ba09fc528894d20ea00040f481e51892185429a83df0b5e374c6e08de303ee0ae44db8d25132907762f0827f03ba41d42af85671892184429a46158abe159c308c5bb0c171b8483445e184fe251424088be8adf11fc49741dd8ade172c2f081dd123d17860f481e706fa0e1c4948d4911d515be2e581dd0ade019c2f045a98c0e096a2b7c27f20ea0c94000857103d2157c0f391530b96077407886870bc202dc305837d070e0aec0a685a91a92)) (q (ReplayFast.packedGroup 6 0x9f4002878103d2079c85c802503ca01c40478201017a0f8412c80dd01c207f42a48223270208f41768079241108f60f4820b82a20bda100c1e507c203846dd407184fa001487f81e903ce42e40f283e1040214a403889d7137e0ddc72f420182ee0012038c01903ce0f8412d827d000a43fc3c081e9217215c42af856d0ace33ec03880bd0a8e00143c081e90e6a0bcc17b81510a9101c60f280710506080410d81fe80f7082c83a807b01a6159c13f818f047a312429a860b205908f600280d30416063c302827f0ade25120c7c00503ce063a105c0d303b907f63c0913e80f7034c03d81dc83e7097414241dd800a000412e81e7050a17f40c7c28b04b502f605e89bb0702260a05ec37706f6261203dc001016e41d4192856b04fe02f41bd898f123e184403d81f7208a1fd4405916d1652262205ec00503d2079c85c856b017a18444cc40bd800a07a40f390b91252260c000802903ca005c0fb89c50246042472282b91cb102ce282899a8133185c74d40818f9e1a449b2407b91ea0dec4be404b857e39a2006c30703890016025800503ba00040ed8081086201ec04c892b129a24a40f987750502152c37989450bbe183c006866503ae02cc410882326be001c408918b10fe162c38c8579041500360ee800d125502ce28d81fc813301ec040804b000a077404c817d24da063c140854b0bbe02f44f5823d09d6146c2d780b2847b10444f380ad0a4e113a05ec54b0bbe02f44e681fd0a42289a05ec1d7017a0002105c3dd0de6216489d87190c8e17343ce841a831f0774002809902fa49b403d8081000227cc0eb82810a9629442ef80bd8c1e16bc9af409980f600140ee809908be49b204cc07b08be0262059c00113d6279c30785c88133077400688fa80f7020400281dd000209740f38285016617fc936825b011e01ec47d8919117a1dd405b81d907a220a43da83b480f70014000825d03ba0a1404080b30416079c2ff825b011e49b43178431009608f403d89d311ce058405b8099031e03642f080bd083620d42f4418f83ba27cc0f487b1027a1f04413818f0796041c192833305e2265204cc00100f6239c05b800513a607744f9823d04ba0a1404081e70bfe096c047824101b21ec43e08099227909061ef807b83ba0014000825d050a0204059820b00f6233c0338001119e02dc4dd823d04ba079c14285ff04b6023c06c87b10f8213d42f5407b83ba08f4002800104ba0a1404080b30416079c2ff825b011e49b4218804b0cca0e3441487b504c6232c05b80d90bc2173403d841b20220902105c1dd24da24ac4a6892904c623aa040c04b000a0774040820b12562534494894103e624bc28b81fd11d6097c45f81d9086a43ca12fc55f0ada079c14080a90b51082e040804b000a082c140838a8417082c473847d140d082e0ee85710ada1c1c105825f04c20de423e88ce84c311f4465425f84be275a105c00104ba0a140f28261137e275c469877527ca208c43f878b189213cc2a49139041636ec28781a513f2023c31c8079258a1b745014261882210dc21a826104b23e8a130c1e704b618ec0384081800a09840ee892b00020974040828524b249b4279408183ba24ac2af856d03ce0a040404261809600140ee800104ba157c2b681e704c20a14303825b015249b41c5894d125224bc475843303f90e2e0ee800104ba0a140f3855f0ada0206303825b015249b404042618502079c1c5826104b50e2e002804b05020e2c0f282590c76123421b8e0a80e3079414180711c31123612f8c4904150e2e0f3894d125224bc45f8775037a208c43f826104b6177c2198b2484c34964993404b800a0774000825d0096098449588fb08be0a1462480b324b200642b8855f0ada159c67d848c84c30e2c00c81dd24da117c000825d0ae2157c2b68567050a02cc1308c4903e612360f28f2f1dba08646fc438b891a0e2c49488f9001a00640ee800104ba15c42af856d03ca159c1428c490166496467d8f251da208646f7448d80320774000825d0ae2157c2b685671232117c14280b324b233ec7cc445f8abe15b40f380a90502117a1c5c38b001b157c2b681e705020034054845f84b630c4303400d87c20a040ee800103ca23ac04089110a96183c2ef85af1daa3ca410b800c87c30a042af85670b790e2e3ba81dd000209741428c49071623ac45e84f3016e07649f284311052082c3da808f076b0f8406c438b8032312437987750ae2157c2b681e50ace02cc92c8cfb1e4a3b446f78219128222fc49793e50a2e20a440f911a84c3496467d425f940e0de44df41f3929a0de449440bd83ca4592025c1f303ba00140be926d00020ed4246804b0102152c2ef825f017a26ec4e681d70c1e4d7c2d680bb13a1097e2af81e50ace3c9c769821b1f6602ec2dd40bd8a42277c28d81610bbe00040eb866510522084413881110ee44ec38e81f704c2097c1c580bd2482290a1c5c8370eea00040f481e503ee098412f80bd13622844426853d22e2117c51b84bb231502f60008775077a07a40f28633000e16b48c5879b0d22049405d83231369012e00088b1125624a44a2877503ae199437981610c1e0e2c0fe88291042208c11c85230a3620dc3f9881110fe24bc4a088592482152c49985df0a7a02f48b8845f21064d7c38c918b009615e42c7448d876a) (q (ReplayFast.packedGroup 6 0xd3605980990692312414085af13610ca600285710052157c00b91be845b191c1ec422b83d207941158eb1057e3c52115c1e903ca0b5c94140f183d2079494e8e44816702cc4da822b01e2007c0f281e9000a09547108e170ae2157c288822f05821a2c716422b8166007c00281e503d226d412b85710abe3abc7898511045e0b043458f4a81e302cc4da822b003e07940f4851102660c8c3ae822d01a60a0419480f1076a0e32116c1e503d204cc191875d0002007c04c8325000a0f544f7845f10421fcc8418a1504ae0974142834d202508ae04c8325016600141ea89ef08be20943f1801f03ca0f7c11583e11c8a05441168ea888bf00141b99219079629340ec828111c508b604c8325003e20943f1840f04590f8611781e503d23a7c00285710abe0b0c75886870e6e0ec47558189122902ce002809907aa095412b801f03ca02cc1a982af075a0ba417589b7093e123422f8eb10cd2269a059c0b307c112360f481e51c2e3884709848d1c59127e0f481e51d5e3c4c7328f4b091b03a437f864723650f86002809907aa000412e828503ca07a412b813306461d743b48641069b157c2b385be816707940f4800504aa095c00f80d3050203c4059851102660c8c3ae8329071a0d346d983b58afe00e42e3857103d2157c0f28443228e463c38487af0f5a1a1c43887d9235243bc78882c11e910ca62d9809881670a04078801f03ca135c7564099a382007c0f280991d420ca400283b507c20ce4059839f0a0a25f21f0c22f07bf14444da43b5a382007c0f280991d420ca419b8505136902668e08005003e15c40f480290abe079400b83b5091a0ca478383df000a095c00f81e523820ed424683291e3e15fc0f38ef90b8e095471181e91e0e000412e90ef0fa21f543f4886d1c220a3404c83e1050a03c41cf8f1d0b5a263a1f0c1e503ce3be431784432055026600283730002076c11788e311760e7c2aa809913dd0ca6002832906620cb4117839f13dd0ed68e0800504aa095c00f81e903ca079c069828101e20ed41128e2b1e223c0c7a3803908860acc2bf90210f56463a1dac0d303ca388c78f83e10769123628291c1003e00142b881e90abe07944da848d04fe0e7c1d389b101e225f434385ad1e220b0419b8f94891b000446491c1136a001412a8257003e0dcc12e857103d2157c0f2899b050a0ce40ec83cb0ef23c1c7118f1f1d36209422f87530c12222c15782c11e421af434385a70efe2f8222fc57f007200144be90ef075a0eac1cf83950fb21f544db88f5133626643d6886d0cca2084408913b08be034c140918f0bc626c222fc00104ba232414280950c5e40aa1f0c1e503d23c1c75080050ae200a42af80170f5a1f6487783df857e0b0472d91bf1e410ea63d487ad0fd21f641d443b583ca3a8401c81e71df2110c8c743a99c220a24877401f803e095c002401f876a0ea400081f7000a157c2b3801f0b7a14444d883ab073e0e542d788f5133626640fc8649133e11d4414845108aa268c40f8411083e143c2e189ac803f0ed415783a90abe159c317801f07be0f8200fc01f002e0a0403743e18aee07946d9838d069a01d4221902b10de21c43d687db206a43bc6de43b5800a000412e8257076a0f5422f83e1050a1e2c0f4855f03ca159c099870b091a0c8a1f0c1e503d2117c42683b5003e159c1f083f9093e12ee0a98e96893f117c0f281e9026634b4191448d8ed2179a22fc005076a0f54227d1c106a50ed61da81e508363124111441b8abe159c1efd1c10b7d0ed600081f70a0a25f42af8567050209f44d8899b06661e544be857103d2157c2d7847b1ebe3b2c4cf82c1238243fc3438f9487530954002438d83ca079c75b8dc71b690e2e0e5876e837b1dd40de433f870a127a19ec4a9067d0c1e1e389e485770dcc15d428b8eee19d2141c65b0679098e1a293dc84c313a486f425f8d3a48e2120c01904ba0004871423da6122102100c775258907763b8929e831f194c10140bd86ea2d02040c5fb269901ee0b4932480e31de4760404b8ec60c8a002c04b219e0012025c00104ba020405e8285017a01ec025807103d2159c83a856b048223cc82482ba817b09fc0ee808187c2012a03dc04b07c208040c7800100e2244430788bd0096169c2af85670bbe01ec2b288fa80f707649af404b80e201ec02581e5017a36ec475404b80f607a403881e5047a012c75d8f0901023d9211ec07100f609040f28e5d1c963a04040c21b11d5012e03881e903ca23cc0f38005217223e414488f5109a242429d807b0482012c1ad823d04fa23ec000828112221dec30783bd056a48640408820809707a40f38f4f00963ad211ec07b00e207944758c491b7501ee0f481e7000a42e403888f900f609044798375057623ec13e83a90a621cd42da407b80f601c40f28281122223ac05e8223000207941a088f50b5e4dea05ec0050f0207a405e82f1029e152205ec0050f0216ca03dc56b03b901c60f481e7000a42e400081e500f601c4465823d11be02f412f8c49117e14d41bd88c51a4a172c46488e303ee16b44bf8f0284bf0004038823d03e509060148017024508f6038820184fe077205ec00100e20974346828480e301c4140827d03d2079c00290b9125224ac4a286491052207c3c085470a92143c294893912822234272893c80e3) (ReplayFast.packedGroup 6 0x14b662d8b77045e0cbc5bd450b8ee24b0a271c05f07ed10763c384e3083912262b1865722220c8a20dc5630ab616f220bc26704b50f2e2b1868a865700fc091430b86ae1932182c5ab0b5e2c1a16dc33918d90a2613c820e824b0c8419183410555009631e8488801b003c45f8005001a247c1ca8929075623ac1d6894d073e24ac33288290f8e162c49783050902251430f878b0836486a006c00d024a009213dc3f91d2d0496192800f04fe155419384ec804b003c0068005004a15b4092825704aa455449791390a5610b47e44125801e003431782db060a115c002837304fe155412b8255117e23ac0ec83cb10522084411881f102221fc092892904f6142c4a0894d1a460cfc882851b1b6e02543388419106a40ba092c7c703b2000405b800f11d60abc0028373077a07a40f2835502c20ecc3bf8289124a213449e853b038a049419190c50a1e41e449c428982c20764002837303d20a242968095230a10fc718400d80020974002800f0aca105c1958925050a15ac4a28391074a2534307892911d61dcc379828902c2075400641c185ae39aa006c001016e00141b983bd06ba205440c88171036202c3fb879f001a07043aa830a801b00343ac452d82c200141b98289188e0d74377873b0a1e41e44fc852d14410d1e40f910486570cac007800104ba25241a38284882f0cac00781e903ca0c9420b8c111291105e20b800104ba0a142b2800f000a0dcc1d383a5128a25342b7877303aa144449c4417801e001420b832712560e444944417801e2492195c00f082e0c9419584ed83d207942ae44178002097400292290a8219b433582db09da003c00281e904ae095476482c11ec238bc22184172305150616d800104ba07a47b18285001e00140f481e51b5e0e444928289125113b60f481e71e9a3acc1608f5285b7163c13f800f055e15c42af868b060a163c45f892b0c3e00142b3878505b61dd44a687370a821d5c5f042db8f0a0abc49580050c3e19841b993e5104a201c276894d0e4a0ec4285920d11d624a449c892502120c9c16d44ed8e1213b2282c51b0a09163e2c7856b800209742b580048b1f0abc27643058aca11dc182458d801e24e22c5c1d50a4631ea2b9c00f125d15be00788ea8ad70e9c1424565801e22fa2aac00f12550c16007893280bf017c7b840c5818a419483b830508cd152e0bc8705072a4b72025d2df053202cc025453d9db20b0c75d4535819a00b228bc34122c50dc61cc84ad049247fc014427186e2074c13890ea8a231bcc31440a5813a029404c450582c641bc94b929a89f34a3c80485b6840b16041668225040a163227ac279238913ce028905289af1bec39e44b38b364fc20cac6c109662114444416582ca065200cc0190cf5130e00c8b10895b006499e418b8032062a1e4c019079103e600c80f882e700640b940098032002224fc0192295126e00c93c6891b00649b9445f803217ba1f0c019280d046600c811887bf006489543d98032449a1dac01926ed0ea600c93ba871b00646dc435b803247f21a6c01926750ca600c92ec861b0064921428d80324352132c01922e508e600c9174817f006405f423780324462115c0190c49076e00c9124837f00642fb412980324322085c01920d503c600c905081670064807409980324032016c019005900a600c8572803f16ac8c040178cb613e424d400f800a007c12b825501320c941ea80b305f6003c17583530d961b5407884c31aa600141b980010ae207a4014855f03ca079c00b87090a161c9439b91bf0ede39847328e451cb2384c72b8609088a171c1d4803921fa463c1448e9b137503c600282eb01e2042c261850b130604244e2410b8986001428583b111f103c60f286d50d96001417583251aa60dcc00081e903ce03c409484c30e120ec439288f3120a1dbc144810b0c1238847898e9f08863bdc74d93fc8253001447d83b1098503c61aa800502fa0ecc39b80ba801f02cc17d800501320f54192825504ae007c1b981e903ca079c8e08353055e0eb4174800f1d623c547168f4b1ab23c14733803b21de03a42bf85c70fa21f643ea87e90f7621b4708810d051a0d6c0c480f113de116452a40f18002076c34c80f1116a27cc2aa87710c2e4b62078c00506e600041de8779079a116441093db0bc9003e05982fb013200141ea91c106a60e541d583ad055e0c9412a801f06e600040ed81e501e208ac4ef8a2d1462271445c89050ef20f3434c86670cc61bcc4128821110a202c3f9881101d20c3489d81bf025208dc11c82650c2e1f2c3dd800f234200dc70b422b81e2001404c83d501660bec8e0835305d20eac1d68325003e0dcc256822b0d3219a448c89f303ae16c4945422b83ca27bc22f8825101645b451d84e51e6503c6002809907aa02cc17d91c106a60ba41d582af064a095412b801f03ca079c7328e451c26395c2e390ef0fa21f543f4886d1c222254078822b13de2454968845e84570abc334844321f903c6002837313be28b4482877925a20f32059c0050132007c014801701660d241a7897d065208ac0788123034e02ea194c0b301320d3c1a4897d003e0794194834d1c8a00144d384c302120ec447a434d8166026436c834f069225f400f81e903ca0e3415f8f11044e0d346e4438d865202cc04c86d9003e079473182271b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d52494c0c116a9249e9858805900a1dba491c36523c20ab248fc6ab222124762b085590b7900e601c803b1c29246e0b688e086bf0d7c22a4919973e2eac1bc8bc8922f2eac5e4838515fd23563be88d4922b2cb45af837916710c161828b6b0b622c12489c5af0b562eba488cfe5095e3f72380d07b116114be2ab856123b114462b4852e82530c3c32c812887c71e141f14125826604921bec37d0a2100860eb80208013001400443a9800a0ea200fc777003d126e1d5849a853f1c0414f456b826615aa248c449092121be32e886e916307d44584717870a1c5a010c5390041243e28a8b66921b040460f44e789ce41a21adc00506b5242e79784371c4d04a62fc8281001a0f6409485a492132f9c5d381f718a9241e6528ca70cd23272482c2d105a639f2326c4310c9923f647e8f8886bf0d7c22842db85b6315c1988cb890f70d0445247ef8fde11423dcc7b903ca0c6a219c43310f5240e4818905066a231c5dc4905974e0cdc652490396fa231c6094901a6362cfa47fc4a51fa923f621f8f8c91f7109c214856111f3006c82748f799760e1c59c48f58cbe4a8c45747bd8ee21ef2479c31b064207a435c43dfa5b60f7a220cf89088238ca478cbc717222eaa14fc29f06d503be0779145205d02fe00280be864f247c4928327125523be59f8331164123a608b815891cf23a447348ed97362e2c1978ba291d32db41c283771749239e5848c7d15f5239614e836890c31dd490e8860852f0a5c60340bd817a2b9a471c48d0f892386044824a8cf31a5c33c48df9fc2436429d48dd87560d4a46dc0fd100523662008f808d8b1b143b748d7891a1b7a16cc38305b1030e02e8ffb0186413a46ac3e10dc61c843b748d3811610a2468cffb209d194e32982f6919f3ddc3888f8e919b49cc1e948cb8242455a464c58b0d721d2a463c333067208ba462c6fd0f891d0688593bc8c934efc3a04027804e1922244d33909121262055c0ab01c5230e34b8779079a461c33c487990f23b1c751821f1da921e643c8225042e3ca2460c4a71f3522fe3bc83cc917b047c08b802c82070f0c081426582e2099245dc4011db522e62c5808b04c916ce1e085b2916f373c10b8dbc916b0ce499148b3a0c6379a22fc155014a4d721fec3fd1f01009e22f869f004d083e0fa820f1163354c85a4885a4a6221222cc6f108b122562598794910b4a3c8b783f290fb1904809924c90f7425471e48799e2e086c7bd45b38b6617da0d8c005036206cc01f849e90ef0bdc43ac497113521be1b380ff0559219e2c3868490bb1c1495e4859878602cc01681d301fe0c8a424c587106921160b985a885e30ab417841ff83fe386a41bc2f7220e0ab2219c441086638da38fc2990e3d20d60908684905b20b44fa8fb8905b0ff46404827a82642f4014481b8d52169240bcf191d92086c7c54815843e089475248139dfa086c7ad480b865e2ea2403c3c103a514b662d852c900301049324035806a45ea3fccb0715ee0cbc57d47f78ec21db432047f59bce10347c547f38eba484a3f8c5570ac61a123f7c42f09fe11523f6c08b02e610ba3f0ce0308023efa3e6c099005a03cc0ac452d8a5a08bc19c887c8f972e645d8832f17b11f262ca86ae8f8b1dfc39e47bf8242196417b47b98d720c7a3dbc6b922451ece6e684010f633f043d7ce85094e3eda3d5c4550a4e176a0e7c1cf02a91ea693090488f3f222c42a46b78eee1b0a194c11f065117763b185dc813b036c01e8239013a1ada371c3e10dc517762ee86b88f3b1c14948479ba4d63b8a3ccd4152159108621084688f2b017c1fc47899ff60832394c699195d1b2e39486ca8eb315bc3ef47558d721dba138c29904e10b0e7668eb9058639223a3c4e507e91cee02f83f48e671a8c1a180268e3f0d04891471d951219a454346c5a2821aa401442bf963e0afc3628eee8e33101c7db8fc109463eea37fcae3152a2b845528359155d1ace2b086b28ddf505410146cb8e661dba35fcf89095e3e3a35cc6ab0d4e00a235bc09903a517662ec876e8d6715a4357469d8d961b543b7469ba6562a52346c1c9039a09049ca905e8d0f37ac2008f968cdb19b43438fb50d6e3eba343c6b50d723ec233dcfa108063e5a33acfe324f2380a339c6750ce637ca33ac67308023e9a339c3ff081a37b2338c4690b6e3a5a336cf7f1ef61acc7bc464d8bda3f22324c6330ec6009a319c6810efa1cf2314cdbd081a3b8a312c29d005918565658ac50cd22b32308cf7f05ae39e2229c03d08a60902085c3e10215182e39581208bf7051c98345f78292074a2f7c2cf1db117ae24f81d28bcf03740e945e5813205622f1c76b0ec21b9a2cdc6990b350d861b0836504b5178632c82a88b9b229438585950b7d1726385858b0b7e16543a545c3a7620f4a2dac5c507ba15f43229031205d0f8e1e083e30edd0afe58f82d7057e3dca2d9c17502e200b22d4c08b0859062e0b7818a8b3707dc19890188b1f02fc071458b878604cc0e94571a1624ce22b7c117023e0902061c0c303a514f666d853d1c9515b642093d68ad70d0499a415ba71a056a285c5210a151596775833918b1157e09a9342871f0e3c68f455d848209ca2aac1c920b23ffc311846a8a8349940cb81d28a773a3474484a31d2504fe04481d282071ab409f9293020600b405f817503a5) (ReplayFast.packedGroup 6 0x73a0f7c8e726f1073e898878b0fed068e0d182cf056e39b20d1ce83056a3d9a042c08520cd048e46f8756816303c439e40a180be074c27180c90059020635c88a48027004c898863b050209fc44b808122ae0284058812324de122c45b81fb0a5a0b346d7822f244a4adc0738b88824718ec009827f0102028444b91570c5e240c7648f8d134a1c242f488710fb638cc45991828163225c8ab93dd02aa14b409793b7133622cc5da40a18102004c31f8547050202840d290271639028612a824f0c7e225c0409157283609fc00991310c7618e4140800d0c5e073c05093dd0346409c2f0852d209a0ac44b689a68103004c31f85470a9244c431d82810102051408e812301620eb412d912100064c1a058c123226218fc2a48547010204740a282af112e09fc009863b050218bc33b853703de096c1718daf0f9202c47e484fd12fd02c644b8b8f016107be12a912123ae4c1a091d131112e18fc2a380812166045c08e82af283609fc009863b0c5e093c12681230a523af47e480b1171e22948ff85cc8247093431f86390cee14dc8eb82f3024615343e4903e824709e4452854b0ec613d4470850c81633b247c691f70fa9020631f8639039e4f740aa812f055a23f439181210651004e898863f0a8e149c44b90ff0cee506c13c827f22aa10c431d86390c5e091c058808108a20d541e088cf04b60dcc2ed88ad232a15fc091852d002600bc2e6842f0aea115c4ce88b711761f8438681ef1c861f6442188390b8e120c06b8ddc933b08bc45b8b7f17062e0457a890f1711176e058824704fe4f7429685da919f43fc898824d0f56068c4569195119e1a1c4ce82c51175267645b89ac919f225c33b8ec91f1a3e3c7bb88cf05a622cc5c441a3a17644bc0d140b1848e18fc87f88970cee09e413f91550862151c31d8281001a18bc1278255014602c404c8155163a048c07b82b1134d091e31f854921fe225c33b941b04f2151c29391310c760a04006899d048e096c1ca870706520b8c6d787c912ff000c83f4329839e4f744bf424788a209343d591c5048e471c17c82f306c20ca40669066933b0abc898863f0a8e225c87f867704fe4554218863b0c720a04006862f049e095422480a311020bcc194899d08ca269c34389a9053222dc47349a9916e24843fc87cb070a11dc5d449a7916626a24cec59727a20fca2bfcec91f1a3d44719857f16a638422edc63b08a218fc2a38527226218e431790bb225e073c4bc846b0bb6269a156c63f0c720be417a8659133a0ab24d6cb7b15ea0e145c449a79f1a3d442e388b3134d26ae5bd8b8915ea348c5c140a1815e02841c6413f810a04fa4d4cf511d9247c47c649a7a76e3b247c688431c6522ee45d8dbc934b4edc17f8f8e8197032c1fa49a387f21e5400d817a8fef4efc80987f727e63a5a4d0c3f307ea15848fd499f9c76367c2078e3e930329a456e851b15c502068aa808108a221b61d9893a8fab15fc4c090210b8e1f547a8886d049a17a47bb87090e2219dc7c7499d8f920d8c83f499ba15a0cea4acc46912b203341fc49998b8e26024cbd3292692298a4caca7b14b20e1454446bf8d7e39ea4c7c0870859223e140800d0efe223a4c6c08703a50af615e82d51cd5262e44386ba916f418c45b46259de618941b5498984f24a3a4c3d3070169261613c904e93072d1464e8377190526062bf9039204125fe3e4907e92fb505424948fd824219da124c249267d0f7e03083de891710c424593b7034a23f2245c96d09164eda4bdd3d3036d048e29681230266007407b910f063525b69da8f8c91ef2ccc47b4633803a18ca468c8b111a1209e2db896c899f04d436288270ed2133c631478d881e37da1ebc78d07ad068e4bc846a814b068c00280a49243248454349798b2e1e524bbc597082525d623580cd221d25ce930802892e31ae4190496da5420fcc929859f064118ae315896c92df37f42068fd892db033c139496b8ede12cc3574633803605ec7fd431d8d720c722c8c6330ec616424b4c17b00bd25961b2817a92c33fec887495f83323fea308c6111d8d257695282aa92b30c34232495591ce2c3c4aa85ad11ed25469a78ca692830dd41c18c8a91ef254463f837f19951b5610a88f7182d14f636a81210a7924566458ca706ee2d323d2c941122a1e9465d494392860fe24abc79d049a0db23d5c7ab08a125564738b0f0b5a2cca4a9cc8719460de46764941991e245211ac2351fbe110c71e490b8c82404c985488f8bfa0d3432047e582e6234a35bc2930b5a1f9444786b68d3b327466f838318490fee1fd86408a7b1c1c34e42bb857614f20ffc90b128207fa4a8cb33167d252e3af8272928f00e48104943a0f612ca4a0ce0b043610dc7e3493f9d7a402243ec87d08a124f60e381aa927713d412d48ff8342074a311c4671082188c91d48df8e4a49822eec19d03a504de1e192a5026d14ee3b485dc895f237c29d84af11fd24b63c387810d11244e489892c887b3854748843d1d0d24e62ec8426926b140c8ad480781fe03ec40382a6926708bc2d893e09263176421646e58efa1b92488c9111d1d17662ea85d8925f4e0c5db48d5984630a212fd10b235e189c83b422b84be08ac46a4103820607a4426491d8aae476a413d0f5104d077e48e81de922716c44898cc6925b244c5d647558786)) (q (ReplayFast.packedGroup 6 0x8ae0f9815683bf160c6f440cb81960ea4115858303bd08ae06583a903c325bc20584091c01032e1e18033075209446d881e10a7e139474b8da90c560fcc06593f283e7066c0e941e184ae454c2728db10752095c002825902a2010c142858f20ca00741fa8e9680eb0d2c03a411988f611f454240ab8b2a2d5204bc7770b3501d601983a904a2095c12c83150232025c3018447015601d40efc9770b7901d621882af050a097498e899f0c5237648fb8189204201d43e887d90fae1fa43d6887303c208fc11d91971f9615448fa40aba806096401980970752095c00280ab088e181418a82af04a207ca04bc1190066095c0028323050a025c2e0822b03bd025e0198119062a0ea4128825704b20d5415783af02fa15243ad90c7263a267c3148dd91072062403a847d012d0ebe29b90b10f4a4c721aac03302320eba191c11907520964225891d01c64194981841282330c5401983a904a2095c12c8db10232181422382af0a6607ce2188e970c524de46ec91f70312408448b87a50fa21f641aa87e90f5a0c8c27c8e0b03e64272191c0d304ee4a3c8c78e0a83ff126c29b41199b620c5401983a904ae001412c84fd0646247421b8285078a14ac74b93790996046417b90c316a241740f6883903fe246227ecdb1062a00cc1d4825104ae0c8c29b90b10f4a4de2191c3a90066095c12886010be61c9c3988323000a36c414283c509ca3a5c108862b27e50c8e01987310e4e17cc3008db10752095c002825906464154884870d112a3a5a254cab715c60e14534449ba1621e9218ac34f062908ae1e286010be61c9c3be822b07c202342de40ab893602aa21bc49b01c50d9e2c091a720410c8e82a8928862b0c8c18a83a904ae0014128825906820d9c08f81170b1e0a149d3855c875f1cc42a4436785ee15c444d432386820ea46d5865a8233066c08c81d2862b0ea4128825702a20bdc6d883410ae20b7e6e6840d09e9084634782110ea9046624d811905090b667e384371c7d0a760e9836712b902ce0598322845b1bec5b1421596b6120453441898b0215ec7f240338066150a078c701209d00ce12b825927be150c6d8907300660c541d482570bbe062407886d509b202ec91a8dbb17562f2457f8bc716fe075c16c40f184ae001412882590c021e0439f87630eca1d9c37b80f10dfa491c91785a5003a1d1c105d0650c560a120c4c033062a0ea4128825704b20b7c02181770a8e1d6c3af93790f4a0a741b78e97221241742ae8284806741cc26c83150752095c12c85df064a12a4105815100660aec60b8b7f18762c5c61f82151b2e06240eb8227075e1d4c3a7928b10c208bc11686e11ec9082e12b820a899f505485944a9862a094412b86050f021cfc85c86fb0416054415d8c17162e30946058c3906ee14647cf4315a0e60c521a1d16717ad0cf619e85210a3e2eea19ecb090a3a2bf218ac25104ae151427e87d50686133c18a833c86870b7c3ed829910ee0d0c254903718551f563f084cf0fa91f8616f87e089fb0ea41288257100e150c0a884af05760da46d8891126f22cf42d784fc900f095c17b81510a8512a642e880712aa3f642548fe490bb3e7c4aa8fdc86d73f442518fe4821f043c1b5454584ae1e0439f87650ece1bec2a2815109ca25f425745db9bf6128c7024315862a176c18a8fda908709cc142483999be32741bc8c82900f3e742548fa48ff3220c41883528d8b04d4269875d0d89196e3478e9686d342c499c8368867b3f5c19e8fe086d30dac1b4865b25451f861a087db05ed1b163b187690d891f6e16f8571095d1f560a884ae899f4ce485888ae820304049ce42219b8a3bd41108eb087530ea40a984cf0ec31cd43958544899f0ea40a984cf069e161c3f88685234a4124327908d0c4b46bc41644cf925a1522244caf716022c0c0b28af88753054c0a3814d04ae0014128825909120d041a7940305ee15c444d8625099e037c2a4854308961d8414683a90a6d133ea01834f1a3e0d040a9814d099d189612b8d1f000a094461886050faa01b403585490a861d743ad8447211a189412f87a503d51f5668f84cf850a133c416448984ae1f54244827702a61f6c8e085c1126608bc3f08a95090230ea3f0c4e11fb11f6e0a6815304ae1f5424482bb0fb609448e085c106a648d4418862b221620b2244c153028e053400285df050a037c02791c10a92150c22583530ec2143c1468537088e1f843fb889b01fa12223fbcc17162e30fc61c81d7042a36da3f0c3530b820aec99c883104be20b23edd33924b622ba3eac15320d11c363b187690ed61b122d4c5d30b511aa640382a8899f0f14002868f279e18ac00a910b24921aa42ab8561211a15fc2b882f70fe21cac37d84ce8ca742ac347862a8c9342ac6d4862a8bd342c415545db89463f322b8c571233906267698e4b031238622bfd3390ca612622bac2990e3e1d8c1b5450d8aae15842b192250f6d13f65bc8af506ee2dea27acfe521ae3a3a245ce051f82101c7f24013a5e6004a217c77f0c910c0e3868303045d0ca670a93851c850ab615687f885b70b6c47841cf8392074444a4081a162457c2f6817906da0a7442e401380260a0400681cf06521fd413f85f10bf202041118b8f08fa2482194c5ff039d0ab64778339065a2c9a123c943003600744b441cf8026) (ReplayFast.packedGroup 6 0x1e4330828106a61a241e5892d02ee094c3118da907f200740bd90b9062224c42e093790c52180c499822f039636cc5688c29162a1b4c60941cb970a11ec5be418989ca05440318035011e09f413b82810b82054c0c4834103961fc41f98e96839701e414085c102ee030433e86d51d2d062614085c106a624b411f8e9681671394058c2a71d2d0126140803302a602b48328049006a21a48664035806a052c0a8804500c7054c14084e502960a9c2e08e9680931eac12d4045811e01e42f34035806a0a04019403584ee06240e481cb047a4a940f482810b8205440a980d300920abc1a0834b05ba1504437825b0ae2076c02280350dee17bc0598063016102ce29f873d03fd02c60bb89171b661c54376843f19bd018e9478e96809308f447a81c903964a940f482810b82052c0a8815304fa48d41a983110092419404f80a703b6093c12a80630b120fc41aa853f0e9602c418680b30af702f49bc4355850217040bb84af06aa1bdc2f74049847a09f41a98311246a06240e48281029605440a984e52212027c053824f04aa018c4d0823f0a7e1e04024835526b508f614080330af60a042e085890c1606240e581c9029605440a9827704fa093c12a800505ee0aec1a98933047a1cec29f86231b52073c8b784f50bde02c40ff473b82ee0d549bc423d909a4a3c06689350479182e13b857b09ca05440a982810b8209f412a82f706a6221474b457b8392054c07140498b82044c4888048831307240a980ad01c500d60c4857b006a4e4a159c8bb0c160b341598f6e8e57125c17a470d86763cc410b93928e074ef410b879a8e03022c92687ed0ab220d237bcdd127991b8e14090ff02ee111408987351f911b7e14692948db719f436ac7230e5a25aa1c5c72d0e460e2a01ac0351b991b4e0eb93ca8c970c1448983430a42192a364cbc508ea2ef204bc097045d1ace0f280610059018e031865a8d1b13a42e0467b811610aa336c6d70b810f2e2ab83ca8cb74bd442c460385a2180c747465183c24654209464f9bc210347b64611a35e097c2b085671089182e46c8de68ae717044998f8a89ff0b3c8e44327801e15cc19393b689db085c79b4447801e13b2222c4ff11a50f0e6d482730c564c5a153d10920aa111a0d7ce3f1fc611147ee40898786162c952808882d3439c15381af039605a4706895c854f0b740ce858b054d02260448964852f1b7c2e04221a562383a10dc21b052e0882301c91307020c122f7c5ef1f69146692a8948857f3fb47f58e9510be3ba2132c519057d05d60ba826482d705ac7ff86b3126117d60e68105042117864a0895087830f042f044a5894a3e122f7ce811daa217c7d6436b86d63f722edc1cd0ade05622ebc94f05f1173e67b8ae108f23462292d1d30a4a1b4c36485ce8a83022449142498e060922283c00d05022512138c3c304e10dc602085408617141c1b842b985720c2a2d4c709283d009e002802680bb01740aa45a585aa49ec158421f867613d410f8f308b0324fc315457b89ea4e4c1138dcc82231e0429481108af316a44c681ec8aa730b4609837918110b5616a85530af217bc725457985920b1c72a42d58c22241476682d51c91157688888a48a8b48942a2455385960b141668e828aa3176c6ff41a383463d722a2c2b1017a19b4117433186720cc45504535a6a24d14558837714e10b4e169822e8a3f1d7c2a341d183a21db4234446788d2119c31383f88a3b072442284668a33102473840cda0124a3c06644fd95be11d456743a987520d4a27cc67b1f3911b62eb846c8313062477385791dc5133e23d846f08fa2b52256c21108d50f061e082a4884300b4108842089370eac03d40758f02126403a4447a48a1cea21bc633209d0d6653b8a7906b22a22151c8c906a502ce15180b2878b1e1c37143bf8a7e20121d7c497099e0bda1d4c6b903bd03362338465019a4e621aac6d5017a0da425740b3a34602ca191c1c903550c1e0fa820d1aa6257c45642eda11a1dac36242df810e483a11fc3c307e622149f9925307ea158c02d829c8437086c11f42d3a61a240214bc2d51ca508fe1698e0f04323d2210dc2d3044e086c6eb423b9c0a10347f240bd8476154c18380bc84770c1c14b855280f701ec41b4211819214d2105cc13166e0dec63c40cb861a032a046c46b019207b2019c3a90066023436d86d903c1023601983a904a2095c105808d097e161c34290890fe240b48e993eb263a25bc061c7a509c223da046c3a9041600cc390872b011a0efc3d481e0811b00cc2c3925f07520234327867d0ac609648f4860b018608ea046c0330e56095c39083a9000a096425685c1011a3a5a105c033047e1a241a5803304ae094411f91d30bea0ea412c858724be1a248d287f105da40b434282df0ca2001474b821104164a0216fc00500860b7c3af82851d2e1a3413983410d1d0b7e9ae9109020a163a11fc3a1006508ee142826f03bd030e13e91090186077e9b28352811b167c259808d23cd032e1f7881a80670ea4019841303be078203ac70d09a500ce0658075006609d42748352806705446d884d9019601d401983a904ae14fc27284e926f218a474b823b045e08fc1df8933039e0b7c04bcb7f186e2f7c61d80971801073e14181cf112a0c5627d936a847f13a4065807506a508ee16982d11d25))) (q (q (ReplayFast.packedGroup 6 0x1dbc39086e681531dbc1889418810b046c08a81e7005a127c04240a5802a0074037409d839217d203cc5510e320daa036c1d5012a0642035c5af1a61013e26382028013000c00482810099002603c80e100f201b4035800f0012050408a80bf0362066406f901c801301e4036806b001e00241d5807901be01ac007806d0012027413b827d0762095c02786890712413c38580a502b204d431240a5813a01e400781490bee23fc11c8455064d013e03c800f009e01e4036806b001e05242fb88ff0472062c257858c813b01e40078147014a036c04e85dd0009029603c814d00da01ac0078009075601e4035800f029a01b4004814702a6037c1ea81d30472062c2b387f90c4901e600780a5023a02a403c8e968153003c052856b023a0d3c054800f01c6031419140a5801e3a5c06080790236045405280f080f305540ae80790ace132a060ce97001e037408d811502860304078d06525de163a06ec00f01523a5c071935d222a139415340bf834e02fc0f940c587aa2372052c0a501830dc481e80be80f3117c007c003001d00d609788e8801f003c01a82811ed61702007c0351ed6031401a80df105a01e4060827d050203c40a0901d01ba001400784470b1a0dcc475892b12921a6427081d7065e495494540dd806a031406e807900da01ac3e6808b08d24d5c12f40f180f200d40ac81c7026a1e542b180f108961fc2078c159025e145c95940e58636247c89140c180f20314036806b006a09f406086e9105a037c2e892650dd605641c4813507f1030603c80c500da01ac01a80df24ca056409a80c107960fe441640c1818a01e401a806d24ca0564099852d026a071c140882d0f2a158c35482650ae501e606280e1050200cc0628147006a09dc41680df03a601e4002817501820376924855701b901e60628147006a037c0e9882d00f20d041a5834f055e0a04019814d00da01ac1ca82eb075a162406e80e5001e1634475892b1292253449284e10e51039601a828102e615242a1875f0a6e11a4210810101ca226c37b8ee31c7e3f8c8408e8e81bb442c92492ef0ac2158c36f86c48183096c0e480f080f309f403c800504ee0a0401980c5028e01b40358035105a037c94781d302ea03741a980c104b603c698c92a681bb2cc4081865b2216022c233407984fa09dc062814700da01ac01a882d01be4a3c0e980791ed60d4a060d10b24924bbc2b180c080f3040c03c83f8818b00d40f040c1826a1b7c54e40b18dfa02b63c0873c814f421c4869200813f12cc1fc40898dee0c14084893280f3158c943916e808b1fec8ab4035800613a413b804501c200d414085c1008a01e4053809f001e03741c680f304461acc74b4079808a0384022803504fa02b4053809f0502170406e824f04aa00141c6880101e6419c03c81890aea05ec12981ee80f30a042e087f4808b139401a827d015a02c403c814f029201b403582810b82037c00781d30b660a349b580c511a604dc0608045011214dc07885470fe21d742ae4089806a05240f88281015a053c272806b00da031446981370c2209f42e08177021e1b8c39a838b05b21aac48191110d060c6c044853a826f17043a040c58c2203142b685d50a3901162e0804505b22e3a03cc2810b8201e2058c0ad006a09f427280b1029201b403582810b82037c0e98611026e4ef40c4cb8f08f64cba09bc035015a04dc27280b100d601b40a480df03a6184414082fb03e2111c146853710821f94219892e826f1394058806b00da052406f81d30c22053c14085c102ee094c311844526d61b2408786e305b224ba087c2810b82043c27a40b1850217049ae80b081a70124059d3b705be078a056c277000613a401a82810b8202cc0a4814f01be139487f80ad001e0a349b580d3026e13d43f891af22223cdc2e08702826f139487f80d300da01ac06f800f0b66053c14085c104fa00d407886890fe246bc888936f008a04dc14d88b910ce4d62078c4af043e14fc07840d380da052414085c104fa00d437b8f8b01830b6c23981f10ada030419c8cf708ea3462060cca908ea32da056d0ff09ca02cc06f85f702be0524036806b0502170413e8431006a001c0698189101a1fc42d9828d235e44440608f8b1e6e00d4218815f09ca43fc060827d11ce1a2440686610502170405684d903d6095c86682e508a2143c29f8daf0e02122499788ed0f9621043b986f30c121c6c96c889f0602222c5cb91811725030614085c101824ef20c4c4e501be17dc0a782810b82062427a83151221062606f82810a320a04272814f029201b403585c10b660a349b584af0a7e250c087c3ff0f5e4432069c58d178e2eac5b98aff17822f1448b8bc90b661ddc0eb860f0d2e43a49728b9e81830a042e0830504fa239c344828101a6244c1a181eb0eea199412b82e50c9620842bb926b1b5e20446f2913b11d902ce14085c1015a01e69ae80b280c71fd4024c52d104e3a5a022c9130b6216bc1968c74806b13a41408035009200cc0a5815102a6136413e8063011e037404f824f04aa01e402284e5031e06240e5834105c2030442086230a3d030603c82810b8236a42bb82811bb24de4314810f018214dc0bc895511ce3cdc6d982190c9e171c15c8e068183030436d410fa6f237641408177021e239c587871508f6193c1ab8c8a8397) (ReplayFast.packedGroup 6 0x207c43f910311560b5a206d0ff186200245348acf15c649044c08add02c61bc42068adb09ca2ca409a854907f61d7441484d3103e505a206c00915be2a2c30783bd21fe2b8c8e08ae10ee230c453480070d2e218c3e7888b10421032207c665156d10360048adf15c64704570828b003e0c9434d826907f7199415c43f180124264272827907e22a2a1fbc5b104050fc684c84d9238230c45868bf117ee1a5c5b981d50b62080c0ddc27f17d103560dd80b701aa0fc468d827917f10fc61fb83f10a1e146c89c85471a2a2c6c67a43f796b609e458643f18dea32dc13c8be8873b0e7405843ef87ba01dc3cb43e5a37a2582054c0430ed61d8c3b4875d112e43b4140800d06a602a42c591150d5a040c4be85f51b4a08621f0c7230e5a22c2139c2730c564e921a3c203071a1a5c4148d0d068e344a1e1c8c11f490ec600493cf121a08ca1c6c1d718a10e2e00493cf09f10e26747840d1b590dde8e0822e86eb021c108842a801f04d4983800e86df07241b740df8a2a037a053c4e5014d0a763b3829c862b1e0418a426d80b209b20b8c17111c903fe07f854082530c440944371861a2562091c72f02450dbe2298ffc801f003c1f2429d8cba0a721abc5670a190d562cb897a869b17842a9434b82f21c1499f43278a624f2218ac6fb266d0c062fe83ad03f90bf62fe839d03f90b9690f86bc836306c45d88b8907022c2216fc4d309a2167c1fb42d78b8a10d420c86d10ffe120481242bd84ae0be215cccb709022ada153c4ed1dc50a368e080c883a30b5c7f240c98c4e11941f881d10192076e9188450819307446a785610aae189c23285a308d207342b383f103a2076c4b890ff248203240e483ef0b2e158c287853309260a343ad878f0a7e0a9c45e8158854f158c2ab8685054e095c128836f0a890a9e2ef889b04ae16943fb428d8c4e074483b81db0bfe402441941d18c4e11a40e684650b3e168c83b81d12012159c2b185610aae0a3412c82bd054e0b7c48e9099057202940a789710d0a4aca16fc78116aa151a15ec27f20e62d5430342a78c4e11a41e5828d0aae41dc23281cd07de168c1f390090ace158c2b08257057225c42d282a70a5a078a15cc15304bd0a9e1178bff1522309c60984df098207643bc832f11990a362ab862720ee11941f883ef0b2e168c0e890090ac6099414682a71f920a14834878f09b2053c052811316760f043cc868b1ce213d404b42a78c4e11941f89230851b189c232859707e20fbc132907720120a1413bc34b04d30e7c83a42658f160fea12fd09920d20a1211ec05500dd02ae2c186350b7202ac48e423983923ffc23342198f6630ba086cda30219082e6d4862b27ce0f0a0ffcf8f1f12128c7c241f180120a120c8c0090149038e66f8cd91906317c4078cd6815f038c7704099801200341cd8b51218602bc04c41739fa63f9c2538e90826f205440b40bf82e61262056c5c7206240aa047d1ff0d7100d6004849909264294052917e804f023c0138377015a02fc01a834103e224541b98005026e1dfc1a6930f111e09e410589091aa642642a3941b032100d6047802706ee002455981ff04f200d4105c08f004e0ddc0568c8903e2245410583730f8a260c270877f09ae32843b387430a1e062405f888f0896139464f8165105e21ec2cc8436806b082c047802706ee02b40f889150cc2260c01a837706e6502c0fe8cc1193e32842438515111a01d642a8847096100d6047802706ee02b4644882f03e2245405f89830cfa1a0c1058373000a4eb45c781fd194213842d8851502ca327c2728135006a3e4ca0d8074826f023c0138377026d082e0f88915011e009c1bb85fd026f00249d7807189022aca013c009155a07fc0478c7903ae02fc0f8891506e617f40138c8900e220bc1a081370b4e502c4c18c8509c21a5c9d682038ef20ce4944413783e2245444780be804f0d3c101802680e34eb463c832f011e075c3bc83d3104a222c2d8898309c201c2047c08f00122992047cb3703b202fc0f8891506e600140ff85fd069a09e44478b0b275a02dc1018c890ef20ce41e988251052222c3da820b0df21bec23b80671686036404781368417169c1b990c10cc21af43488699164641fa101c0050d02238a0ffc481275d02fe10580bf16560dd458a40bf86ee0e0460440ad83e2245459b8c7906f6304c3408373000a080c05681ff091a02fa0ffcb3718f20dec60981f1122a4e8428783730d02260c0c4811119424dfc399841d03fd080e0f88915166e31e41bd8c130d020dcc00285fd0c0217cc1f0820300661b92101c1f1122a17f405fc1f1122a2cdc63c837b18261a041b9859309d20d3c2c885e3017d07fe64f84d902ca20ba0f8c1f125c22cda0f8c385107d07a6416924903c10236046913483cf00240a2898680df002403741db8bfe00ca0e5c08b0bed06f67028fe5081e3f6a0d8c1b1070e0e145bd41b195ea0e0c57d41918b0a1b5c0ba8676831f0af498a8e7c8317093c42141898eba256a0bac72d0e4604844b9415d8ef21af20a1cdcd27260864798413784b63af41348468821f16dc009410389922252080c04f03a503ce108906681e31cd442440e39dbe128472640df82c6264a015c891109e207c01540dd905606f206dcae51e710316639866481830bf48dd40bf8b8218042de85950efa)) (q (ReplayFast.packedGroup 6 0x1e2c5ef82c3051a0e0c1c08bf9219e2c32161c5b116e50b0623e8bea851b002454581d917ee2f7c19a931f10422044412888b25164cc436086910e9a1a5c5f192b5081a2fc48118bf90dfa1bec14390cf051a2f92153c00909022a2a071c0e3184907063358f9480ef01143bf807682ff0b0c0bf82c10381024e04984fc851b41041ae816116b1091e0048247150211f45da4137a21646bc2b0828d2476118c25c400f902e04dc15340038006003a1d8c003076102ae00180aa83cf000c0f341cb8006072a0bac00302e9040e0018102813f000c04f408580060212027c003009d08ae001822a82d7000c0b5429780060a5a292c0030a4915c600185788adb000c4c341cf8006073a1dfc003077d0ebe00183ae83e7000c0f9455d800625f2091c0030245154e00189a28143000c0504551800623422a6c0031285151600187988a83000c4bc453d800618ca29dc003126114e600188fe8a3f000c2ec451d8006249a28cc0031271143600188da89f3000c46b4129800604a2278c0030f7d13b6001889489c7000c3e644d380061b2a264c0030f29131e00190668973000c2fb44b780061e22085c003021512ce0018ffa8963000c271405f8006017a253c003096500960018024893b000c24e44a38006200a250c00316a9127e00186dc8913000c904446d8006153222fc0030ea1116e001936a88a7000c923444780064fba090c003024110fe00193f28467000c11944378006499221ac0031eb11086001924a883b000c93044198006196207ec00301f9014e0018052881f000c363440d80061dba0e9c00303a509be137939e87e3000c37743518f160d42080c00302010fbe13c911287db015c91843dd912e19da1dec2cd1d2504fe001813f049503c601f87ea80f721ec5c74063867e18ec12c82570be217fc13f9139077a0d1c8e0807b023a0544031407b8006095c12c85ff050217c489c83bd068e458431e8637238203c421385f9067e18ec006827f127a0c8c0aa807b0ce20a8a03dc0030fbe1efc03d4347850200340798347035503ce00181150236066c07943bd867e0e3e31d81e0867f18f419f8548868f0c8c7ff8414867f000c14080a50c7a18dc31d825904ae17f42fc85f10bfe09fc0a78153029206ac1918b511ffe105427484e50bae491c3dc852d0e810b5e00185fb268d0ae60ea81d7027b0024559412b800617aa077c48108ea2b0a075d1c508d90366274868481ab000c29e86888173187c855897480ef000c46540218cca208c43f8829103e1f1c410877503ae0edc29c8db70de233948828c99067e22ac01b83dd00ee40bc32280eb01de21ac3ff883d08320fb405c8021097204ac3e787910c32258a049c477090233d2048c00921fe470410a878b213213642728247012232ec68e8ae31a26076434b847719f217fc80982b91791024610a8279071e091c10a91390a4e426427284d90f1600248e0809115ba343465a8d1703aa1a5c23b8cf30bfe404c15c8bc2812308542ff824705ae0e3c89c850f2132139426c878b0c5e470487f8c310012001c21880910c82404c304809303aa036406a812788ee33da06cc477195103563b886f1070a199489b88291042208c40f87cf10fe441464c86970d2a0cfc50e85b481272b8456d8a81156e12a434b85b1116902461c78247042a426427284d9238243fc61880090b4e02445708adb15022adc254938e8123091c37882d7071e085489c850f213213948e0809117ee28ac65c8d1108ee02dc3328d2300421c5c4148093077902461c781d50b4e091c10a91390a4e426427284d921fe024434b8cb3178211dc19c8cf101b20d1a048c4770b4e0e3c12382152272143c84c84e509b218bc87f8c31000e0fc406a83ef13ba27846598bab00ce0244654910501b310441fd40918ee20754378816310aa215c42d881f111604f43d088650d760364093812b0c26185c33186670126024482343fb8c3e0d545e543ef83aa1bc41c286651a46080c01091371052024c5e08937077b049c095881f07de44121c7c247042a426427284d90f1600248e08c3116ba29a459c8b5708ee076434b8b4f0bfe404c57f82b98b4e080a123c27f042b085413a82b8842b30c40048215048e43fc1c784811a350e3e1c783bd0cca32da1dec481048d0e3e12382b908620e3c24082471a2a490423b8cf4871f208c43f8829103e20848e08009000e058c378851b2206326420890090b9e1dc42408a25196e33d41db8385067e116c62687cf0d2a16d2123c00300120fec56e90ff15c64704570877115be30c453482b909fa16ac85590090822441442a885b111620ac1de878f1652091c56d838f0d3646021dec00915c60ef453443fb8012490427e43bd8012103a15cc00905722b7c23a840c85af0edc1de8be88573470487f8c310012001c2408477042a2fd467a8d1b1a3207541de80b724821dc468a81630de2146c15c8b291a1e0b5c42d88510f4222640968c6b22a60dcc1cf909f18750b5e00191c11a322ca468786970f1e346c68a851b0de2058c3b88007220613c420882d7114221943048465048e0e3c61d8387213d0b5e00184851a1e1e3c68d8d150a36058c0ea87c7038a12dc0968c6b22a60dcc1cf839103261a2412385c10dee041c15f42b98a361bc40b181d508ee0ae41fd83851a4636dc41488230126) (ReplayFast.packedGroup 6 0x1e2c031805b2836139431c855d112e433c1ee827f00921c1c206841d0d5e15ac18880a903520aec10c405b8c3e2f2c809846b2836263a027c02f09ca02ac2a0805f009e018c132404f805e02640a98c3109ca02ac264804f0a7e433c295805f0a9a13a43f885411b52016c2c081cf0092136400480ad07264f0c04b84f503720464089409784c61bdc04b8247043636ea056cc31219e00bc272804f0a5614fc02d8da90b0207c204cc02f09ca013c04c81cd1862012409b8154813300bc27280ab009e14fc867852b00be1534024809921cd02ae017804f09ca36a42958c31219e14fc02d8581009213a400481c7039205b42a68057015648ec0b5857108c2156413185c923d502ae02481c7005e013c29f84e5219e14ac0b6854d00ae05541928c311b52016c2c0819f0392073c274841500663f240f88263097e4f0c75f811309ea038a02dc22b07e610fc0b6907a809f016c01784e509d230c4027814900ae46bc88585610472074c23180c880b744e4024802f09ca13a48678c310296016c0d981ad038602bc0e4845b010a363c257405b805e052c2a3875f0eba44e42728da9009213a48678c31001202ac00e805f00b605b40b7819d08b602b42348fff0ad2313c0b48125095e0bdc37f847d010902b601780ab00b6139402f819d0296151c3ae90731b52012427490cf07e6158c3f8816905ee077a055c02f09ca30c41fa83f90ac208e4024843a810b0024682404f8a8e1d6c024802f09ca30c40aa912f217604c4265924f24a615842b18467009e14248214049805e0544024819920ea05bc0b68197033630c40a2811d09d2433c05780b2809330c4017811b022a05440a7811d09ca13a48678009001a131c10880ad0a56069c0d2853f20ea08ac02480ab046e021404390c701663f240758e9681671a2417f834d1f4902ae344801b096610a400980ab1f920bfc11d8fa51f1e111c3fe82c511a902ae00980ff0156034a024c02f02a202b40d281150236002400684c7042230c486784e9023a053c0d390750a564f1406a80ff016603ac02440ff8d120bfc11d80eb8c7602aa06ac6891f920bfc4818f8e815f08d42b88432815b002401781150236131c120907322720a12053c78f278500be0ab80ad01d600bc84c804c805f00bc1d583a502ae02b40a385430a720024095901f0a56433c6189099050a033c21491c11f9241f408982ff1fc900be0ab80090a8604ac12d802f048a097a017c00902ae150c095825b015a05345a881470a56433c09f827904d600bc14b841b0e0d00be00481570a8604ac053825b015a051c0a68b51027e099c135827504f214ac6188ebd064600bc00880a5064a143c867817d0aee0354157834f0afe03fc33082e103d202bc4a387d90f7607cc089810d1d1d07ce086843c83d31bdc0f48ad11fc507a666c8cdf193a20e422c40ff82ae02b40a680a70a860024052852b1862433c0958b5100220c8c12d8ebd028e04fc13c827504d6099c06a857f069e0d04006849b0b12226c2b182ed235e119c0f940d5829a002400680d50b120f1415183a90eba4ce484684671136442c0f940a782ae02b405380eb867e00ca053c54302ae002411993cf014e06840378051076202b40a6812b16a2051c29590cf1862096c75e80eb04920d3c07f87f107ba07a207fc34f0682096c17b889b01fe09e40f94249a382055c0568147029a00242a1812b16a24f3c03780510466068412d852b18623af407580a70762433c344889b213207ce2e086f7057e3f24a0740eb8e8a03aa095c03d033e08ca056c157015a07340288159023601ba056c1570a8602b4095910b213247042e0882c8257055c2a181f30256056409980ad1862002484c852b20d2119c1428ebd0ca507ce004800d0022006c09881f30bc904ae004800d02360504095418ba46201540c541bb8492425a0abc5430a5606ec0ab4249849210142018e0084931e347de415782ae066c209854103c1055e0ab81310ca108ae02f83f4837706ec09a8009001a055c11581150236066c02d821101420b7c2b190a4840734b484641bb826a134426a86a5006903ce64e84db193d02b62958009001a04d4829855f023a045408d845f09e6084416f90a50ac61a9496540958d3e4e1a047c3ad053615d4185871e80030024545800108ee2fb203bc1d907ed008602f92148003000426c909900120a1400084d920d100061538bf50f16187c000827f0042023c5fc90cf0bfa039c1ae80770c81023e5f4800915160e145869155058100865f48be51e860de48678bf880030a9c5fa81bb00020c941538bf517ee002454581d90ef24c7c412888b064a42642728bf10d2e0b0c3614001854e2fd45fb827f051a000401083ad17f100861b98be90ef20024545802117d60eac1ca8b0d17ca0254291937080032fdc161828d054e2fd413f8be90c3e1e2c000808f17f202b41c28379161a2f9489c91550a9205b41cb824908e203cc4408346815b002454582c100432fa45fa843122aa49045868bf31a46146c010408f97ea0024545808f07b60b02047cbf5219e0d745f48009151607645fb933117c61de45fa896312ce000418085fd17e62dcca0d93e50672080c04788211efa4d2c349869507d6204423e857d015a44745f2435d9e860fac073888f0b2a4e42146cbf7054e2fd413f8be90c3e)))) (q (q (q (ReplayFast.packedGroup 6 0xca070c0e105ad040e3b18102831f06640c740cb8ace032a045c567011505b63bd816c82030044080421b8012003210ac3390999084626c909882eb16140ba41038eba040a072c13301c9032e2ab80ca83cf01040f341ed85320c6a0f1c33b09ea08949c941ab87820c640ab4131856e0b3c72340259d263dbc15a817e802f054c00b878f2095005e0a78153035604c40f185ff042206ac0a9814f057a06ac0a981e32382053c0988017029208542fc85f10bfe002480f80a5001a14b4117890312e21edc2d880552466009482782d90ac607b412b82510bd1085613c81e284230af40048a7508fa2df20f1c1ab02a6053c09881e3002e053c0a981ab057a054c108852d09ca11ca108c6b106ed078e0d58153029e04c40048257050a42ac17c808580122a4a012d1c12195005e12c814f02a6002405281ab002e17fc272821504361afa00bc14f02a639ec004901f0356005c22081e31d923e3c2e9926710be3e1200bc14f02a606ac00b86bf2272021200bc4e5001202940a7815303560014108833b1336005c32b80250a21086e2938219892a0cea108c131057a30920d5c3a102a6161c0a784e9035508260f28563042615a432a87b68357095c0d541f7a35e36a400941f383e607dc0008b0683ef05f410481f717710826140847d150d023e355808e83ef2c1c5e3835121fe42645e98bd909ca2f3c601885b1056199413f8bae83e700245ea8481150d01ee03d890283d336bc353922483973af412d407180e2328a0e3c1d703b229720c1c235233610ca090c1210305022e2ab856104120c72014c639005100e68fb8dbd0062386a016c211005a022c23440378072386c01b8e4c838b188430e861f11f24c2a0e1d17d0117022c0e940ef81de334423b8ac883731dd46348ce28367058461e41ada51e167423541ab8bae1a220d4c27f06a5069e14e897e834b0324336410d826a043426a41a187c21fc209cc151029a0e3c01940058e621c9c00281390b06016a09cc19f0e621c9c9de87f5094e04e20cfcf8708123e2a0ced3bd24921fd2002c19d27121cc4393841d0b061ce400284a1093e042c3508f870ba60d541fe419d8e6a1b949de85d10fe9066e34492b91d25066616482c71d25065e456804e831712947c4416f8522234c21493a915da074a0b6c7790eea34c20b5c48119d505a634b807682af10341b18452828f24841988a87157e0cb4553413f88a23f2408d413184ae0b52095c281001a18ec471411d8c6e0d6a08dc11b025604c457e811d168e1a5c1408a65027e01dc59b413f84fe046a098c11d168e04ac26e8b44825747045a541279b5202e2091c48d093d0476272909902372d24004848114c90456126862a821b0024006813520a642340ac8057203e0f22080c01b07bd03fe351820e81c711b417b40d59f82100470240d385960ef2064d26302a60a0436b8585029e1d5c44b80a507ba18742ca83cb0b9a048c1f582f0816705ec11940af8d461272056c3890c520b449bc4007800e0b92055c007244102a600381c4814f001c3e740998cfa1a0c186407f8966084a014c585024200a203ec07d00fe12e204bc0011159016e20e85be809f00fc037404b89f60402024c087039500be1fc8463086900060248097005e016c0a9800109d2433c00480990156012c0538688809700bc02d815301320124440802f09d200042e0802f00b6433c274804f02a6012c004910d277a1e6c166822f08fa4d4a025cc31005e016c04c90cf09d2054c0008009009e02ac02580a7875604ac142854706de1d7c0c5404b8b82012a04cc02f1862013c27490cf0132029c054804a81570e9483a40a9986200bc02d8149013202a486784e9014e1a240a9804f0092139405580ad0aaa15c425c93b703f6263c35a92b909fe15a46978d290926121c74440ad986200bc02d8149013202a486784e9014e1a24000804900123f242888b51014a24cc1558184815730c4017805b02920264054800109d21bda054c1f90ae20b62053c099005e016c2728009014a1254053802f00b6054c6188001009e012486783ab035615547e485252665029e0249107014e00bc02d81531862000402784e9219e00240898285075642ac49780ab09ea474c05440ab907207aa054c25b04ce21e40778952813300bc000868c80b7000401784e90b82016a04bc52b0e9209540e1405b809e3a5a025c68905fe4432000c04f00023a5c031878b0002190413f8c3124b200bc274804f2272016c3f9851909ca00240a9814908ba04ac7e48b8f0e810006618802f09d2013c89c92590f16018c02d827f0092433c00483dd2836109c000804b02a6052409590e70a723f2417c82ff12060d347bf404b805e13a4a0d804904f2012c04b81a1033e096a04bc48907ca004a025c24d049e246c0d5400184f2072492c8c31005e13a4027878b00c6016c27286390aba433c1ee85a700921364004800d260a0f94119912f064a025c1cd8b512186093c5b082870132012c3d9800101522ef423b8a80815302ac0548ae308ee33e2055cc5f08de3192054c1f70152049c57040a986121dc480b4099805e13a486783dd00c630c492c804f0f16016c27286390aba09fc0278049219e30c434380990f661a7204cc04f0d0e01248678c310f66086423792f9070633e204bd259186200bc274804f2272) (ReplayFast.packedGroup 6 0xdcc12a842b07d204fc4818c1305724a2a064c313081a1bec29e40b388260acc0a88da4815f01dc13c90a70502003405740198502003400c8c430c36040a03bd099050218e4006812328361dfc0828077213218e4140800d0246095431d827f219e02cc06e877f01ce0624064902703ce04940718352819301dc12a8326816701dc84c863b04aa004c867877f0502407c05281a5007a039c26b80b280ef470484c82810196004c052863900ee032431d877f02160c54251410b80ee0eb431c80770196004c0a7863b05020324a0d90ff203e0c5413f842d07d2240c19d806281931dfc2c281030e4a016a03bc0cb0502003431c80770206506c0ba94250192004a081c281001a123420740778c76231403b893b08a101de095941b0c7606243bf873d09ae032c140909909b2004c80f80a5029e10b41eb88a507d243940c782f716fa2ffc548822f18261a6403b40cba1320a040a9810b21fe18e400684f9283618ec3bf81290206135c46280cb0d0e09fc09783e90002009a065c10b0c76040c462877f09ae054c0a88597219e017c0659194820704a41408153021643fc31c800d09f2506c06e863b0efe134c0a88595062a017c081941b00be15743e48341062236940968fc9025f48ec4c78488825b2df40a180628207040c91d93d482531dfc2a3410b8c720a0400684f928361dfc082c1750a8d006600c8c4282030e6446240fd875a08a206ec5630ad2156c08588968007139400140d983ea0202065c01d0aa502fe048806280b3002456f809108fa018a019c0332132005c02c409f80ae027a046c709033500a631f80288103090c315406380c632740048ac5176a470466e8081050a426426c84e500ee1a5c66b408180122b1413c8d0280c709f413f8d0480bf13948bf40598c76095c2fe85ff00c609fc02f80590c7a09442a38537069607ba02cd0990bfe016431e805f068217f412b806304fe151c13c80090a6e02040468dbb041e140425b408189ca0202046c02708fa14d202cc05f068217e42fe85ff04ae018c09c827f0012003430f863d04f213c402c825107b2032c2a3854901b214dc1d7834b03de36ec72787a480bf023431e805e811b09fc31e808d089e09fc1a485f1001200342fc86b903be1e2c13c854909ca08fc31b8128811b017c2db803680bf09fc227861f0bf217c42fe85ff04ae018c13f8009001a0d2409987550d72017c0ef812908320f640658547053a0a0c29b84630f2615ea02fc5fd0c3e17fc12b806304fe03344c4830f011a0db405e8672805f017c017408f825e041202cc20d00b206b2036c3fb2845002e000832a800b00140008b04800b00145d0800b179a47040f98697178a13740be806d175a37540478325066a4cbc5c280bf17a222a4487810717ae1f7c1d685c108e607aa05fd1c100da07cc5d68005174200245428bc504a62f5c290820101ba228a047d1c103e601b45d6877902fa00146ea8ba100162f3434b8bc509ba002454281d5079e4bac4148bd7103e094c1d18bd0800b002c5e691c103e61a5c5e284dd00122a140ea8005170a19bc0368bad07020cd48f94005800a2f5c0058bcd238207cc34b8bc509ba01b45d692eb070a0c94997890f02661c7c0f68bd10ec616840bc8270800b1e043c18bad07321bf40058bcd238207cc34b8bc509ba002454281d5011e4cbc6298661073a0664002400ba38201b45d684e5026a141c0f9812d064a0cd4997855f170a03f414d86ad001620c4080811f0ade02fa096c009150a07540368bad013a2f5c5e285210cd20e143de874d09c247ca054c395048615d2036c0a90b9601b413b8b8480db02a415781f320ea2f14337810900da1a2474980b782a241a2036cbc5015241d40048a8521fe06645db81fd046e2f440b1806d0f86211c27084b48153002454281d5074e0e7c1c88bd7170a2e8405481f30ee20df45e240a9874e2f5c1c88ba10de605841dc839f170a002454281d509ce098413a8bcd172a2dd409681b3016e02a440c411995c22adc19c8a8081fb139461540938722454a01bc82d09d2002474b8001048e20b400b8245016a0a148558037049a1eac3268243004e07aa01bc245048e002414290ab105a3a5c2728153277a053c120879b059602d401b80a5203e005c12d8a93217e024c1d680fd023207e427a80ef189e0d7a08cc22507fe16ac08c8fbf13323d5a123ce97105a005ca118e97105a00241238233097209e49824247905a13a41248e97105a02d4122801702a64ef40a4824708ba1e2c32042499d2e20b400b87f3001202d480f84510fde1e2c28f424783462e3a122c245277a09fc3cd882d1d2e00240a78241059602941928275048e003c13780e5231a0c64134878f02ae41d2123c26927d902d64168e9702a6095483a825503d63a5c416800902a64ef4127825900fa00f4919800f09d200040f980b521fe265447381b1090211dc2ba85650456508c4054245897620b2120ce8507fe3a3a0d1c235088a3f220bfd28f017104c6140800d0d9e0f8a07ed1e50e550396072918c817f074c07e80be813b139422540058e7a001439f404380860272012c17f004a0b34098418f831e068a11bc001086208dc19e8aff0a462f2211cc1fd05d60c5211bc50f02ed08ae3e58af7070a2e320f4c1e90641023e047871e83670dec0d941998bfa)) (q (ReplayFast.packedGroup 6 0x8c2a240c7a01207c2051c12b03e2094431540958432120460e408b843603ba03fc07f014604ac019808b012a45da045d1ab00ff095c019907500fe04ac0f8407f8066067c05180330dd2031c834807f04b214b40458daf026609b402a8159007e092a063c0a300661ba403f812b04ea094412b82b112661ba40dd820b204614b47c540a38ec21a2405980330cfe1e1c090407f819a028c06382a90ac600cc03f40cd8146031c154865d054a04ac83481f104ae09447d481c91296152203fd0b7210a01fa063c0f701f600cc0ac40a38066400406383170066028a063c0331a7e1522051c00101e2056203ec07d03d101867e491cd046901060a78151028a004c2cc8041019a02e40bf80cf03ee018434780c70d5a408c14281a6808301048e0814f02a2004c2cc81450002041c06480a3022e047c0df941b112e16dc263815f0206068c33d811b2272139413f82b90a1e42cc0e181010f260c5401381930f82208c06a890704de199423b8cd48203000406581010a6d070e2cc801b1309040e22881c30fdd028e0a781510026166400088ad1309010600081e70146053c0a880130b320324020828509660954179810306ca15d4144410386a214f2020c0010082053c0a880130b32040a146d23b050e131a070c00d0006433c070824f00a609dc0f8820b1d2d000e000800281bb11f423d81808013002406e4071801201c210dc009099d010e10d8042838f00240e3402d843600b2011c0090045026610d8098850f086c1ba40ef801203ba142c21b11790a0e0048358850300242b6427d843612b2138c0090951051e004814684df002430a40a184360282135c21b06e10996004899484c700244cb4261801214d212fc21b09f10966004901e8497086c271424980121242123c21b0985091610d83b484830024982423f801246e211bc009265508ce00490268453002485f422580122a5210fc009153d08660048a8e842f002454b420f80122a0a106c00914e5081e0048a7c8403002452c41fd801229ea0fdc009155507e60048a7883df002452d41eb80122a320f2c00914fd078e0048ad883bf002455141db80122b5a0d9c00915a506c60048ab4835b002456741a5801229a20cec0091501066e0048ae08333002455b418f80122b6a0c5c009157906260048aca8303002454d417d80122b1a0bdc00914d905d60048a9082cf002452e416380122a220b0c009155105760048a6282af002453741498012298209fc00914bd04ee0048af082530024579411980122ae207fc009157d03e60048a6a81d3002453340e580122baa071c0091581036e0048acc81a7002454c40c580122aea060c09100b211ec03140b58f0a123c848827901fd029613c84b680fb22b41ab904e80a7006409590cf00a60a0429894232372153c82b803680df0ccc19a81f280a7014c095816680a704ac12a80b3085d01467b68f69080e3782025c0090066088c128812b000a00cc83a82850c5604a2024c00914e100ee0959012804b4704024803b0502012c44b80a52132053c27280c91cf642b40128ddb00c5012e095942300921e2c320861d033901263c5812b0502012480f8351009602d443e404b80920a0404890ff23820f7484c84e5014a0d4424a814f025609e48898f31186a225c02582af110241849c992b30e1a251c17d87d10fba081c3d8404b80920a0484c84e5014a0d4424a878b0a8e143c0a7827f238243fc04891550a5a1a2423980372726034c13c91130e1a0c0c0d889ab17122dec5c18af51d2606040dc4049807609fc3c58281014a470400090990a8e240c5c7811b029e0524272806308ba11cc2a280370166006429b827905ea152c88982870e1a2e9c5dd80c5173900f635f91e501c500ee218827f0f1604ac14090990076404c30f80c927ae407c8e084e50a8e00f4a0d813700da4edc0fd926f017210b406d852908fa085c38e8118807710c4140803b00fa00049a3403b88621e2c0958fc9046a0124215851d0fa6242c2ac86cd00b500961a880910abe086200ac03b0012005407282f5004a2a4c2af8852802b00ec02a806f002a07942e0805300a2024402581e280a3170402840538122157c43a403b8b82014c060803a8097197c02540c18122157c24b821e80a700ec028c1f3000a02442af8875092e005c19d84f50d6a18c47f3403b85ea009400789331fca3e2c7718e8f1e6e3db401d80e90181012e99c80170096113422a80f90a06014a025c0170096207402881da816b00f49e780b482731bcc285413183da154a095c63b025600da096cdff17ba3f72095d099002e26240198012825311d42408a7e824b00241194123878639fa085c75d098a1512025c04b093104162d585af03e5040e136843681fb18e431f815681cf00cc3c28131202502ce8e080b280531a64073400d8db2170400c8009001a00a2073c15d230e3142014c6d90b0a1fc462780290b75038e0c58e7a81bb07640eb8a6e8197131c08b817a81931b5c059c5c100320f72057c31926e901de839873720e9006603b85990c760064867827901ce4a3c88790a72222006c057941b0496104c05983ad01fa4e5c12d853103cd02ce03b85990c76006431c827f0efe09e4888928f015e0eeca0d90a7221e04ec00e801b02fe039c86785a708a602cc11780c9063e1a4486281890a62) (ReplayFast.packedGroup 6 0xf343ba8b6e807b00e4025803d00a700e4009403d87de00f413c8057221e506c8fd403d8b32057c02e401d807a00e4029801d0025014e01e80390097012c0e28012803b04ac2f68021016618e413c825b04fe1e2c00088fb221e0c5400e83b30356255a025c78b020100f600091c1035204cc01e84270ac21564078403d807a14a489c403d84fe47040d48133004217b4095825b0766255c1b082a1062203f43c58183010e074a010c0210073069c84c402184fe008403680b50c7e18e412a803d21321b84a0d800d00a604ac01c904d000208fc90a80030a8e0fc402580ba8073008403680b52132057c01e80b50c7218fc006805f06a2024428681b70f65008603680b5007a4264370889702be00340e480210072000402f80c10a4e0244063c4930f6503060e6828104f20902036c0c1016a18fc05a909902be04ac2a3805f089201b2060c0b504aa00f484c86e100a609fc000823f049e00e40018537232a42c405dc1870d0d02d63c580fb014704042a4861d09ca0fcc01b40a19d9e37ac1138fa080af1e1413c80b5214e1a8c05986e6807b01e413c80131312429c209815f27b9009607481b30de21c5a00ac0151bce009402640159bce0094050823d007e48cc02a82590322015c04591c121fe024400a855f189e00f406681a1048e0d7a02bc23d007e39ec7c591c10002157c6d480892156015a050cf8b001e00148e08104808b04ac022855e805f04cc0aa802d805e025c0388151006600b42a4875f082607847e4800306a900be0388151005a47042a1841303c2165ca0d923b005d025e0388151005a025c050940303c102868e080a105fe02848e0809700e2054401686890b8206f2050c07102a2112a04bc07102a24262038c02d226201140098da90022025c74b940d02be4002022c011012e47040169131018201c4022807b81ba11ec23e866f027501c60388045803601141e5827a80e30144337816b031101460ba84811851006e11d919501a9004601691310002047c08b801109d2051400d853f00a201c414685d50ac215a428f81010d5e022c2b085d504fa108c6d4813080e30144016807100f303ec0678e9680e309a4063808a80a30044274815f0b81012e0008793073a14da00dc01109d2006c01cd1390b81006e01c8011024213a401691310036012c177810f00a208d403180791b52004c089405186d606bc031404b803615842ab8071002204840a284e9005a44c40008d1f006e36a42cf88f305b60ab4050807a803700dc0288d1f003601c4008812109d200b489880011b52012c2c482e71b5e0b6c1568b8f01434abc0a3405180360bbc12b8588803700e40388011024213a4016801b05c60bbc050920300a201e4245864700c608141d681af02060342050d1311b5207dc11181f3000a16ac1b5806304ae06ba00dc02d2262347c00d80371b52028c1f9401b805a3a5c68f803900e20044090814509d2045c08f802d226200040508da907f207dc0e4801b0176032c0f6914301de2e3a05dd179046a009c9bc403980e20044090814509d2045c08f802d2262000424a810b23ca42cc2b1855b0b7e00e468f811101ee3a5c0508da90a0610e403d4039a166158c2ad85bf0ad2190c8f28495055e05fc18a80391d2e12540508da903ee140c111843902262eec08d80630a4203b201cc0391b52088c0f940398072122c33a812d24061c3c1b34071802213a4016913100e242cc2b1855b0b7e1fd2038c011024211040318001023607fc1778f771f1206347194011805a0044898865080af09a40f8402d807e04940a7854901ea05340a0803f0ebe01c413e8057005901c6012808a8033470405d850f000200640138c7902362e9c0cf8c9f194a16c434b84df01e6018c0388529194222a40ca8165020e31541a087df08e60094026803681e7112c03840bb817605dc038c063033e327c65284df0d2e2e9c2d8801918f2000408d8ca7120e1dc43d181388033000408d8ba7033e327c0798ca10032329c03880bb194a16c434b84df0ee2018c4838c030f3e1aea038c0f30032000429b401983460e643c080710032047408040f380e242640cf80f300c61e2c0bc87050346327c2748ca50d2e069c0dd8013064a056409e92cd194d06ee2a884210eb2162a09ec8930fce2e9c2748ca50b62068c09e8067064a0d0411884ab1211069e0a98024834704f45d380670002046c04a81a70346328c84c84d909d2018c65281090b6219bc0ca86c11942224c3f3823103ea0bf4653808d029e054445941a38346069e8e08902834747045d3862f027a019c0cf8c9f194a1a5c26f84790d6e326c06c81f0832b0254000811b033e327c26c84e900c63294481866f021214542438194833f139484c8070830f009c23e8260812b02540008b13033e308409582190346305407d9099238244e4020889701661394117847d183201b460b8c13083e4734046844918360ca40c3890e834711dc10c419f843243fc23e8c128023004400d8244832718ac0f841838256242a09cc37f0271039e30f80e682ff04ac8ec416f80663d020afc12b00810566019823882171da408541218002079a087c12b0a5d040e095919a820304ac32040fb8256508a07bc12b0a2103c62e9816e80bb017400940ef8862060a067c025021d03362ad8208805f00bc258402387e2))) (q (q (ReplayFast.packedGroup 6 0x3140fd8019002e008c01e83370212027c0a8808c803313842d480178956008200ac66909ca04d42d4815b1fe9003e00a80b9001e035c7004015802a3daa007c0151ed6035c05c8001002a00340288ee31fb2003c019814d1fc6330400b802104ba00640018e3f20da204c126824301863e82001c00307da00d200cc2af0d1201ea00bc8a70a2e0c3c01186890309003e00a80d701723f64028800f005e157c660401580a2006400b814f02a613a400a80b901ae3f8c0078ee31d1e48cc1658e3f0042099c12e906d1eb5006600c84d90056003402885af007637fc293853308ea120407181b10332031427484e50ee61bc405c80ff023201546a186690d2e1824055403b8056006401d8475090206c492080c50a26066201dc02b001a12040714019805611ec00c402b805601b4051847d08ee006492080ae805701648e0800d0076144c27580a300a2019c03c80d70ee219a42708057008602ec8c086970055015e05c84e51c123fd40c88aef040501563b98119018a03fc0ae869709ba01542d686691315015624384dd1096214425e84ef07ce1044232405183fa1204002403589ca04d426a908724021a942938034809f105c01040118d620042026d0ab01810076177800d003a1a2201ec00d09d21a22017c055009d009e34b84dd00e5008e013809520e6143c83484d9003a0034011805700b24ae406e803d0a66149c05a802f16521bc404380df090e01d2013c023000a009c8e088c6804f470401381d9078e08bc05c80d118a2000441287e300ce08c40fa8021010a003408a8081017a3e82013c09b00470ddc3bb8481001a087c0118217004e02142d5924101a6089426f86970d624ae4289848700564602013c481004d008e2408023004f03740ba402389ca1204006821f0d62089495c93eb20d2059c13180950a42071c2a185270372034a00ec4e920d100462d8805a801b43fc22587810a8e14a4016809d00a247040138023003a0044867847b001a0e2423e80dd00370424047400d81920134006823f00350146013847b00b101367e4804d00c2116c2b4898e809b0ca42218172804f008c00890cf238200b405c806302360e24084805080471e04026809d0a8e112c09b8036803b00cc008807f0f02470404e854700e21c9c075803709da04dc85d40118f02007401986050a8e00440b7401d82ee1e04011867d0d060074391809d0896032401b84a704d610fa011c3ad0f021cf405890ff0046018c8678277013a009c11680970245008e011808b075a1e0439e86f921fe094c75e904304b5022e1d6878100461cf487f90cf1f9208cc01682f705f20d04872402382ee43fc011808a813f16b40e0409980b2066c23f80be80f70744747406b81da16c403540778d123e52011d1c10e5a1c8c011801d201200dc03b809f1652008203bc01d0a6201dc8e0872d0e46008c03d82d9006e129c867873701064f541fc8099115a02b4028408389ca078203dd1c10e5a1c8c0118531006e129c867807a80ef1c8c39685312382008c01b84a7219e01dc03dc23f00060fe203bc735003a3f2429891c101a9016e08280048047161402d401d80f6038403b85310a523af4867872d2382416c1248083047e410c29d856122ba007401140e18a6214a48e0807b01c24574821407b8a6214a439b873503950036006807a80a300340284089801a022206ec00d01b902160068084801300340044059801a0162026c00d00990016006800480d7003403540ef801a05b2076c00d0685022e006808a81cf003437b40d7801a244a06ac00d022503460068932819f003418240cd801a18b2065c00d1b7d031e006922a8183003411440bb801a367205cc00d0b8102d60068b188167003464a40af801a32b2052c00d1a0d028e006818a813700340c0408f801a055a043c00d188101e60068cc680db00346624069801a04ea02ec00d0251015e0068c4a80a700346954047801a31d2021c00d197d01060068b6a807b0034614403b801a332201cc00d1a1100c60068d30805f00346224023801a064a010c00d03e100760578212801b47043c5800d003a00ec44b80b32482115c2188021025618bc048909909ca069c020812709263cc46e68329008e00c406b848310761e9c0a18068803b003487f812b2382007444b809106a2426427283dd034e01040db80c6803b1e2c051401382f6121c07c400d8422004c010812b1f92470401c8023020e0074192827f0032000408d803d05720a3c1e988251116017c0068207031205f42d892c6801b003407d802e807b00343bf803b003a09fc000811b057200e4011810700320c9402f8063007a0f4c412888b005e081c0c4817d0b6219e2017c27f0032008c083803900be00bc23b8bb302d2333a01ec779031200be23b8cd2804700b401c8389001b00b4009802107d218e401c805f06aa0fec00e863f001a09e403180230f650076029803900e200bc85d80a4802700e401e80131312010c05c801c808700f401c8078807b007407d801d0c3e0084095827f000200f4073825f069e21b201ec01d112e506c01c861f00421e2c84c802d0a8e052c272812f247647340e98425077e1f241888042803b00f400e80210bda04ac12d82e905ba09e41d6809b069e1e2c84c8547029614dc22284f703a6023c0438241050e506c0c1404b917e) (ReplayFast.packedGroup 5 0x48a9827702660d1413a839100f9001e13b878f0a8e0034344878f000a02e404c8037039e13d2002c001001a02e400880070012001413b8b2900460cdc063805901961a247fa8f9502a605447078e9300ce006a004c0070012004c13a8b290002003400c8017090207ba00bc00104ee008c3bb80110c1e120407c84df2642166c0a48093027d004e2408009000e004400680b904ee09d40118337002607ac00b8b2901c9005e01183370eee003426f859b02c241cc8a9834520fa08dc7ca4013800e09dc0118011001a02e41c3866b1f420f5403b4009800e004400680b9001212040b1827704ea008c10683870c1e3e841c8828303f249f4990820e8013000400f4007800202e401080130012005c003801f89020802003c017017200840098009001e0044000800d0672001c7d0804b104a1f8c00f847503ea045424080e8800f003c19c802100121de41db80110002003401383830046120413080a9095604fc0bd86990de200940da80290d7a001c443860d101203a406c9168805319a413840258d32003c19c8779076e170c9b4802903ea208438987110102029c3068024804f000400680198902012200bc0b90042004c004800f0ef20044000800d03ae005c1c280190672170c0fa84750902098404081e28033003c1c08023070a0004006816311ce11e412180a90ca62efa00bc00f03ae02e4010801300121de40088fa107a220943f1801903ea007c240882310fe003c0088001001a02e40b18027065e005c0fc81390339009e0068163104a222c00881dd0339007e19c82928033003c0eb877907a22094445801108ea003408a848103c6079419c81dd03590026007877900220004006800500120ce41e985c3104a07d4445801f08ee009c00c8038804f003c0408115019a3e8200fc339001a006402e4013801e1de40088001001a004c002800900ce0ce41e9805d104a222c00cc1dd00b1004e01080b90026120420580650106003c00c8001001a02442008475003e039410780f90cd21b4a00fc325001e0044461828b04c6098444883410486213c32984c103bd00660328001001a00b402f840b08f6036c103811b02fa0e140eb86970429004e03280b90902004a00bc00f00de008c054839504563e82009d131001e00840088001001a005c19c801924320e341b9826304c2090c2558171053e12640d280131f210066898800d104a222c14580e503ba063a00bd13100420044000800d04ca3e8423a824d0c92079200ad233009d003e028800d0056003c03280010b5e019c071819902ba14848e080b901fe138433480150232007c4488889109e207c43f80270272)) (q (ReplayFast.packedGroup 4 0x2600780ef06e607cc46383cd104a1f8c1d987f906a61214004830f01020302004c1f3109a1e740fa8231020a01ac067850500a5000e003800300222ca40044011800e0014000800d16520b4a001c007000613940028001001a347c010800f00122ccc121829f04b600cc0228247021a167c01a4009800e139400281f301720e2c01f855f00660052003c007001a000400280090042003c59982430021002600281f30172002400980a080130034003800f01de006419283cd104a1f8c0198021000a07cc0328015049a082c0048017046211dc0fa81150902029200ac0b9002a397a00cc007001e008400281f30002003405c801300322ccc16980a90956090c1b4801b003a0e146948d1d18ee34bc1968294803b2d945ae82ad052a2da200dc06b070a033a00cc007004200140f980b91f4200246d48878802f01a423a90ab03b5004e002800700420934008c20b00990026082806908ee42ac052400780020034003806b04ee00240738089011900260008007019e0034035827700460e1c00281f3020a01a403381070012004483a814d1bd5001e00380b7000e002400281f3017241d413b827500260c1c10e4013a0ea007400082770722008c619819704410046000800d00d200c4020804700b209dc1c8852103aa008c4c880b28013) (q (ReplayFast.packedGroup 1 0x2ca40108001049a00241a0889d0c560302004c4e50abe01c42ed802f04e600d2000c00700062ca4010819100ca13940028001001a0934004800b0abd) (ReplayFast.packedGroup 0 0x4704003800109ca02e40f04001800e04d427280050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30085 : (runProg 6 (evenMask 217) (s30085,get4 s30085 0) p30085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h40 h76 h82 h84 h86 h88 h98 h100 h104 h106 h112
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,Z4612,Z935,Z935⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5514 u106 106),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u86 Z2797 86),(R (R Z6845 u34 34) u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4777 u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5662,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z3004,Z7125,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1350,(R Z5067 u84 84),Z1350,Z1350⟩,⟨Z2331,Z5827,Z2331,Z2331⟩,⟨(R u127 Z3163 127),Z7303,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,Z4372,Z682,Z682⟩,⟨Z1512,(R Z5229 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2550 49),(R (R Z6558 u34 34) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7643 u34 34) u98 98),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R Z4654 u106 106),Z980,Z980⟩,⟨Z1901,Z5541,Z1901,Z1901⟩,⟨(R u127 Z2841 127),Z6919,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3878,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1273,Z4827,Z1273,Z1273⟩,⟨Z2140,Z5720,Z2140,Z2140⟩,⟨(R u127 Z3050 127),(R Z7176 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z502,(R Z4199 u84 84),Z502,Z502⟩,⟨Z1392,Z5116,Z1392,Z1392⟩,⟨Z2367,Z5855,Z2367,Z2367⟩,⟨Z3208,Z7342,Z3208,Z3208⟩⟩,⟨⟨Z707,Z4436,Z707,Z707⟩,⟨Z1538,(R Z5255 u84 84),Z1538,Z1538⟩,⟨(R u113 Z2635 113),Z6727,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3342,(R (R Z7694 u34 34) u98 98),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),Z4692,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z1939 40),Z5574,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2906 u104 104),(R (R Z6999 u34 34) u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3984 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1297,Z4858,Z1297,Z1297⟩,⟨Z2214,Z5741,Z2214,Z2214⟩,⟨Z3095,(R Z7222 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z593 76),(R Z4234 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1423 76),Z5147,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R (R Z5991 u34 34) u98 98),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3227,Z7389,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z737 15),Z4480,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5292 u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6761 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3452,(R (R Z7740 u34 34) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,Z4756,Z1142,Z1142⟩,⟨Z2015,Z5619,Z2015,Z2015⟩,⟨Z2965,Z7064,Z2965,Z2965⟩⟩,⟨⟨(R u88 Z391 88),Z4040,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1318,(R Z4887 u106 106),Z1318,Z1318⟩,⟨(R u36 Z2256 36),Z5802,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3117,(R (R (R Z7252 u34 34) u82 82) u98 98),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z621 15),Z4340,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,Z5178,Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R (R Z6411 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),Z7576,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4527 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5429,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,(R (R Z6808 u34 34) u98 98),Z2755,Z2755⟩,⟨Z3508,(R (R Z7765 u34 34) u98 98),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,Z4620,Z961,Z961⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5523,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2806,Z6875,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R Z4783 u84 84),Z1236,Z1236⟩,⟨Z2104,Z5678,Z2104,Z2104⟩,⟨(R Z3014 u106 106),(R (R Z7131 u34 34) u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z478,Z4166,Z478,Z478⟩,⟨Z1363,(R Z5072 u84 84),Z1363,Z1363⟩,⟨(R Z2344 u111 111),Z5836,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3177,Z7321,Z3177,Z3177⟩⟩,⟨⟨Z689,Z4398,Z689,Z689⟩,⟨(R Z1521 u22 22),(R Z5234 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z6566 u34 34) u98 98),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3297 127),(R (R Z7648 u34 34) u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R Z4664 u106 106),Z990,Z990⟩,⟨Z1919,Z5556,Z1919,Z1919⟩,⟨(R u127 Z2850 127),Z6924,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3882,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1285,Z4837,Z1285,Z1285⟩,⟨Z2148,(R Z5725 u106 106),Z2148,Z2148⟩,⟨(R u127 Z3061 127),(R Z7183 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4206 u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1396,Z5127,Z1396,Z1396⟩,⟨(R u112 Z2377 112),Z5862,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3213,Z7350,Z3213,Z3213⟩⟩,⟨⟨Z717,(R Z4444 u106 106),Z717,Z717⟩,⟨Z1542,(R Z5260 u84 84),Z1542,Z1542⟩,⟨(R u36 Z2663 36),Z6735,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3372,Z7708,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1058 86),Z4706,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1959,Z5584,Z1959,Z1959⟩,⟨(R u49 Z2927 49),(R Z7041 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3998,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,Z4873,Z1301,Z1301⟩,⟨Z2223,Z5751,Z2223,Z2223⟩,⟨Z3100,(R (R (R Z7228 u34 34) u82 82) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z600 76),(R Z4246 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1430 76),Z5162,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R (R Z6063 u34 34) u98 98),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨(R u63 Z3233 63),Z7396,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4494,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1619,(R (R Z5297 u84 84) u106 106),Z1619,Z1619⟩,⟨(R u49 Z2713 49),Z6766,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3458,(R (R Z7746 u34 34) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3794,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1158 88),(R Z4761 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5631,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2977,Z7071,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1326,Z4892,Z1326,Z1326⟩,⟨(R u112 (R u76 Z2287 76) 112),Z5809,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3121,(R Z7262 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z645 79),(R Z4344 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,Z5185,Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R (R Z6495 u34 34) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),(R (R Z7588 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4536,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),(R Z5457 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2777 u22 22),Z6826,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3517,Z7770,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4638,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z6884 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z249,Z3863,Z249,Z249⟩,⟨Z1256,Z4817,Z1256,Z1256⟩,⟨Z2109,Z5693,Z2109,Z2109⟩,⟨Z3018,(R (R Z7135 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u12 12),Z4178,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1371,Z5103,Z1371,Z1371⟩,⟨Z2353,(R Z5841 u106 106),Z2353,Z2353⟩,⟨Z3195,Z7329,Z3195,Z3195⟩⟩,⟨⟨Z693,Z4413,Z693,Z693⟩,⟨(R u86 Z1528 86),(R (R Z5240 u84 84) u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2610 49),Z6683,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,Z7675,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u24 24),(R Z4670 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1924,Z5563,Z1924,Z1924⟩,⟨(R u40 Z2871 40),Z6969,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u86 Z292 86),(R Z3907 u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1289,Z4848,Z1289,Z1289⟩,⟨(R Z2157 u34 34),Z5731,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3071,(R Z7187 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4220 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,Z5135,Z1403,Z1403⟩,⟨(R u112 Z2388 112),Z5872,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3217,(R (R Z7356 u34 34) u98 98),Z3217,Z3217⟩⟩,⟨⟨(R Z721 u80 80),Z4458,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u86 Z1546 86),(R Z5267 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u36 Z2667 36),Z6747,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3393,Z7726,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4726,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5589,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u113 Z2943 113),(R Z7048 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,Z4008,Z349,Z349⟩,⟨Z1305,Z4877,Z1305,Z1305⟩,⟨(R Z2237 u111 111),Z5793,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3108,(R Z7240 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u76 Z607 76),Z4314,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u76 Z1439 76),Z5166,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2518 49),(R (R (R Z6195 u34 34) u82 82) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3239 63),(R (R Z7424 u34 34) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4506,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1630 u24 24),(R Z5304 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),Z6775,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,(R (R Z7756 u34 34) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1167,Z4767,Z1167,Z1167⟩,⟨(R u40 Z2033 40),Z5640,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2983,Z7098,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1335 u82 82),Z4901,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2318,(R Z5817 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z7287 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4352,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R Z5211 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2538 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z7604,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z888,Z4548,Z888,Z888⟩,⟨Z1810,(R Z5488 u106 106),Z1810,Z1810⟩,⟨(R u86 Z2783 86),Z6835,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3525,Z7836,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z4646,Z973,Z973⟩,⟨Z1894,Z5536,Z1894,Z1894⟩,⟨(R u63 Z2826 63),(R Z6906 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3873,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1262,Z4821,Z1262,Z1262⟩,⟨(R Z2134 u106 106),Z5707,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z7166,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z491,Z4186,Z491,Z491⟩,⟨Z1382,Z5112,Z1382,Z1382⟩,⟨Z2357,(R Z5850 u106 106),Z2357,Z2357⟩,⟨Z3199,(R (R Z7333 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z703,Z4422,Z703,Z703⟩,⟨Z1533,(R Z5246 u84 84),Z1533,Z1533⟩,⟨(R u113 Z2624 113),(R Z6714 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3324,(R (R Z7689 u34 34) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,Z4684,Z1038,Z1038⟩,⟨Z1932,(R Z5567 u106 106),Z1932,Z1932⟩,⟨(R u88 Z2892 88),(R (R Z6995 u34 34) u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3947 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1293,Z4853,Z1293,Z1293⟩,⟨Z2205,(R Z5736 u106 106),Z2205,Z2205⟩,⟨Z3091,(R Z7215 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4226 u84 84) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,(R Z5141 u106 106),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5915 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3223,(R (R Z7360 u34 34) u98 98),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z731 15),Z4468,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5283 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2694 u100 100),(R Z6752 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3417,(R (R Z7736 u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4751 u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 Z1978 40),Z5605,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),Z7055,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4024 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1310,Z4882,Z1310,Z1310⟩,⟨Z2242,(R Z5797 u106 106),Z2242,Z2242⟩,⟨Z3112,(R Z7247 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4326,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1464,(R Z5173 u106 106),Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z6291,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),(R (R Z7445 u34 34) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4520,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1659,(R Z5312 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2743 113),(R (R Z6783 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,(R (R Z7760 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3830,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4772 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2040 40),Z5654,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2990,Z7107,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1340 u82 82),(R Z5061 u84 84),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2327,(R Z5822 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3152 127),Z7295,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4366,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R Z5223 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2543 49),(R (R Z6550 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),Z7638,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z923,(R Z4594 u106 106),Z923,Z923⟩,⟨(R Z1815 u100 100),(R Z5493 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2792 86),(R (R Z6840 u34 34) u98 98),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3543,Z7851,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z4614,Z936,Z936⟩,⟨(R u36 Z1826 36),Z5519,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u86 Z2798 86),(R (R Z6846 u34 34) u98 98),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3849,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1228 88),(R Z4778 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z5673 u106 106),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3009,Z7127,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R Z5068 u84 84),Z1355,Z1355⟩,⟨Z2339,Z5830,Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z7304,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z683,Z4374,Z683,Z683⟩,⟨Z1513,(R Z5230 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2568 113),(R (R Z6559 u34 34) u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),(R (R Z7644 u34 34) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,(R Z4656 u106 106),Z984,Z984⟩,⟨Z1911,Z5551,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6920,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z283 86),Z3879,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1274,Z4830,Z1274,Z1274⟩,⟨Z2142,Z5722,Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z7177 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4200 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1393,Z5118,Z1393,Z1393⟩,⟨Z2368,Z5856,Z2368,Z2368⟩,⟨Z3209,(R (R Z7343 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨Z714,Z4438,Z714,Z714⟩,⟨Z1539,(R Z5256 u84 84),Z1539,Z1539⟩,⟨(R u113 Z2636 113),Z6728,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R (R Z7695 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3706,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u86 Z1051 86),Z4698,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z1940 40),Z5575,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2912,(R (R Z7000 u34 34) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z3990,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1298,Z4868,Z1298,Z1298⟩,⟨Z2217,Z5742,Z2217,Z2217⟩,⟨Z3096,(R Z7224 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z594 76),(R Z4236 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1424,Z5157,Z1424,Z1424⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z6017,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨Z3228,Z7392,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z739 15),Z4484,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5293 u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6762 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3454,(R (R Z7742 u34 34) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨(R Z1153 u24 24),Z4757,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2016,Z5623,Z2016,Z2016⟩,⟨Z2966,Z7065,Z2966,Z2966⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4042,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1320,(R Z4888 u106 106),Z1320,Z1320⟩,⟨(R u112 Z2274 112),Z5804,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3118,(R (R (R Z7254 u34 34) u82 82) u98 98),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z622 15),(R Z4341 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,Z5180,Z1480,Z1480⟩,⟨(R u113 Z2531 113),(R (R Z6454 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z7577,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4528 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2767,Z6815,Z2767,Z2767⟩,⟨Z3510,(R (R Z7766 u34 34) u98 98),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z962,(R Z4624 u106 106),Z962,Z962⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5525 u106 106),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u63 Z2811 63),Z6878,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3860,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1247,(R Z4806 u106 106),Z1247,Z1247⟩,⟨Z2105,Z5679,Z2105,Z2105⟩,⟨(R Z3015 u106 106),(R (R Z7132 u34 34) u98 98),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z479,Z4168,Z479,Z479⟩,⟨Z1364,Z5093,Z1364,Z1364⟩,⟨(R Z2345 u111 111),Z5837,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3188,(R (R Z7322 u34 34) u98 98),Z3188,Z3188⟩⟩,⟨⟨Z690,Z4400,Z690,Z690⟩,⟨(R Z1522 u22 22),(R Z5235 u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2596 49),(R (R Z6567 u34 34) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7649 u34 34) u98 98),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z991 u24 24),(R Z4665 u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1920,Z5557,Z1920,Z1920⟩,⟨(R u127 Z2852 127),Z6929,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,⟨Z1286,Z4838,Z1286,Z1286⟩,⟨Z2149,Z5726,Z2149,Z2149⟩,⟨(R u127 Z3062 127),(R Z7184 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4210 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1398,Z5129,Z1398,Z1398⟩,⟨(R u112 Z2378 112),Z5866,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3214,Z7351,Z3214,Z3214⟩⟩,⟨⟨(R Z718 u80 80),Z4448,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u86 Z1543 86),(R (R Z5261 u84 84) u106 106),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u36 Z2664 36),Z6737,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3375,Z7709,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1075,Z4708,Z1075,Z1075⟩,⟨Z1960,Z5585,Z1960,Z1960⟩,⟨(R u49 Z2930 49),(R Z7042 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1302,Z4874,Z1302,Z1302⟩,⟨Z2224,Z5752,Z2224,Z2224⟩,⟨Z3101,(R Z7235 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z601 76),(R Z4248 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1432 76),Z5163,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2510 49),(R (R Z6130 u34 34) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),Z7397,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4496,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),(R Z5298 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2718 49),Z6767,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3460,(R (R Z7747 u34 34) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3810,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1159 88),Z4762,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5635 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2978,Z7095,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),(R Z4122 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1327,Z4893,Z1327,Z1327⟩,⟨Z2295,Z5814,Z2295,Z2295⟩,⟨Z3122,(R Z7264 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z646 79),Z4346,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,Z5190,Z1495,Z1495⟩,⟨(R u113 Z2535 113),Z6519,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R (R Z7591 u34 34) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4542,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1785,(R Z5474 u106 106),Z1785,Z1785⟩,⟨(R Z2778 u22 22),(R (R Z6829 u34 34) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3521,Z7784,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z4640,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1873,Z5533,Z1873,Z1873⟩,⟨(R u63 Z2821 63),Z6885,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z258,Z3864,Z258,Z258⟩,⟨Z1257,Z4818,Z1257,Z1257⟩,⟨(R Z2130 u106 106),Z5697,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3019 63),(R (R Z7136 u34 34) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z484,Z4180,Z484,Z484⟩,⟨Z1376,Z5104,Z1376,Z1376⟩,⟨Z2354,(R Z5842 u106 106),Z2354,Z2354⟩,⟨Z3196,Z7330,Z3196,Z3196⟩⟩,⟨⟨Z694,Z4415,Z694,Z694⟩,⟨Z1529,(R Z5241 u84 84),Z1529,Z1529⟩,⟨(R u113 Z2621 113),Z6691,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,Z7679,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u24 24),(R Z4672 u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u40 Z1926 40),Z5564,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2881 u24 24),(R (R Z6972 u34 34) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z293 86),Z3915,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1290,Z4850,Z1290,Z1290⟩,⟨Z2159,(R Z5732 u106 106),Z2159,Z2159⟩,⟨Z3085,(R Z7190 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4222 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1405,Z5136,Z1405,Z1405⟩,⟨(R u112 Z2389 112),Z5903,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3219,(R (R Z7357 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R Z723 u80 80),Z4460,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1549,(R Z5277 u84 84),Z1549,Z1549⟩,⟨Z2669,(R Z6748 u82 82),Z2669,Z2669⟩,⟨Z3395,Z7727,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1110 86),Z4728,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1974 u104 104),Z5597,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7050 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z4014,Z353,Z353⟩,⟨Z1306,Z4878,Z1306,Z1306⟩,⟨(R Z2238 u111 111),Z5794,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3109,(R Z7244 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u76 Z611 76),Z4316,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1442 u84 84),Z5170,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2521 49),(R (R Z6254 u34 34) u98 98),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3241 63),Z7433,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4510,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1631 u24 24),(R Z5305 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),Z6776,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,(R (R Z7757 u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3823,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1181,(R Z4769 u84 84),Z1181,Z1181⟩,⟨(R u40 Z2034 40),Z5642,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2984,Z7102,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1336 u82 82),Z4902,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2319,(R Z5818 u106 106),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z7290 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4358,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R (R Z5215 u84 84) u106 106),Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R (R Z6539 u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),Z7626,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z889 u22 22),Z4550,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1812 u100 100),(R Z5489 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u86 Z2788 86),Z6836,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3536,Z7839,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,Z4648,Z974,Z974⟩,⟨Z1896,Z5537,Z1896,Z1896⟩,⟨(R u127 Z2834 127),(R (R (R Z6907 u34 34) u82 82) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3874,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1265,Z4823,Z1265,Z1265⟩,⟨Z2135,Z5717,Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z7171,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4188,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1388,Z5113,Z1388,Z1388⟩,⟨Z2358,(R Z5851 u106 106),Z2358,Z2358⟩,⟨Z3200,Z7339,Z3200,Z3200⟩⟩,⟨⟨Z704,Z4426,Z704,Z704⟩,⟨(R u86 Z1534 86),(R Z5247 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2632 113),Z6715,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R (R Z7691 u34 34) u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u22 22),Z4686,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1933,(R Z5569 u106 106),Z1933,Z1933⟩,⟨(R u88 Z2898 88),(R (R Z6996 u34 34) u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z317 15),Z3967,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1294,Z4854,Z1294,Z1294⟩,⟨Z2209,(R Z5737 u106 106),Z2209,Z2209⟩,⟨Z3092,(R Z7216 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4228 u84 84) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1415 u12 12),Z5142,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5931,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3224,(R (R Z7361 u34 34) u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),Z4470,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5284 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2695 u84 84),(R Z6753 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3418,(R (R Z7737 u34 34) u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4753,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u40 Z1980 40),Z5606,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2955 113),Z7056,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,Z4028,Z380,Z380⟩,⟨Z1311,(R Z4883 u106 106),Z1311,Z1311⟩,⟨(R u36 Z2244 36),(R Z5799 u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3113,(R (R (R Z7248 u34 34) u82 82) u98 98),Z3113,Z3113⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4328,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1465,(R Z5175 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2527 113),(R (R Z6310 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R (R Z7450 u34 34) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z811,Z4524,Z811,Z811⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5418,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z6790,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R (R Z7762 u34 34) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3832,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R Z4773 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5656 u106 106),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2992,(R (R Z7108 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z5062 u84 84),Z1341,Z1341⟩,⟨Z2328,Z5823,Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z7296,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,Z4368,Z669,Z669⟩,⟨Z1506,(R Z5224 u84 84),Z1506,Z1506⟩,⟨(R u49 Z2545 49),(R (R Z6551 u34 34) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),Z7640,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z924,(R Z4596 u106 106),Z924,Z924⟩,⟨Z1817,Z5509,Z1817,Z1817⟩,⟨Z2793,(R (R Z6842 u34 34) u98 98),Z2793,Z2793⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z4616,Z937,Z937⟩,⟨(R u36 Z1827 36),Z5520,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u86 Z2799 86),(R (R Z6847 u34 34) u98 98),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4781 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,Z5674,Z2083,Z2083⟩,⟨(R Z3012 u106 106),(R (R Z7128 u34 34) u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z455,(R Z4162 u106 106),Z455,Z455⟩,⟨Z1356,(R Z5070 u84 84),Z1356,Z1356⟩,⟨(R Z2342 u111 111),Z5831,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3166 127),Z7306,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z685,Z4378,Z685,Z685⟩,⟨Z1516,(R Z5232 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2569 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3295 127),(R (R Z7646 u34 34) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,(R Z4661 u106 106),Z985,Z985⟩,⟨Z1912,(R Z5552 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6921,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z3880,Z284,Z284⟩,⟨Z1282,(R Z4831 u106 106),Z1282,Z1282⟩,⟨Z2143,Z5723,Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R (R (R Z7178 u34 34) u82 82) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,(R Z4202 u84 84),Z512,Z512⟩,⟨Z1394,Z5121,Z1394,Z1394⟩,⟨(R Z2369 u48 48),Z5860,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3210,Z7345,Z3210,Z3210⟩⟩,⟨⟨Z715,Z4440,Z715,Z715⟩,⟨(R u86 Z1540 86),(R Z5257 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2645,(R Z6731 u82 82),Z2645,Z2645⟩,⟨Z3357,(R (R Z7696 u34 34) u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨(R u86 Z1053 86),Z4700,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1944,Z5578,Z1944,Z1944⟩,⟨(R u49 Z2920 49),(R Z7037 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3994,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1299,(R Z4869 u106 106),Z1299,Z1299⟩,⟨Z2218,Z5744,Z2218,Z2218⟩,⟨Z3097,(R Z7226 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z595 76),(R Z4242 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1426 76),(R Z5158 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),Z6018,(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨Z3229,Z7394,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z741 15),(R Z4486 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5295 u84 84) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6763 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3455,(R (R Z7744 u34 34) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R Z1154 u24 24),Z4759,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5625 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2971,Z7066,Z2971,Z2971⟩⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,⟨Z1321,Z4889,Z1321,Z1321⟩,⟨(R u112 (R u76 Z2275 76) 112),Z5805,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3119,(R (R (R Z7255 u34 34) u82 82) u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z630 15),(R Z4342 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,Z5181,Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R (R Z6455 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z7585,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4532,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),Z6817,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3512,(R (R Z7767 u34 34) u98 98),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),Z4628,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5529,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u63 Z2814 63),Z6881,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1248,Z4812,Z1248,Z1248⟩,⟨Z2107,Z5686,Z2107,Z2107⟩,⟨(R Z3016 u106 106),(R (R Z7133 u34 34) u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z480 u12 12),Z4170,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1366,(R Z5095 u106 106),Z1366,Z1366⟩,⟨(R Z2347 u111 111),(R Z5838 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3190,Z7324,Z3190,Z3190⟩⟩,⟨⟨Z691,Z4404,Z691,Z691⟩,⟨(R Z1525 u22 22),(R Z5236 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2598 49),Z6667,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),(R (R Z7650 u34 34) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z992 u24 24),(R Z4666 u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1922,Z5558,Z1922,Z1922⟩,⟨Z2855,Z6931,Z2855,Z2855⟩⟩,⟨⟨(R u86 Z289 86),Z3885,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1287,Z4840,Z1287,Z1287⟩,⟨Z2152,Z5729,Z2152,Z2152⟩,⟨(R u127 Z3063 127),(R Z7185 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4211 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1399,(R Z5131 u106 106),Z1399,Z1399⟩,⟨Z2382,Z5867,Z2382,Z2382⟩,⟨Z3215,Z7352,Z3215,Z3215⟩⟩,⟨⟨(R Z719 u80 80),Z4450,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u86 Z1544 86),(R Z5265 u84 84),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2665,(R (R Z6738 u34 34) u98 98),Z2665,Z2665⟩,⟨Z3378,Z7720,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4722,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5586,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u49 Z2932 49),(R (R (R Z7043 u34 34) u82 82) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4004,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1303,Z4875,Z1303,Z1303⟩,⟨Z2225,(R Z5789 u106 106),Z2225,Z2225⟩,⟨Z3105,(R Z7237 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z605 76),(R Z4250 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1433,Z5164,Z1433,Z1433⟩,⟨(R u49 Z2511 49),(R (R Z6131 u34 34) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),Z7411,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4502,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),(R Z5300 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),Z6768,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R (R Z7754 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3813,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1161 88),Z4763,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2029 u111 111),(R Z5636 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2980,Z7096,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z420 1),(R Z4123 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,Z4896,Z1330,Z1330⟩,⟨Z2300,Z5815,Z2300,Z2300⟩,⟨Z3123,(R Z7284 u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z647 79),Z4348,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,Z5191,Z1496,Z1496⟩,⟨(R u113 Z2536 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R (R Z7594 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z886 u22 22),Z4544,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1791,(R Z5481 u106 106),Z1791,Z1791⟩,⟨(R Z2779 u22 22),Z6830,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3522,Z7795,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z4642,Z969,Z969⟩,⟨Z1892,Z5534,Z1892,Z1892⟩,⟨(R u63 Z2823 63),(R (R Z6891 u34 34) u98 98),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1259,(R Z4819 u106 106),Z1259,Z1259⟩,⟨(R Z2131 u106 106),Z5705,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3023 63),Z7142,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4182,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1377,Z5106,Z1377,Z1377⟩,⟨Z2355,(R Z5844 u106 106),Z2355,Z2355⟩,⟨Z3197,Z7331,Z3197,Z3197⟩⟩,⟨⟨Z695,Z4418,Z695,Z695⟩,⟨(R u86 Z1531 86),(R Z5244 u84 84),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2622 113),Z6703,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,Z7686,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R u40 Z1927 40),Z5565,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2886,Z6989,Z2886,Z2886⟩⟩,⟨⟨Z295,Z3931,Z295,Z295⟩,⟨Z1291,Z4851,Z1291,Z1291⟩,⟨(R Z2162 u34 34),(R Z5733 u106 106),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3086,(R Z7191 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4224 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨(R u112 Z2390 112),Z5907,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3220,(R (R Z7358 u34 34) u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z727 15),Z4462,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1553,(R (R Z5278 u84 84) u106 106),Z1553,Z1553⟩,⟨Z2678,(R Z6749 u82 82),Z2678,Z2678⟩,⟨Z3397,Z7731,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4730,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5599,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u113 Z2947 113),(R Z7052 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4016,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1307,Z4880,Z1307,Z1307⟩,⟨(R Z2240 u111 111),Z5795,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3110,(R Z7245 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4318,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1447,Z5171,Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R (R Z6255 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3242 63),Z7436,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4512,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u88 Z1643 88),(R Z5310 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2738 113),Z6777,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3491,(R (R Z7758 u34 34) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3827,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4770 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5650,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2987,Z7104,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),(R Z5059 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2321,(R Z5820 u106 106),Z2321,Z2321⟩,⟨(R u63 Z3140 63),(R Z7291 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4360,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,(R Z5219 u84 84),Z1501,Z1501⟩,⟨Z2541,(R (R Z6546 u34 34) u98 98),Z2541,Z2541⟩,⟨(R u63 Z3268 63),Z7631,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z917,Z4552,Z917,Z917⟩,⟨(R Z1813 u100 100),(R Z5491 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u86 Z2789 86),Z6838,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3539,Z7847,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,(R Z4649 u106 106),Z978,Z978⟩,⟨Z1897,Z5539,Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R Z6914 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,Z3875,Z275,Z275⟩,⟨Z1267,Z4824,Z1267,Z1267⟩,⟨Z2137,(R Z5718 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3045 127),(R Z7173 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4194 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1389,Z5114,Z1389,Z1389⟩,⟨Z2365,(R Z5852 u106 106),Z2365,Z2365⟩,⟨Z3201,Z7340,Z3201,Z3201⟩⟩,⟨⟨Z705,Z4428,Z705,Z705⟩,⟨(R u86 Z1535 86),(R Z5249 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2633 113),Z6720,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3326,(R (R Z7692 u34 34) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1045 u22 22),Z4688,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1934,(R Z5570 u106 106),Z1934,Z1934⟩,⟨(R u88 Z2900 88),(R (R Z6997 u34 34) u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3978,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,Z4856,Z1295,Z1295⟩,⟨Z2210,Z5738,Z2210,Z2210⟩,⟨Z3093,(R (R (R Z7217 u34 34) u82 82) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),(R Z4230 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1416,Z5145,Z1416,Z1416⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5943,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3225,Z7371,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),Z4472,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5285 u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R (R Z6754 u34 34) u82 82) u98 98),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3420,(R (R Z7738 u34 34) u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3747,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,Z4754,Z1129,Z1129⟩,⟨(R u40 Z1983 40),Z5607,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2956 113),Z7057,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4032,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1315,(R Z4884 u106 106),Z1315,Z1315⟩,⟨Z2245,(R Z5800 u106 106),Z2245,Z2245⟩,⟨Z3114,(R (R (R Z7249 u34 34) u82 82) u98 98),Z3114,Z3114⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4334,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1470,(R Z5176 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R (R Z6311 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),Z7567,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4525 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5419,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z6792,Z2750,Z2750⟩,⟨Z3498,(R (R Z7763 u34 34) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4775 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 (R u36 Z2043 36) 40),Z5660,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨Z2998,Z7117,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R Z5064 u84 84),Z1343,Z1343⟩,⟨Z2329,Z5825,Z2329,Z2329⟩,⟨(R u127 Z3154 127),(R (R Z7297 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨Z1507,(R Z5226 u84 84),Z1507,Z1507⟩,⟨(R u49 Z2546 49),(R (R Z6554 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),Z7641,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z926,Z4600,Z926,Z926⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5510,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u86 Z2794 86),(R (R Z6843 u34 34) u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,Z4618,Z941,Z941⟩,⟨(R u36 Z1828 36),Z5521,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2800,Z6871,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R Z4782 u84 84),Z1235,Z1235⟩,⟨Z2084,Z5677,Z2084,Z2084⟩,⟨Z3013,(R (R Z7129 u34 34) u98 98),Z3013,Z3013⟩⟩,⟨⟨Z459,(R Z4164 u106 106),Z459,Z459⟩,⟨Z1361,(R Z5071 u84 84),Z1361,Z1361⟩,⟨(R Z2343 u111 111),Z5835,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3175,Z7320,Z3175,Z3175⟩⟩,⟨⟨Z688,(R Z4396 u106 106),Z688,Z688⟩,⟨Z1519,(R Z5233 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2572 113),(R (R Z6563 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7647 u34 34) u98 98),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R Z4662 u106 106),Z986,Z986⟩,⟨Z1918,Z5553,Z1918,Z1918⟩,⟨(R u127 Z2849 127),(R (R Z6922 u34 34) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3881,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1283,Z4836,Z1283,Z1283⟩,⟨Z2146,Z5724,Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z7180 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4204 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1395,Z5125,Z1395,Z1395⟩,⟨(R u112 Z2376 112),Z5861,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3211,Z7349,Z3211,Z3211⟩⟩,⟨⟨Z716,(R Z4442 u106 106),Z716,Z716⟩,⟨(R u86 Z1541 86),(R Z5259 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2647,Z6732,Z2647,Z2647⟩,⟨Z3359,Z7702,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),Z4704,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1958,Z5579,Z1958,Z1958⟩,⟨(R u49 Z2921 49),(R Z7040 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3996,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1300,Z4870,Z1300,Z1300⟩,⟨Z2219,Z5750,Z2219,Z2219⟩,⟨Z3099,(R Z7227 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z599 76),(R Z4244 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1427,Z5159,Z1427,Z1427⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R (R Z6062 u34 34) u98 98),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨(R u63 Z3232 63),Z7395,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4488 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1606,(R (R Z5296 u84 84) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6764,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,(R (R Z7745 u34 34) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3774,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u88 Z1156 88),Z4760,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5626,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2976,Z7067,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1324,Z4891,Z1324,Z1324⟩,⟨(R u76 Z2278 76),Z5806,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3120,(R (R (R Z7256 u34 34) u82 82) u98 98),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z634 15),(R Z4343 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1492,Z5182,Z1492,Z1492⟩,⟨(R u113 Z2533 113),(R (R Z6494 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3256 127),Z7587,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4534,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R Z2776 u22 22),(R (R Z6819 u34 34) u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3515,(R (R Z7768 u34 34) u98 98),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),Z4632,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z1838 36),Z5530,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2815 63),Z6882,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1254,Z4815,Z1254,Z1254⟩,⟨Z2108,(R Z5692 u106 106),Z2108,Z2108⟩,⟨(R Z3017 u106 106),(R (R Z7134 u34 34) u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z481 u12 12),Z4172,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1369,Z5102,Z1369,Z1369⟩,⟨Z2348,(R Z5840 u106 106),Z2348,Z2348⟩,⟨Z3194,Z7328,Z3194,Z3194⟩⟩,⟨⟨Z692,Z4410,Z692,Z692⟩,⟨Z1527,(R Z5238 u84 84),Z1527,Z1527⟩,⟨(R u49 Z2609 49),Z6670,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7651 u34 34) u98 98),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R Z993 u24 24),(R Z4668 u106 106),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z1923,(R Z5559 u106 106),Z1923,Z1923⟩,⟨Z2859,Z6959,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z290 86),Z3886,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1288,(R Z4842 u106 106),Z1288,Z1288⟩,⟨Z2155,Z5730,Z2155,Z2155⟩,⟨Z3068,(R Z7186 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4218 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,Z5132,Z1401,Z1401⟩,⟨Z2384,Z5868,Z2384,Z2384⟩,⟨Z3216,(R (R Z7354 u34 34) u98 98),Z3216,Z3216⟩⟩,⟨⟨(R Z720 u80 80),Z4452,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1545,(R Z5266 u84 84),Z1545,Z1545⟩,⟨(R u36 Z2666 36),Z6744,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3380,Z7724,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z113,Z3722,Z113,Z113⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4724,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5587,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2940 113),(R Z7044 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4006,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1304,(R Z4876 u106 106),Z1304,Z1304⟩,⟨(R Z2236 u111 111),Z5790,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3106,(R (R (R Z7238 u34 34) u82 82) u98 98),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z606 76),(R Z4251 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u76 Z1436 76),(R Z5165 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2514 49),(R (R (R Z6194 u34 34) u82 82) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),Z7412,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4504,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1629,(R Z5301 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R (R Z6769 u34 34) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R (R Z7755 u34 34) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3816,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1162 88),Z4765,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z5638,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z2981,(R (R Z7097 u34 34) u98 98),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z424 1),Z4130,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1333,Z4897,Z1333,Z1333⟩,⟨Z2317,Z5816,Z2317,Z2317⟩,⟨Z3124,(R Z7286 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),Z4350,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,Z5192,Z1497,Z1497⟩,⟨(R u113 Z2537 113),(R (R Z6535 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7596 u34 34) u98 98),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4546,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1808,Z5487,Z1808,Z1808⟩,⟨Z2781,Z6831,Z2781,Z2781⟩,⟨Z3524,Z7834,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z4644,Z972,Z972⟩,⟨Z1893,(R Z5535 u106 106),Z1893,Z1893⟩,⟨(R u63 Z2824 63),(R Z6901 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3868,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1260,Z4820,Z1260,Z1260⟩,⟨(R Z2133 u106 106),Z5706,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),Z7144,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4184,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1381,(R Z5108 u106 106),Z1381,Z1381⟩,⟨Z2356,(R Z5845 u106 106),Z2356,Z2356⟩,⟨Z3198,Z7332,Z3198,Z3198⟩⟩,⟨⟨Z702,Z4420,Z702,Z702⟩,⟨Z1532,(R Z5245 u84 84),Z1532,Z1532⟩,⟨(R u113 Z2623 113),Z6713,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,(R (R Z7688 u34 34) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1037,Z4682,Z1037,Z1037⟩,⟨(R u40 Z1928 40),(R Z5566 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u88 Z2889 88),(R (R Z6993 u34 34) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3946 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1292,(R Z4852 u106 106),Z1292,Z1292⟩,⟨Z2204,(R Z5735 u106 106),Z2204,Z2204⟩,⟨Z3087,(R Z7199 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4225 u84 84) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,Z5139,Z1409,Z1409⟩,⟨(R Z2399 u106 106),Z5911,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3222,(R (R Z7359 u34 34) u98 98),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z730 15),Z4466,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5282 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2684,(R Z6751 u82 82),Z2684,Z2684⟩,⟨Z3412,(R (R Z7735 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4732,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z1977,(R Z5601 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7053,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4020,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1308,Z4881,Z1308,Z1308⟩,⟨(R Z2241 u111 111),(R Z5796 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3111,(R Z7246 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4322,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1452,(R Z5172 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6283,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3244 63),(R (R Z7444 u34 34) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4518,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1655 u80 80),(R Z5311 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2739 113),Z6778,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3493,(R (R Z7759 u34 34) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3829,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4771 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u40 (R u36 Z2037 36) 40),Z5652,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z2989,Z7106,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1339 u82 82),(R Z5060 u84 84),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2326,(R Z5821 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z7294,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4362,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,(R Z5222 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2542 49),(R (R Z6547 u34 34) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R (R Z7633 u34 34) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z922,Z4592,Z922,Z922⟩,⟨(R Z1814 u100 100),(R Z5492 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,(R (R Z6839 u34 34) u98 98),Z2790,Z2790⟩,⟨Z3540,Z7850,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,(R Z4652 u106 106),Z979,Z979⟩,⟨Z1899,Z5540,Z1899,Z1899⟩,⟨(R u127 Z2840 127),Z6917,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3876,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1268,Z4825,Z1268,Z1268⟩,⟨Z2139,Z5719,Z2139,Z2139⟩,⟨(R u127 Z3049 127),(R Z7175 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4198 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1390,Z5115,Z1390,Z1390⟩,⟨Z2366,Z5854,Z2366,Z2366⟩,⟨Z3203,Z7341,Z3203,Z3203⟩⟩,⟨⟨Z706,Z4434,Z706,Z706⟩,⟨(R u86 Z1537 86),(R (R Z5251 u84 84) u106 106),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u113 Z2634 113),(R (R Z6721 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R (R Z7693 u34 34) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),Z4690,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z1938 40),(R Z5571 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u88 Z2903 88),(R (R Z6998 u34 34) u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3982 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1296,Z4857,Z1296,Z1296⟩,⟨Z2212,Z5740,Z2212,Z2212⟩,⟨Z3094,(R Z7218 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),(R Z4232 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1421,Z5146,Z1421,Z1421⟩,⟨(R u112 Z2492 112),(R (R Z5990 u34 34) u98 98),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3226,Z7375,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z735 15),Z4478,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5291 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6760 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3451,(R (R Z7739 u34 34) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z4755,Z1141,Z1141⟩,⟨Z2003,(R Z5618 u106 106),Z2003,Z2003⟩,⟨(R u113 Z2958 113),(R (R Z7058 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4038,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1317,(R Z4886 u106 106),Z1317,Z1317⟩,⟨(R u36 Z2250 36),(R Z5801 u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3115,(R (R (R Z7251 u34 34) u82 82) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z618,Z4336,Z618,Z618⟩,⟨Z1471,(R Z5177 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),Z7575,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4526 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,Z6807,Z2753,Z2753⟩,⟨Z3506,(R (R Z7764 u34 34) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4776 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 Z2046 40),Z5661,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3002,(R (R Z7118 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,(R (R Z5066 u84 84) u106 106),Z1349,Z1349⟩,⟨Z2330,Z5826,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z7299,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,Z4371,Z676,Z676⟩,⟨Z1510,(R (R Z5228 u84 84) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R (R Z6555 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),Z7642,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z934,Z4604,Z934,Z934⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5512,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u86 Z2795 86),(R (R Z6844 u34 34) u98 98),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3559⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30085 ok30085)
