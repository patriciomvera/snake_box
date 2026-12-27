import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s37824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 8707709956493916209164) (lf 57349)) (node (lf 121506840682645) (lf 14631329882) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221260487196676) (lf 123159932829786) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16040927463) (lf 90167738884132) (lf 16040927463) (lf 16040927463))) (node (node (lf 1188963496839159812) (lf 3408175) (lf 8560199058696801173524) (lf 1188963496839159812)) (node (lf 1368227) (lf 1117024662070427760) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 1116998268757901376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 120952655151160) (lf 1957999) (lf 1957999))) (node (node (lf 1224988445433233416) (lf 3490135) (lf 1062968270456193062) (lf 1224988445433233416)) (node (lf 1581231) (lf 8264961083723387158552) (lf 1581231) (lf 1581231)) (node (lf 15101272217) (lf 1004393985495842824) (lf 15101272217) (lf 15101272217)) (node (lf 7986798647) (lf 1062964973599031378) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 3473791) (lf 8707755018878469062716) (lf 12282159239)) (node (lf 32439015923739) (lf 102266258800686) (lf 32439015923739) (lf 32439015923739)) (node (lf 778331) (lf 1062972117002059788) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 846751500763332616) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335435) (lf 3293453) (lf 1062968268711362572) (lf 1335435)) (node (lf 270351) (lf 981891932828155950) (lf 270351) (lf 270351)) (node (lf 1630345) (lf 8855274920576303972398) (lf 1630345) (lf 1630345)) (node (lf 1621361844068098148) (lf 1004423674323501094) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 5033517067) (lf 3359035) (lf 747687701855387684) (lf 5033517067)) (node (lf 10846928735012479320070) (lf 105562780467216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033618214931) (lf 1008923970718318668) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 1062954528037240892) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3514795) (lf 7748542331546732412970) (lf 3422724115)) (node (lf 12550856883) (lf 8265123213309972791320) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439179) (lf 990896930509520904) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621122665) (lf 1044956072647655516) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88520954912905) (lf 1080971122617221136) (lf 8707908141265799938108) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 117659958689846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 891817739512496148) (lf 15101304993) (lf 15101304993)) (node (lf 1007727) (lf 8560199052099731406856) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 747678905762365460) (lf 9463472261)) (node (lf 1237135) (lf 1135014320964337722) (lf 1237135) (lf 1237135)) (node (lf 12175328519691929477130) (lf 8265006136212335362102) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8255266891) (lf 1044940128319766570) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 8560136017098110894116) (lf 9887580933094851559428)) (node (lf 15637717129) (lf 9150449830861283524624) (lf 15637717129) (lf 15637717129)) (node (lf 6241820693) (lf 1117015860944044116) (lf 6241820693) (lf 6241820693)) (node (lf 1974509) (lf 1044943972181205062) (lf 1974509) (lf 1974509))) (node (node (lf 1220629) (lf 3285391) (lf 990889782341763122) (lf 1220629)) (node (lf 1499191) (lf 783712102706954268) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 860278797688422412) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615731) (lf 129750157590623) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107389979) (lf 1135014318682636312) (lf 990910678834053194) (lf 6107389979)) (node (lf 16980123837) (lf 113262583201856) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 1062954525352886292) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 8559955859918876213260) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 1044916484390191124) (lf 10134560903)) (node (lf 6510092321) (lf 1135020368882270286) (lf 6510092321) (lf 6510092321)) (node (lf 7315628109) (lf 864793388674187322) (lf 7315628109) (lf 7315628109)) (node (lf 68726792478797) (lf 1062954527366152242) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5301739535) (lf 3359055) (lf 8707908128071660404772) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 102264782405656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164807) (lf 122609103093823) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 1044946171204460618) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312389) (lf 3424633) (lf 1062960569982206008) (lf 10537312389)) (node (lf 855784546461073558) (lf 981870486714155036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718556701) (lf 909804096918732812) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 6272631650169745866760) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 12215148598) (lf 8707908153360427843666) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 13825114190) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 958565) (lf 909817291058266148) (lf 958565) (lf 958565)) (node (lf 17249050849) (lf 7305712370893166362636) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 8707754992490189996044) (lf 155659)) (node (lf 103914386137229) (lf 16107462768) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468220762757849094) (lf 131956428636256) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040911015) (lf 105014500982822) (lf 16040911015) (lf 16040911015))) (node (node (lf 1122437) (lf 3522863) (lf 8117513229723985657876) (lf 1122437)) (node (lf 160531180961796) (lf 6715299469142098378768) (lf 160531180961796) (lf 160531180961796)) (node (lf 16175079631) (lf 8855446067257749012544) (lf 16175079631) (lf 16175079631)) (node (lf 7584210991) (lf 129749620613176) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 3473755) (lf 7453286339975785627690) (lf 9731956877)) (node (lf 1581201) (lf 8265006119719660945432) (lf 1581201) (lf 1581201)) (node (lf 1794139) (lf 105012487716872) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 122609640308818) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 117660831105059) (lf 8707773033276978577468) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 11677630510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 860277698713649172) (lf 1827035) (lf 1827035)) (node (lf 141304224522429) (lf 118756383064072) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 990868891620835340) (lf 7158066364012550996100)) (node (lf 188431) (lf 1135014320159031342) (lf 188431) (lf 188431)) (node (lf 1908953) (lf 9298023799943902789678) (lf 1908953) (lf 1908953)) (node (lf 16712016101) (lf 105014501474342) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624254603) (lf 3522875) (lf 8560054952304818077732) (lf 13624254603)) (node (lf 11745419399) (lf 117657408552976) (lf 11745419399) (lf 11745419399)) (node (lf 133605361377491) (lf 1135030259721961548) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926084186217) (lf 909835982755938374) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422773267) (lf 3228003) (lf 990885384295252010) (lf 3422773267)) (node (lf 16308986035) (lf 102265050841116) (lf 16308986035) (lf 16308986035)) (node (lf 121510733373595) (lf 1044909887320743944) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515496) (lf 1062970465587028060) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7969714099905612644488) (lf 13087473688) (lf 8707809067571555745862) (lf 7969714099905612644488)) (node (lf 68723570860061) (lf 138550679928886) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 1004413777510744084) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 945830696323792904) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 747678909788897300) (lf 11074183301)) (node (lf 1826959) (lf 13086916684) (lf 1826959) (lf 1826959)) (node (lf 129207314768011) (lf 963870381587398710) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846266603) (lf 93466273767466) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797112474236461060) (lf 3162439) (lf 8117477209723059650596) (lf 9887797112474236461060)) (node (lf 32438747488267) (lf 1116971880478834704) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 8265123247394833252438) (lf 1761367) (lf 1761367)) (node (lf 7852679251) (lf 108864469893190) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 3457393) (lf 945859281344233528) (lf 10182728842672787832836)) (node (lf 65424767508519) (lf 819740899725983772) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398294557) (lf 765688908842614796) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255332411) (lf 630578718380752904) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 878297595318222876) (lf 8560280153176907939914) (lf 12550643867)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 122605479559188) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 7453223273088327909388) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 7453331363877431509012) (lf 13355835527)) (node (lf 15100813469) (lf 131954482479188) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601153036) (lf 8265123232001670463546) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824881924623630630988) (lf 97864320278578) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956871) (lf 3539279) (lf 7453250308979743342630) (lf 9731956871)) (node (lf 11142328850567594852390) (lf 10201235480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061571270) (lf 129755190755423) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867093) (lf 1062972121162809418) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910023) (lf 3187075) (lf 1062964968028782648) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 7896134290838605381660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 1004418175020449804) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889558125) (lf 972867688592605192) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280084) (lf 13087752250) (lf 120960775520348) (lf 85837127663781805736280084)) (node (lf 12953559201) (lf 136353267253326) (lf 12953559201) (lf 12953559201)) (node (lf 15638241445) (lf 1004418176631062564) (lf 15638241445) (lf 15638241445)) (node (lf 17249018049) (lf 909804095509299212) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 8560199054298754662412) (lf 1204357)) (node (lf 6936696433977169445004) (lf 16912449571) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14430101703) (lf 138554572243056) (lf 14430101703) (lf 14430101703)) (node (lf 9076870068535266164902) (lf 1004411579695415334) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1253513) (lf 3326259) (lf 1044953870738718740) (lf 1253513)) (node (lf 1315106069256880132) (lf 85771570872336) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1843345) (lf 113255335444556) (lf 1843345) (lf 1843345)) (node (lf 16175194347) (lf 14966227000) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 3244381) (lf 118758664765482) (lf 10805715085)) (node (lf 131954281660560) (lf 83568521478168) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398212635) (lf 909832137216704520) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781975) (lf 127558315868264) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188949) (lf 878297594512916496) (lf 945859283626115132) (lf 31338296188949)) (node (lf 103916399583387) (lf 131953073193006) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088922204) (lf 860280997248581652) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153060609606779068) (lf 74774575775752) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 6936714443421567451156) (lf 2483101701)) (node (lf 1319063) (lf 927848737836482614) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 9150593962542034059310) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 1004406082405629994) (lf 16712081641) (lf 16712081641))) (node (node (lf 13624369291) (lf 3408193) (lf 891802890870915108) (lf 13624369291)) (node (lf 127005875364007) (lf 136349106503696) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970752647314) (lf 1117005965339295822) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200706664) (lf 1004418178912763974) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10403094675) (lf 3211625) (lf 8560136024794692288562) (lf 10403094675)) (node (lf 12013838485) (lf 10469670940) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029675210) (lf 74774576095240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185305) (lf 122610311397468) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972865490711117960) (lf 89620398833688) (lf 8707854103567829532742) (lf 972865490711117960)) (node (lf 1423205656265465884) (lf 12482936890) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 13060808272824844976162) (lf 118760074805268) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105535) (lf 990866692597579784) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1543577607) (lf 3408159) (lf 765693308298412052) (lf 1543577607)) (node (lf 2214830097) (lf 123158389325900) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 8265069186607118663734) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 1004411580500721714) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3342663) (lf 972892979239469092) (lf 702640716170477700)) (node (lf 102816082649227) (lf 6715317487938654404632) (lf 102816082649227) (lf 102816082649227)) (node (lf 12617996332616565440534) (lf 9150666047623862812768) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255332403) (lf 1004418179181199434) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981046450943836164) (lf 3178869) (lf 1062952873400696888) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 864776895462899740) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555767885) (lf 76972189745164) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599019) (lf 8117197971152999383048) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 107212853379100) (lf 1044946172009840714) (lf 12550627467)) (node (lf 516143) (lf 13825065036) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1004396186398179364) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 8560027917512914272268) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 8560136008302017871892) (lf 7305658333200028598407)) (node (lf 12953329809) (lf 1080981571400237142) (lf 12953329809) (lf 12953329809)) (node (lf 12322848423038629232654) (lf 927847081589702720) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091627) (lf 122608834625592) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222791) (lf 3277139) (lf 1062940778772758566) (lf 11745222791)) (node (lf 11745452175) (lf 131951596797976) (lf 11745452175) (lf 11745452175)) (node (lf 9076798001593970114710) (lf 1004379691844468744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798484) (lf 118761350226002) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838659603) (lf 3416479) (lf 129756868476984) (lf 5838659603)) (node (lf 66524816023577) (lf 1116978477548601372) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553499295962) (lf 990896930777956364) (lf 138553499295962) (lf 138553499295962)) (node (lf 68727329235005) (lf 738665113464373256) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 1335372) (lf 8707908158857985982556) (lf 86322065875085)) (node (lf 1663171) (lf 15033172052) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 990896932388569124) (lf 7449944167) (lf 7449944167)) (node (lf 9482761497348356702400) (lf 1044912086343680012) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 8117513225325939146764) (lf 1204359)) (node (lf 8117414155484147122316) (lf 107214061273134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430036103) (lf 819750795330633774) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860044900) (lf 1004418176765280294) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033271307) (lf 3522871) (lf 990873289667346452) (lf 5033271307)) (node (lf 30239724199943) (lf 8264843985735028801552) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728595) (lf 123151745450060) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 118760075132988) (lf 16040943823) (lf 16040943823))) (node (node (lf 1319057) (lf 3408225) (lf 7453331375972059414570) (lf 1319057)) (node (lf 63225878437907) (lf 1008889885857841176) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961290) (lf 1004418174752014344) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039929) (lf 129757339123820) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598996) (lf 107212048072720) (lf 118759873216572) (lf 10330428900450345598996)) (node (lf 7010609527555859234970) (lf 105565330604086) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585337444088922144) (lf 105013293023252) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 8117414143935113560072) (lf 1056891) (lf 1056891)))) (node (node (node (lf 106501) (lf 3326229) (lf 8117306064141126238228) (lf 106501)) (node (lf 1269911) (lf 1008913531129298998) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 9150422830154240180278) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 1004413778987139114) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 3522881) (lf 1044925280483213348) (lf 15944059559947)) (node (lf 1368201) (lf 7896026197850478526480) (lf 1368201) (lf 1368201)) (node (lf 7852433491) (lf 1008926169741606996) (lf 7852433491) (lf 7852433491)) (node (lf 1974511) (lf 990900782491205702) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 3195245) (lf 909824989048946738) (lf 14161207443)) (node (lf 12617924756) (lf 131951865233436) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956382669815962) (lf 1004384090159480844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905708339416) (lf 127556167565416) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6107144219) (lf 963859940656201752) (lf 972892981789605962) (lf 6107144219)) (node (lf 12685107357) (lf 131953878499386) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 990873288258060308) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 6936642381429482881036) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 909808493555810324) (lf 2617434119)) (node (lf 4362346521) (lf 963883583041880142) (lf 4362346521) (lf 4362346521)) (node (lf 5167996941) (lf 8265123229802647207990) (lf 5167996941) (lf 5167996941)) (node (lf 9224444023324234301610) (lf 122610043469874) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 85771571798148) (lf 3293515) (lf 1044953871812460580) (lf 85771571798148)) (node (lf 837765199679471754) (lf 9150287705672744402968) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804250415315) (lf 122605479125012) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315731) (lf 990902975072010314) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 3309941) (lf 1062958370958917688) (lf 10537312403)) (node (lf 100617327796375) (lf 8265006121918684200988) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555702301) (lf 891817738975625228) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 666607515399782408) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 118761349611602) (lf 1286173)) (node (lf 1564847) (lf 15033172044) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 860290893927120932) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 7305658327697637818380) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9739988966106397196292) (lf 3260715) (lf 8117459186528457113620) (lf 9739988966106397196292)) (node (lf 319523) (lf 1135026965952036954) (lf 319523) (lf 319523)) (node (lf 16040714443) (lf 1135012667535753280) (lf 16040714443) (lf 16040714443)) (node (lf 131957302051044) (lf 14496030776) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1187857) (lf 3359063) (lf 8117459196424061763622) (lf 1187857)) (node (lf 16040452239) (lf 7084333434206809341976) (lf 16040452239) (lf 16040452239)) (node (lf 16711885015) (lf 860277697908342792) (lf 16711885015) (lf 16711885015)) (node (lf 8121147495) (lf 1004423677276291154) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 3359103) (lf 120954064437304) (lf 12282175639)) (node (lf 1531963) (lf 9150593952646429409308) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 1044912086343999500) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672121417788) (lf 7453250292487068925960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 688163) (lf 121506572230797) (lf 121506572230797)) (node (lf 178127595274316) (lf 123159664394326) (lf 178127595274316) (lf 178127595274316)) (node (lf 7449927751) (lf 1062954526426628132) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 7748479264659274694668) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 846753703544717324) (lf 90117)) (node (lf 103914654638221) (lf 15033172003) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 131956025983066) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 122606553301028) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778631) (lf 3440943) (lf 8707773011286746021908) (lf 10268778631)) (node (lf 1400995) (lf 1135039060579942512) (lf 1400995) (lf 1400995)) (node (lf 1843407) (lf 8265105220901695832128) (lf 1843407) (lf 1843407)) (node (lf 7584211051) (lf 122610311200824) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224996691971784716) (lf 3359067) (lf 118758396821542) (lf 1224996691971784716)) (node (lf 1433745) (lf 8264979098121896673304) (lf 1433745) (lf 1433745)) (node (lf 136904298930329) (lf 860280996443275272) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986667575) (lf 1062964968028889170) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 3506559) (lf 972888582803505212) (lf 14429642887)) (node (lf 67623924949035) (lf 105564793733166) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 105012756643852) (lf 778327) (lf 778327)) (node (lf 139105067049149) (lf 891787497708126216) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597579) (lf 3326221) (lf 118756651991052) (lf 1597579)) (node (lf 778273) (lf 1008913530592428078) (lf 778273) (lf 778273)) (node (lf 15638143175) (lf 864786791067549742) (lf 15638143175) (lf 15638143175)) (node (lf 16712016103) (lf 1044940128051331110) (lf 16712016103) (lf 16712016103))) (node (node (lf 9597722763) (lf 3391803) (lf 972868789983297572) (lf 9597722763)) (node (lf 10847144907794593103878) (lf 9664299024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470512453668972429395) (lf 1008926169741606988) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8855513644349823500462) (lf 1062972120223285308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 3539297) (lf 972888581595545642) (lf 5570207763)) (node (lf 12282388627) (lf 9150593950447406153752) (lf 12282388627) (lf 12282388627)) (node (lf 138003542139091) (lf 990866691188293640) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926621122617) (lf 1044956066809110620) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 119307817394325) (lf 1135014318145765392) (lf 1044938475428446268) (lf 119307817394325)) (node (lf 1548349) (lf 123157516910646) (lf 1548349) (lf 1548349)) (node (lf 17248821465) (lf 891794096455729172) (lf 17248821465) (lf 17248821465)) (node (lf 974959) (lf 8707773004689676255240) (lf 974959) (lf 974959)))) (node (node (node (lf 10000343173) (lf 3244315) (lf 6936723450620822208532) (lf 10000343173)) (node (lf 1564823) (lf 105564055633984) (lf 1564823) (lf 1564823)) (node (lf 12175328519692063694858) (lf 8855301946572114755638) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8255266859) (lf 1062954526829281322) (lf 8255266859) (lf 8255266859))) (node (node (lf 81000833945388945089052676) (lf 3260741) (lf 972886382169604132) (lf 81000833945388945089052676)) (node (lf 1908873) (lf 79170474967056) (lf 1908873) (lf 1908873)) (node (lf 64327672045589) (lf 1135030259721961556) (lf 64327672045589) (lf 64327672045589)) (node (lf 1974505) (lf 1062958376529264710) (lf 1974505) (lf 1974505))) (node (node (lf 15944596496403) (lf 3375473) (lf 1044932977870307378) (lf 15944596496403)) (node (lf 31339772796967) (lf 9297942725255005323292) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 747674510333100044) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 129757338304620) (lf 8389615707) (lf 8389615707))) (node (node (lf 85232590957988797898440714) (lf 10469269532) (lf 1044953874362597450) (lf 85232590957988797898440714)) (node (lf 139101174472861) (lf 12885590080) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 1062930883168428052) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 8707529812508821061644) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 1062930883168108564) (lf 11208302727)) (node (lf 10805813401) (lf 117660831105108) (lf 10805813401) (lf 10805813401)) (node (lf 6241755149) (lf 8265006138411358617658) (lf 6241755149) (lf 6241755149)) (node (lf 68727060930661) (lf 1062972119552196658) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154239495) (lf 3408207) (lf 1044925281288912932) (lf 3154239495)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 122609640030271) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306159701) (lf 1044957722653294666) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 702645114753925252) (lf 3449251) (lf 111058459639864) (lf 702645114753925252)) (node (lf 1107989974220161190) (lf 1008892084881031196) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718491165) (lf 1004413776973873164) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732084845) (lf 738665109437841416) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 13087719478) (lf 1044950570056351826) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 119860592590926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 1004413778584485924) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 801717707270930444) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 9518673074317735018500) (lf 3482023) (lf 891789699818504204) (lf 9518673074317735018500)) (node (lf 121506572181645) (lf 16107724912) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468229558850871302) (lf 136354475212896) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16577781959) (lf 122606687027238) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268844169) (lf 3162419) (lf 8560235087493820203028) (lf 10268844169)) (node (lf 160535408844834) (lf 7084234350616960499728) (lf 160535408844834) (lf 160535408844834)) (node (lf 15101190289) (lf 9150593972437638709312) (lf 15101190289) (lf 15101190289)) (node (lf 7449960527) (lf 129757338239032) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187983) (lf 3490139) (lf 801734199945347114) (lf 1187983)) (node (lf 1974465) (lf 9150449835259330035736) (lf 1974465) (lf 1974465)) (node (lf 51133398278219) (lf 860290892048072712) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 120960776134748) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 878287698908119056) (lf 972892980850081852) (lf 13745439023113)) (node (lf 103916399648939) (lf 117659421818926) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 1004392886789505044) (lf 1827031) (lf 1827031)) (node (lf 139104127525053) (lf 990866690986672136) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3457297) (lf 8707908114877520871436) (lf 1089541)) (node (lf 778255) (lf 878304194132918326) (lf 778255) (lf 778255)) (node (lf 1777801) (lf 7896134300734210031662) (lf 1777801) (lf 1777801)) (node (lf 16712016101) (lf 122606687518758) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476787339) (lf 3277117) (lf 972875387053162532) (lf 11476787339)) (node (lf 15503581351) (lf 119856431841296) (lf 15503581351) (lf 15503581351)) (node (lf 1089990970954113218) (lf 1117024657037197388) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657386792662171752) (lf 1004413780866187334) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570256915) (lf 3309923) (lf 909824986230226994) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 105563585773596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 1062954524547579912) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515448) (lf 1062972122370768988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 972865490711134356) (lf 878297595049787416) (lf 945864781184254022) (lf 972865490711134356)) (node (lf 68723839311901) (lf 105565599039546) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 945860935041040404) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 990910674404868104) (lf 2105591) (lf 2105591)))) (node (node (node (lf 738671712145571973) (lf 3490077) (lf 765693304271880212) (lf 738671712145571973)) (node (lf 8191210140627507527822) (lf 117660831105100) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 981884780365316150) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 122606955954218) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720907) (lf 3211591) (lf 8560199067492894195748) (lf 86321394720907)) (node (lf 58827831894059) (lf 1134986279256752144) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426781003847) (lf 8855446081551400173658) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852679219) (lf 108859436556358) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 118759872757816) (lf 83418980732527781374738436)) (node (lf 65424767508503) (lf 8264961085922410414108) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725718605901) (lf 860285394758287372) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255266907) (lf 6936606350433440595976) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698127515) (lf 878301993364799516) (lf 8707854105766852788298) (lf 14698127515)) (node (lf 532543) (lf 131954281152576) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 860278799299035172) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 7748371178268217606156) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3227943) (lf 7748479269057321205780) (lf 11208417415)) (node (lf 10805780625) (lf 138551552344148) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 9150566947541339553850) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 122607492825138) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3162451) (lf 801732000922091558) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 117657945423896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191327264458147414166) (lf 12818743391) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676557187077582389332) (lf 111063493148746) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691192343) (lf 3219847) (lf 115456506216504) (lf 3691192343)) (node (lf 35737953558553) (lf 981870486714220572) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890977949) (lf 118760074739724) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492573) (lf 8117306057544056471560) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85837127663781805736280076) (lf 12886237248) (lf 1062977069904658536) (lf 85837127663781805736280076)) (node (lf 17248559293) (lf 138552290541646) (lf 17248559293) (lf 17248559293)) (node (lf 15906676901) (lf 118760074936356) (lf 15906676901) (lf 15906676901)) (node (lf 17248952545) (lf 945832893065134092) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 8707773006888699510796) (lf 1335429)) (node (lf 8117288054694580748428) (lf 16912769148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 138555109113976) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 909832139229970470) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3359031) (lf 1062968269248233492) (lf 1138699)) (node (lf 1351813) (lf 6862891436130552741904) (lf 1351813) (lf 1351813)) (node (lf 1974417) (lf 981897974504865868) (lf 1974417) (lf 1974417)) (node (lf 16175194343) (lf 1004411581171810364) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 3277149) (lf 990885382684344362) (lf 10805715085)) (node (lf 1466419) (lf 1008889885857775640) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 1004413776705437704) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781943) (lf 129756868476991) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 878301992559493136) (lf 990910677894529084) (lf 31337759285257)) (node (lf 138001394393259) (lf 136351119769646) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585320401457348640) (lf 1004396185324437524) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445872513899808129212) (lf 7305757404690416893960) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 73733) (lf 3195157) (lf 7305649324896429572116) (lf 73733)) (node (lf 1319055) (lf 107214598209590) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 7084387493895012302902) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974505) (lf 891817740988891178) (lf 1974505) (lf 1974505))) (node (node (lf 13624500363) (lf 3440961) (lf 909817289648832548) (lf 13624500363)) (node (lf 8486322024707295297670) (lf 138548129792016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 8265105228598277226574) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107241) (lf 118760544919622) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 3309929) (lf 846774594265645106) (lf 12013707411)) (node (lf 12684927125) (lf 117658213859356) (lf 12684927125) (lf 12684927125)) (node (lf 8191345281055680184474) (lf 122604674252808) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315186392) (lf 1062977068226936936) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1269787) (lf 107212584878104) (lf 990900777458040902) (lf 1269787)) (node (lf 12953559227) (lf 117660227125306) (lf 12953559227) (lf 12953559227)) (node (lf 1892581) (lf 118757188689940) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 8707908112678497615880) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 7748434233061047418900) (lf 2617319431)) (node (lf 4362346525) (lf 131954482479180) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1008906378532257846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 909824987639660594) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174300680324) (lf 3162443) (lf 8117513238520078680100) (lf 79174300680324)) (node (lf 129205167055019) (lf 7084252369413516525592) (lf 129205167055019) (lf 129205167055019)) (node (lf 12618104422856248672278) (lf 9298240000213807661152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7718199347) (lf 118760813355082) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187332) (lf 3195253) (lf 103361878130744) (lf 10182981046451145187332)) (node (lf 93696104730989123407855654) (lf 7600923335263932383260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057749) (lf 122604942196748) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 8559919828922833928200) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 1062960570519355466) (lf 14698111115)) (node (lf 1581247) (lf 688204) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 860285396368900132) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 8707601870102859120652) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122313) (lf 3162411) (lf 8707709960891962720276) (lf 1122313)) (node (lf 15101075617) (lf 1135024766928781398) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339945998) (lf 105558754033728) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091621) (lf 122609103093816) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706439) (lf 3293523) (lf 8117414160427787976742) (lf 13892706439)) (node (lf 16040452267) (lf 136349643374616) (lf 16040452267) (lf 16040452267)) (node (lf 15101272279) (lf 860268901815189512) (lf 15101272279) (lf 15101272279)) (node (lf 13724936103172250566740) (lf 118761349439570) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838921751) (lf 3441021) (lf 14496464952) (lf 5838921751)) (node (lf 1405158271937331224) (lf 1134992876326518812) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123160135155868) (lf 990868890211549196) (lf 123160135155868) (lf 123160135155868)) (node (lf 68726792364093) (lf 747672308692598792) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186389) (lf 1597516) (lf 1044956067614490716) (lf 103914386186389)) (node (lf 1728707) (lf 16107044948) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 990882084351082532) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 1062926485121597452) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 945832895347048460) (lf 1335431)) (node (lf 8117414157133615890572) (lf 927848737299611694) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 8264961095818015064110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621357445551800420) (lf 118760074952742) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 2885804043) (lf 3178809) (lf 8707908119275567382548) (lf 2885804043)) (node (lf 56628540203047) (lf 95667175669776) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618231379) (lf 131948912214092) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 1004423675799896124) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 3440993) (lf 972880885014036522) (lf 1204243)) (node (lf 11289920815357227327522) (lf 1116976278525345816) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104575551798932480008470554) (lf 118760074706952) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528440393833) (lf 14497079412) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345598984) (lf 963877532305375248) (lf 8560280145480326545468) (lf 10330428900450345598984)) (node (lf 9224227824150620029098) (lf 12214435894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305049) (lf 122605479067668) (lf 15101305049) (lf 15101305049)) (node (lf 1056879) (lf 8560136001704948105224) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 8560027921910960783380) (lf 2483200005)) (node (lf 1269903) (lf 1080971125167358006) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063703115) (lf 9297996782744185028662) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7315742763) (lf 1004418177033715754) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559941) (lf 3547567) (lf 1062939679261130788) (lf 15944059559941)) (node (lf 1908903) (lf 9150404794865009737744) (lf 1908903) (lf 1908903)) (node (lf 5704933397) (lf 1117012562409111636) (lf 5704933397) (lf 5704933397)) (node (lf 16175177961) (lf 990900776048754758) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 3244397) (lf 945853786067976242) (lf 12013756563)) (node (lf 11946721428) (lf 136349911810076) (lf 11946721428) (lf 11946721428)) (node (lf 1810525) (lf 860277698176778252) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186392) (lf 127551134302303) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3959644179) (lf 963877532842246168) (lf 8117513259410799607882) (lf 3959644179)) (node (lf 16980091067) (lf 136351925076026) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 1004423673115541524) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 7453151215494289850380) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 945837291111645204) (lf 4764917767)) (node (lf 6509830169) (lf 981897981551394894) (lf 6509830169) (lf 6509830169)) (node (lf 59929625469003) (lf 9298140897932261146678) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 1004423675128807474) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3342667) (lf 1062968270321975332) (lf 1171471)) (node (lf 1053944579064422562) (lf 9297861658262689251352) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 119311441748119) (lf 122606552866852) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315699) (lf 1004423676739420234) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321931657349) (lf 3342709) (lf 945866977925742648) (lf 86321931657349)) (node (lf 135801968418983) (lf 9150449837458353291292) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 891789698409218060) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 6936642379230459625480) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537319477261) (lf 11677319203) (lf 8560280157574954451026) (lf 33537319477261)) (node (lf 1581121) (lf 16107044940) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 891817740586237988) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 972868788372684812) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1188959098322862084) (lf 3309867) (lf 891794097865015316) (lf 1188959098322862084)) (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 13893197967) (lf 927847081992372288) (lf 13893197967) (lf 13893197967)) (node (lf 138554573168874) (lf 14497079352) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9346855575561) (lf 3408215) (lf 945847188998209574) (lf 9346855575561)) (node (lf 96218744414351) (lf 8264925054926368129048) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564384921) (lf 738665112055087112) (lf 14564384921) (lf 14564384921)) (node (lf 8121147479) (lf 1044950575089516626) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 3383707) (lf 1062977062656868408) (lf 14429659287)) (node (lf 33539064487979) (lf 9298167905236374257692) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295900) (lf 1044957718492545036) (lf 138553499295900) (lf 138553499295900)) (node (lf 114852565098911132447113276) (lf 801715504221143048) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121508719730843) (lf 1597524) (lf 121508719730843) (lf 121508719730843)) (node (lf 178126521466884) (lf 131955757547606) (lf 178126521466884) (lf 178126521466884)) (node (lf 7449927719) (lf 1062939679261450276) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 972880883000770572) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 8117459182130410602508) (lf 155653)) (node (lf 121506840682637) (lf 15033720928) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834057990151) (lf 136354072559706) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 860280998456541222) (lf 15638257831) (lf 15638257831))) (node (node (lf 1122439) (lf 3457327) (lf 909808496374530068) (lf 1122439)) (node (lf 1466531) (lf 5756068777307456864272) (lf 1466531) (lf 1466531)) (node (lf 1974479) (lf 8265123235300205346880) (lf 1974479) (lf 1974479)) (node (lf 7584211047) (lf 127556167467064) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971784712) (lf 3391835) (lf 8707854085975643488294) (lf 1224996691971784712)) (node (lf 1974447) (lf 864774696439644184) (lf 1974447) (lf 1974447)) (node (lf 16711884953) (lf 860285394489851912) (lf 16711884953) (lf 16711884953)) (node (lf 16712130803) (lf 1062972121699680338) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 3539327) (lf 8117477222917199183932) (lf 14429905047)) (node (lf 67623924883483) (lf 11677564974) (lf 67623924883483) (lf 67623924883483)) (node (lf 778319) (lf 76973599350796) (lf 778319) (lf 778319)) (node (lf 141304224653533) (lf 909801896486043656) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335443) (lf 3375377) (lf 8560280119092047478796) (lf 1335443)) (node (lf 221207) (lf 1080959575597105187) (lf 221207) (lf 221207)) (node (lf 14564253833) (lf 7600923345159537033262) (lf 14564253833) (lf 14564253833)) (node (lf 16712016103) (lf 1062954526560845862) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403029131) (lf 3473723) (lf 765702100364902436) (lf 10403029131)) (node (lf 10847144912192639614982) (lf 113259361976336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512451469814947858) (lf 1135026961187029068) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1974385) (lf 122608163913788) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 3162467) (lf 8560199070791429079082) (lf 3422740499)) (node (lf 16308953267) (lf 95667980976156) (lf 16308953267) (lf 16308953267)) (node (lf 121510733439131) (lf 1004423672310235144) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077753) (lf 1044957723861254236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119307280490633) (lf 10200834072) (lf 1062952873937961020) (lf 119307280490633)) (node (lf 35738222026781) (lf 131953610063926) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101272225) (lf 1004411578487455764) (lf 15101272225) (lf 15101272225)) (node (lf 909407) (lf 972892977360420872) (lf 909407) (lf 909407)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 7748380189865518874644) (lf 10000375941)) (node (lf 1826967) (lf 107215269232704) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 9298023804341949300790) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1062972119015325738) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887797105876965343236) (lf 3293509) (lf 7748542328248197529636) (lf 9887797105876965343236)) (node (lf 127554490237064) (lf 1116971880478769168) (lf 127554490237064) (lf 127554490237064)) (node (lf 7852433429) (lf 1117024657037197396) (lf 7852433429) (lf 7852433429)) (node (lf 2105585) (lf 1062958370959122502) (lf 2105585) (lf 2105585))) (node (node (lf 15944596496389) (lf 3408241) (lf 1062947376379822130) (lf 15944596496389)) (node (lf 65424767508531) (lf 6863008536317934354460) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398294605) (lf 1004393985764278284) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615675) (lf 5460866824533992112136) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 10940022812) (lf 1062968272872112202) (lf 10537361555)) (node (lf 16980091037) (lf 117660629778496) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 1062972117538930708) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 666609718449569804) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 81371645542420) (lf 13355786375)) (node (lf 10805813393) (lf 119859854393428) (lf 10805813393) (lf 10805813393)) (node (lf 7315496973) (lf 9150449853951027707962) (lf 7315496973) (lf 7315496973)) (node (lf 62129722662989) (lf 97864320016434) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5301985295) (lf 3457359) (lf 1062939679798427684) (lf 5301985295)) (node (lf 25841409253391) (lf 10201169944) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164759) (lf 14967046207) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415253) (lf 1062960575552520266) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 3506553) (lf 118761349333048) (lf 1237015)) (node (lf 1107989974220161174) (lf 1116978477548535836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105181121531399715726983244) (lf 945860934504169484) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727732019293) (lf 6936714436824497684488) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569869) (lf 12482723875) (lf 1062964968565866578) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 123159127523406) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 827429) (lf 945860936114782244) (lf 827429) (lf 827429)) (node (lf 17249018097) (lf 846753699786588172) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 972888579582279692) (lf 1106053)) (node (lf 121508719730837) (lf 16644333688) (lf 121508719730837) (lf 121508719730837)) (node (lf 1468229559387742214) (lf 138553498501216) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781927) (lf 860290894061338662) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268844169) (lf 3277107) (lf 945837293393559572) (lf 10268844169)) (node (lf 1315106069256880132) (lf 8264825971336519286800) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16174932113) (lf 9298167925027583557696) (lf 16174932113) (lf 16174932113)) (node (lf 7449927727) (lf 12818743352) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 3539291) (lf 846770192461004842) (lf 9731940489)) (node (lf 1974417) (lf 9298023787849274884120) (lf 1974417) (lf 1974417)) (node (lf 51133398278171) (lf 891817738707189768) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577880279) (lf 120960775348316) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 10939924496) (lf 8117513251714218213436) (lf 31337759301653)) (node (lf 103916399648923) (lf 119858445107246) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 860278798225293332) (lf 1827023) (lf 1827023)) (node (lf 1153060609606910172) (lf 1044909887320424456) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 872488965) (lf 3490065) (lf 1062926485658894348) (lf 872488965)) (node (lf 86441664369572614215221262) (lf 878307492667850806) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1908873) (lf 8043708253324154880046) (lf 1908873) (lf 1908873)) (node (lf 1908965) (lf 105014769418282) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3350935) (lf 801730901410463780) (lf 13624270987)) (node (lf 12282290311) (lf 123154966773776) (lf 12282290311) (lf 12282290311)) (node (lf 981902380672499858) (lf 1135043453861691468) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200723052) (lf 945864786217418822) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570453523) (lf 3342691) (lf 118759201636402) (lf 5570453523)) (node (lf 12685041829) (lf 10469605404) (lf 12685041829) (lf 12685041829)) (node (lf 120410684874907) (lf 1062924286098661384) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259417144) (lf 120959097798748) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 972861642219094152) (lf 878301993096364056) (lf 1044953874094161990) (lf 972861642219094152)) (node (lf 1423172670715281436) (lf 12482871354) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942183) (lf 945837291984273428) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 118756383555592) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1105927) (lf 3522845) (lf 6936741465019331723284) (lf 1105927)) (node (lf 1318945) (lf 119859854393420) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 1008906378532192310) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726059) (lf 122607492333618) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720901) (lf 3227975) (lf 8707773020082839044132) (lf 86321394720901)) (node (lf 10994736874783047434250) (lf 8265123208911926280208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834326425623) (lf 9298167939321234718810) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896947) (lf 122608835002438) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981046451145187346) (lf 3506545) (lf 990895278289027128) (lf 10182981046451145187346)) (node (lf 65424633258023) (lf 9150404801462079504412) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398229021) (lf 801717705861644300) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 7453115184498247565320) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 107212853313564) (lf 990902976481296458) (lf 12550627475)) (node (lf 516155) (lf 136352327729216) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1004393987374891044) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 972867688861040652) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 972880883537641492) (lf 13355901063)) (node (lf 12953329817) (lf 981902379597906006) (lf 12953329817) (lf 12953329817)) (node (lf 61028197556295) (lf 9298140900131284402234) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749317144652) (lf 105015977410616) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11745222795) (lf 3195219) (lf 846767993437749286) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 119856968712216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061571222) (lf 860264503768612872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172250681444) (lf 111058459811914) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838675991) (lf 3375485) (lf 120960775323704) (lf 5838675991)) (node (lf 66524816023607) (lf 1008892084881096732) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 118756651819020) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 8560027915313891016712) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 13087801408) (lf 127557845287016) (lf 85837127663780156267462668)) (node (lf 1153027620231151776) (lf 14362001492) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 129757943210148) (lf 118758262431780) (lf 129757943210148) (lf 129757943210148)) (node (lf 17248952513) (lf 118756651499532) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 909804098328018956) (lf 1597573)) (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13893165191) (lf 7084369475098456277038) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 1004413778718703654) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812045835) (lf 3424567) (lf 118757188861972) (lf 1812045835)) (node (lf 1876133) (lf 7084252365015470014480) (lf 1876133) (lf 1876133)) (node (lf 16175079569) (lf 117653516222540) (lf 16175079569) (lf 16175079569)) (node (lf 16175194319) (lf 909830485197799484) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187981) (lf 3318163) (lf 1044928579018096682) (lf 1187981)) (node (lf 32439284424723) (lf 1116976278525280280) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626072694811) (lf 945860934235734024) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577650871) (lf 129756869156972) (lf 16577650871) (lf 16577650871))) (node (node (lf 31338296188937) (lf 107212048007184) (lf 1044953873423073340) (lf 31338296188937)) (node (lf 102816351084699) (lf 138550143057966) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 1004400583371014164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1139548160517701820) (lf 7453331357280361742344) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 7748371182666264117268) (lf 1409392645)) (node (lf 1564833) (lf 963877534855512118) (lf 1564833) (lf 1564833)) (node (lf 58829174317131) (lf 837769591886659638) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040041) (lf 1004411579963850794) (lf 2040041) (lf 2040041))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 118758262112292) (lf 7453250302387237781643)) (node (lf 1368229) (lf 7084369458605781860368) (lf 1368229) (lf 1368229)) (node (lf 6241820755) (lf 8265123242996786741326) (lf 6241820755) (lf 6241820755)) (node (lf 16175194349) (lf 118760544133190) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 3342697) (lf 891810590539431986) (lf 14161191059)) (node (lf 103366039732372) (lf 119857237147676) (lf 103366039732372) (lf 103366039732372)) (node (lf 9224371956933029675162) (lf 860268902083624972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754200477928) (lf 1062977062656868447) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1946378259) (lf 927848735823216664) (lf 8707908146763358076998) (lf 1946378259)) (node (lf 106115557187741) (lf 119859250413626) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 122610043224084) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 6051198665889813790732) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 801722105317441556) (lf 4764803079)) (node (lf 6509830173) (lf 138551552344140) (lf 6509830173) (lf 6509830173)) (node (lf 6241755211) (lf 1116992771199762486) (lf 6241755211) (lf 6241755211)) (node (lf 16846250155) (lf 1004413779524010034) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771571798154) (lf 3195211) (lf 945846089486581796) (lf 85771571798154)) (node (lf 129204361715851) (lf 702645110390882328) (lf 129204361715851) (lf 129204361715851)) (node (lf 12618104422856248573974) (lf 9298276029010826690656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880275) (lf 118760812568650) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 3228021) (lf 118760543928376) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 864776895999770652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 860290892316508172) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 8707493781512778776584) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 981891931620196380) (lf 990910679370924114) (lf 14698373275)) (node (lf 1564859) (lf 14362001484) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1004400584444756004) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 738667312487628812) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13745036271623) (lf 3195179) (lf 846758101591228436) (lf 13745036271623)) (node (lf 8265006124671490523280) (lf 1008926176385433690) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12322920488879339913230) (lf 1008911876090331200) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135039063399416036) (lf 115461539381304) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892968591) (lf 3342675) (lf 8560136018197622521894) (lf 13892968591)) (node (lf 11745419407) (lf 138548666662936) (lf 11745419407) (lf 11745419407)) (node (lf 136904298930391) (lf 666607518017028104) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 122610043732050) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 3506557) (lf 1044956066809086008) (lf 10268893331)) (node (lf 1405189058732695606) (lf 8265123215508996046876) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1135030266232520860) (lf 1004423672578670604) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419804) (lf 6936723444023752441864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 13825761358) (lf 1062970466124005468) (lf 121506572230805)) (node (lf 6778691661) (lf 16643981396) (lf 6778691661) (lf 6778691661)) (node (lf 7047274567) (lf 1004423674189283364) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 76973599031308) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 990910674673303564) (lf 1597575)) (node (lf 270363) (lf 107214061338670) (lf 270363) (lf 270363)) (node (lf 1777863) (lf 9297978763947629002798) (lf 1777863) (lf 1777863)) (node (lf 1621361843598311524) (lf 122610043371558) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5033287691) (lf 3277113) (lf 1044916485195890708) (lf 5033287691)) (node (lf 56628003266567) (lf 100065222246416) (lf 56628003266567) (lf 56628003266567)) (node (lf 63227757764691) (lf 136347495596108) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911055) (lf 1044938474622804028) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 3473761) (lf 8560136020396645777450) (lf 1543675923)) (node (lf 11289920813158002606098) (lf 1134990677303263256) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 118756383383560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393785) (lf 14496464991) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84122774184073) (lf 981891930814890000) (lf 8707854098070271393852) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 113261912113206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474265) (lf 860290892853379092) (lf 141302345474265) (lf 141302345474265)) (node (lf 1056863) (lf 8707709954294892953608) (lf 1056863) (lf 1056863)))) (node (node (node (lf 172037) (lf 3424537) (lf 8707601874500905631764) (lf 172037)) (node (lf 1564827) (lf 1135014320695902262) (lf 1564827) (lf 1564827)) (node (lf 12175256455500821782538) (lf 864791189114060854) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7449960523) (lf 118760074985514) (lf 7449960523) (lf 7449960523))) (node (node (lf 42332338626565) (lf 3178821) (lf 90167738564644) (lf 42332338626565)) (node (lf 1351817) (lf 864770298930003984) (lf 1351817) (lf 1351817)) (node (lf 64327135158293) (lf 1135026961187029076) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175177961) (lf 1004423676470984774) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161240211) (lf 3309933) (lf 1062968271261499442) (lf 14161240211)) (node (lf 103366039732372) (lf 138548935098396) (lf 103366039732372) (lf 103366039732372)) (node (lf 53332555817045) (lf 738667311078342668) (lf 53332555817045) (lf 53332555817045)) (node (lf 140754200363224) (lf 127558315049064) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 6107127827) (lf 1008913529116033048) (lf 8560235117180634153034) (lf 6107127827)) (node (lf 139100906021021) (lf 138550948364346) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1044940126843371540) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 7748299120674179547148) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 118757188370452) (lf 4765048839)) (node (lf 4362346513) (lf 1008919579315667022) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688525) (lf 9150593966940080570422) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930667) (lf 1044940128856637490) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973575) (lf 3391821) (lf 118758262603812) (lf 1140973575)) (node (lf 1053937981793255562) (lf 95667712540696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804250415303) (lf 105014367084580) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 1044946171204288575) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537345173) (lf 3252619) (lf 118760812396600) (lf 10537345173)) (node (lf 135801968418967) (lf 9298023790048298139676) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718556749) (lf 1004411577950584844) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 7748299118475156291592) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521677) (lf 11678277678) (lf 8707854110164899299410) (lf 51129505521677)) (node (lf 35738222010401) (lf 16643981388) (lf 35738222010401) (lf 35738222010401)) (node (lf 893029) (lf 1004411579561197604) (lf 893029) (lf 893029)) (node (lf 17249050873) (lf 7453250294686092181516) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1188963496369373188) (lf 3326251) (lf 972888580119150612) (lf 1188963496369373188)) (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 981890277923520576) (lf 16040714439) (lf 16040714439)) (node (lf 138554371817700) (lf 14967046200) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 18143082815497) (lf 3424599) (lf 990910676418134054) (lf 18143082815497)) (node (lf 131403384971431) (lf 9297942723055982067736) (lf 131403384971431) (lf 131403384971431)) (node (lf 136903762043033) (lf 1004392885984198664) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147447) (lf 1044950569250971730) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 3408255) (lf 129750157590584) (lf 12282159251)) (node (lf 33539064422427) (lf 9298275991627431346204) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 1062954524816015372) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 6936777487219280986120) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88521223348365) (lf 14362894422) (lf 88521223348365) (lf 88521223348365)) (node (lf 178127595208708) (lf 136353804124246) (lf 178127595208708) (lf 178127595208708)) (node (lf 7986798631) (lf 1062972118612672548) (lf 7986798631) (lf 7986798631)) (node (lf 3252619) (lf 8117414146134136815628) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 8560181039900245147660) (lf 155655)) (node (lf 121508719763613) (lf 15033983072) (lf 121508719763613) (lf 121508719763613)) (node (lf 1468229559387799623) (lf 138553095848026) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040911047) (lf 860285396503117862) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778629) (lf 3506479) (lf 972892978165727252) (lf 10268778629)) (node (lf 1351717) (lf 83572547584016) (lf 1351717) (lf 1351717)) (node (lf 1695889) (lf 9298140903429819285568) (lf 1695889) (lf 1695889)) (node (lf 7584211023) (lf 129755190755384) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971768328) (lf 3440987) (lf 990883185271996454) (lf 1224996691971768328)) (node (lf 16174669969) (lf 864774696976515096) (lf 16174669969) (lf 16174669969)) (node (lf 1117015867454570648) (lf 74771019005960) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 115461539659858) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026202252887867526) (lf 107214597963811) (lf 8560199080687033729084) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 113261375242286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 122604942688268) (lf 1843423) (lf 1843423)) (node (lf 141304224653501) (lf 945830694041878536) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597587) (lf 3408145) (lf 8707854071681992327180) (lf 1597587)) (node (lf 221199) (lf 1080971124630487086) (lf 221199) (lf 221199)) (node (lf 15637995657) (lf 864786791604420654) (lf 15637995657) (lf 15637995657)) (node (lf 1908967) (lf 1062972118746890278) (lf 1908967) (lf 1908967))) (node (node (lf 11476770955) (lf 3506491) (lf 7453250307880231714852) (lf 11476770955)) (node (lf 12282355879) (lf 9664364560) (lf 12282355879) (lf 12282355879)) (node (lf 12470512453668838203410) (lf 1117015860944044108) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 62129856946281) (lf 909835989198389318) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570224147) (lf 3195235) (lf 909820591002435626) (lf 5570224147)) (node (lf 12550824083) (lf 100066027552796) (lf 12550824083) (lf 12550824083)) (node (lf 138003542139083) (lf 1044940126038065160) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926621024313) (lf 1062970471157170268) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 720660063086346376) (lf 10939990040) (lf 8707773038774536716358) (lf 720660063086346376)) (node (lf 68723839311931) (lf 136351656640566) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005191840) (lf 909808494965243924) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 115457138689183988937637950) (lf 8117513223126915891208) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 972868788909555732) (lf 11074117765)) (node (lf 1564815) (lf 113262784528460) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 100061195894838) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 105014769909802) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797112474035109892) (lf 3342661) (lf 972888581192892452) (lf 9887797112474035109892)) (node (lf 1400875) (lf 1008885487811330064) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 1135043453861691476) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1990771) (lf 1062972120894373958) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 3441009) (lf 909830483788398648) (lf 46731190542357)) (node (lf 31339772698647) (lf 7084369465202851627036) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605909) (lf 860280996711710732) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255332443) (lf 6051162634893771505672) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361547) (lf 13087506460) (lf 118760812740682) (lf 10537361547)) (node (lf 1135012671898730652) (lf 119859653066816) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 105013293514772) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 738667308461096972) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 7305757411287486660628) (lf 11208351879)) (node (lf 12953329821) (lf 123158389325908) (lf 12953329821) (lf 12953329821)) (node (lf 59929625468941) (lf 1116994970223018042) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 105015306780722) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956875) (lf 3490127) (lf 765703199876530214) (lf 9731956875)) (node (lf 11142112669538808283150) (lf 113259898847256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116066455) (lf 14497079391) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867109) (lf 1062960569982378058) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910035) (lf 3539321) (lf 990907372917112888) (lf 1677910035)) (node (lf 1107989974220062870) (lf 1134992876326453276) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105181121531399715324264476) (lf 945832893937762316) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 68727732019261) (lf 7305649318299359805448) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127537679366701088780) (lf 12483584058) (lf 1062970472834891868) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 131955220676686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906709733) (lf 945846088077295652) (lf 15906709733) (lf 15906709733)) (node (lf 17249018081) (lf 891789696731381772) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 8117477196528920117260) (lf 1138821)) (node (lf 121508719730829) (lf 16644595832) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504854511622) (lf 136355548954736) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15503777959) (lf 891817740720455718) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187977) (lf 3309875) (lf 990910675210174484) (lf 1187977)) (node (lf 1315106069256880132) (lf 9150269686876188377104) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1974497) (lf 9298276011418640646208) (lf 1974497) (lf 1974497)) (node (lf 7449731119) (lf 7785406520) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940489) (lf 3178845) (lf 909820588183715882) (lf 9731940489)) (node (lf 16174817425) (lf 927825091357147160) (lf 16174817425) (lf 16174817425)) (node (lf 67626206978123) (lf 1004411577682149384) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880247) (lf 127557845901416) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 13087408144) (lf 8560235109484052758588) (lf 31337759301641)) (node (lf 138001394393267) (lf 123156980039726) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 1004393986301149204) (lf 1843297) (lf 1843297)) (node (lf 1153060609606910140) (lf 1062924286098341896) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 738671706507608084) (lf 1409359877)) (node (lf 1319067) (lf 107214598144054) (lf 1319067) (lf 1319067)) (node (lf 127557845958792) (lf 9150512897748741242926) (lf 127557845958792) (lf 127557845958792)) (node (lf 16712081641) (lf 122606955462698) (lf 16712081641) (lf 16712081641))) (node (node (lf 11476885643) (lf 3375425) (lf 846766893926121508) (lf 11476885643)) (node (lf 15503646887) (lf 131951059927056) (lf 15503646887) (lf 15503646887)) (node (lf 1089988771729391762) (lf 1008919572671791182) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200723048) (lf 945864779774967878) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10134659219) (lf 3178857) (lf 97864319959090) (lf 10134659219)) (node (lf 12685041813) (lf 113260167282716) (lf 12685041813) (lf 12685041813)) (node (lf 138003407855771) (lf 105012488208392) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456473) (lf 120954064461916) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972865490711134344) (lf 878307490654584856) (lf 1062968272603676742) (lf 972865490711134344)) (node (lf 1423205656064114716) (lf 113262180548666) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 942187) (lf 1004418175557320724) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 8707854069482969071624) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 7453250299084138692628) (lf 1006706695)) (node (lf 2214830105) (lf 123156241842252) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 1116992771199696950) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 891817741525762098) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 3293511) (lf 909817292467552292) (lf 702640716170477700)) (node (lf 10994736881380117200906) (lf 85772107743256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248672326) (lf 9298276025712291807322) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255332435) (lf 945866978798223434) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981044251920580612) (lf 3539313) (lf 1044938474622779448) (lf 10182981044251920580612)) (node (lf 65424633258007) (lf 9297996768450533867548) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605853) (lf 105012756152332) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 972854494452875272) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 8707908148962381332554) (lf 14698111123)) (node (lf 516151) (lf 138551351017536) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 860280998322323492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 8117306059743079727116) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 8117414150532183326740) (lf 13356032135)) (node (lf 15100813465) (lf 1008923977362178134) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 9298167921729048674362) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788191944845590604) (lf 108864469516344) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892706443) (lf 3227987) (lf 118758396330022) (lf 13892706443)) (node (lf 11745452199) (lf 123155503644696) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061472918) (lf 630578720997998600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724918087124272316500) (lf 122609103437898) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3691175955) (lf 3391869) (lf 127557845188664) (lf 3691175955)) (node (lf 66524279136281) (lf 1080949679992766492) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 122610043158540) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366077) (lf 8707601867903835865096) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 622627) (lf 129756868542572) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 14630469716) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 122610043355172) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 990868890009927692) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 972892977628856332) (lf 1138823)) (node (lf 8117414157133615939724) (lf 878301994572759086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503909063) (lf 7600878309163263246382) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642341) (lf 945860936248999974) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885787659) (lf 3506487) (lf 8560280123490093989908) (lf 2885787659)) (node (lf 1368103) (lf 702640712344371216) (lf 1368103) (lf 1368103)) (node (lf 131956429406352) (lf 119852807913548) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194287) (lf 945860937725395004) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187977) (lf 3375457) (lf 93466273447978) (lf 1187977)) (node (lf 63225878470707) (lf 927825091759816728) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626072629275) (lf 945830694914506760) (lf 67626072629275) (lf 67626072629275)) (node (lf 9150697582724241866934) (lf 129756868477023) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330320810210796666888) (lf 927848735286345744) (lf 1062968271932588092) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 102266795671606) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 81368088772628) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060608667254972) (lf 972880882732335112) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 972867689397911572) (lf 2483134469)) (node (lf 1826977) (lf 981891933365026870) (lf 1826977) (lf 1826977)) (node (lf 58829979623499) (lf 8264979114614571089974) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 909820589593149482) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3506497) (lf 990882084149461028) (lf 1155085)) (node (lf 11208532105) (lf 819734302656217104) (lf 11208532105) (lf 11208532105)) (node (lf 64327672045651) (lf 9298276019115222040654) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175194349) (lf 122610043633734) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 3178861) (lf 8560199075189475590194) (lf 12013723795)) (node (lf 12617924772) (lf 123155772080156) (lf 12617924772) (lf 12617924772)) (node (lf 9224371956933029609626) (lf 666609717040283660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754200477912) (lf 1062977070374420584) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3959660571) (lf 107212584943640) (lf 1062958371496099910) (lf 3959660571)) (node (lf 139101174472891) (lf 123157785346106) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 990896931314827284) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 666609714423037964) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 846758097833099284) (lf 2617368583)) (node (lf 2214797329) (lf 113262784577614) (lf 2214797329) (lf 2214797329)) (node (lf 7315497035) (lf 8265105215404137693238) (lf 7315497035) (lf 7315497035)) (node (lf 15772246187) (lf 118760075051058) (lf 15772246187) (lf 15772246187))) (node (node (lf 85771370446980) (lf 3244363) (lf 990910676283916324) (lf 85771370446980)) (node (lf 129205167022219) (lf 8264843990133075312664) (lf 129205167022219) (lf 129205167022219)) (node (lf 119311441748167) (lf 105012756471820) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 122610043666506) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 3277173) (lf 990900775847247928) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 8043645193033766928412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057741) (lf 846753702135431180) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 6051198663690790535176) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 1008913529384468508) (lf 1062968273408983122) (lf 8043618171440365453450)) (node (lf 1564855) (lf 14630469708) (lf 1564855) (lf 1564855)) (node (lf 860261) (lf 105014366765092) (lf 860261) (lf 860261)) (node (lf 8657969249) (lf 747674507715854348) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13745036271621) (lf 3244331) (lf 7748524305053594992660) (lf 13745036271621)) (node (lf 303139) (lf 1080983770423492698) (lf 303139) (lf 303139)) (node (lf 13893198023) (lf 1116998268757835840) (lf 13893198023) (lf 13893198023)) (node (lf 1135039063399416036) (lf 122609640030264) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7600842263877932630150) (lf 3424597) (lf 972886382303821862) (lf 7600842263877932630150)) (node (lf 16040452263) (lf 6715398552731947221016) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509721) (lf 1004384089891045384) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147507) (lf 990907379560972370) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 3539325) (lf 1062970465587003448) (lf 10268893319)) (node (lf 1405189058262908952) (lf 9298140883638609985564) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1135030266232520860) (lf 1044940126306500620) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 765686707202113544) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186381) (lf 13826023502) (lf 1062977063193772136) (lf 103914386186381)) (node (lf 5704884229) (lf 16912449620) (lf 5704884229) (lf 5704884229)) (node (lf 7047274535) (lf 1044940127917113380) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 7453331359479384997900) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1044953870201847820) (lf 1204363)) (node (lf 270359) (lf 963877534318641198) (lf 270359) (lf 270359)) (node (lf 1908935) (lf 7600896323561772761134) (lf 1908935) (lf 1908935)) (node (lf 1621361844068098150) (lf 990896932522786854) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 2885902347) (lf 3326265) (lf 1062930883705405460) (lf 2885902347)) (node (lf 56628540137479) (lf 102264245534736) (lf 56628540137479) (lf 56628540137479)) (node (lf 47834460741651) (lf 138546787287116) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911023) (lf 1044940129527726140) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 3490145) (lf 7453376411968333201450) (lf 1812111379)) (node (lf 11289920815357025861650) (lf 8265105198911463276568) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 122610043125768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295481) (lf 14967046260) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 119307280507029) (lf 1008913528579162128) (lf 990895279899902012) (lf 119307280507029)) (node (lf 9224227824150619963546) (lf 12214501430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821469) (lf 1004406080929234964) (lf 17248821469) (lf 17248821469)) (node (lf 1007735) (lf 846751504521461768) (lf 1007735) (lf 1007735)))) (node (node (node (lf 303109) (lf 3473689) (lf 738671710534139924) (lf 303109)) (node (lf 1826971) (lf 1008913531397734458) (lf 1826971) (lf 1826971)) (node (lf 12175328513094859710474) (lf 864791189650931766) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7449960491) (lf 1004423674591936554) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143965709) (lf 3195205) (lf 972880884611383332) (lf 42333143965709)) (node (lf 1908901) (lf 8265006115321614434320) (lf 1908901) (lf 1908901)) (node (lf 7852499029) (lf 1080987063388209236) (lf 7852499029) (lf 7852499029)) (node (lf 17248952557) (lf 1044943978019749958) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161436819) (lf 3342701) (lf 118759202127922) (lf 14161436819)) (node (lf 12617810068) (lf 7084333436405832597532) (lf 12617810068) (lf 12617810068)) (node (lf 53332555817037) (lf 1004392886252634124) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056315) (lf 129755190820972) (lf 2056315) (lf 2056315))) (node (node (lf 3959644171) (lf 1080971123154092056) (lf 945866980207509578) (lf 3959644171)) (node (lf 12953559197) (lf 12885524544) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 1044957719029415956) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 972858892767887372) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 990873288056438804) (lf 9597689991)) (node (lf 6509830161) (lf 1080977173353726030) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710733) (lf 9298276005921082507318) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 1044957721042681906) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3154255887) (lf 3457357) (lf 990882085760368676) (lf 3154255887)) (node (lf 1053944578863022218) (lf 100065759117336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804250415255) (lf 105014501302310) (lf 135804250415255) (lf 135804250415255)) (node (lf 1126035163082014898) (lf 1044946177043005514) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10268876933) (lf 3375481) (lf 990902974870536248) (lf 10268876933)) (node (lf 135801968320663) (lf 85767544733724) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995575837) (lf 909832137485139980) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846119099) (lf 666607519426314248) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 13087653934) (lf 990907374527807570) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 16912449612) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 909832139095752740) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 801717703244398604) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1188963496839159814) (lf 3359023) (lf 8117477200926966628372) (lf 1188963496839159814)) (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 13893165199) (lf 1008911876090396736) (lf 13893165199) (lf 13893165199)) (node (lf 138554573168868) (lf 120959097602104) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10035172900632860393480) (lf 3473751) (lf 1044953871946678310) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 819738700165857304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711950553) (lf 860278797419986952) (lf 16711950553) (lf 16711950553)) (node (lf 7986896951) (lf 1044957723190165586) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 3441023) (lf 8560181066288524214332) (lf 14429642899)) (node (lf 67624059232299) (lf 100067235512366) (lf 67624059232299) (lf 67624059232299)) (node (lf 794719) (lf 1062926485121916940) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 801715508247674888) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914654638229) (lf 14631067738) (lf 103914654638229) (lf 103914654638229)) (node (lf 178127595274244) (lf 138552827412566) (lf 178127595274244) (lf 178127595274244)) (node (lf 6912794663) (lf 105014367256612) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 8560136003903971360780) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p37824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a422752818ca6113c22580210eae173a93fc227020549e63a9856d0f2549de34486aea4eb02a422852718bce49b63258678a4cb22dc48fc921123d498e13083e6a4b7011491d8028a4a31d340e08386a25b1a443e2421b8b120f543af87c484330864117821a92d716c4949866e927713140908150851f176414748d38bfe01742064811a3fe201603d873d90ba17a64b588108ba324ec39e916f0bce45c44318805118a234c39e916f10c6201446285e9216a00fc2e883fc91a7115c8ae92790e7a45bc2f490b5007e234c8b9493b8e7a45bc2f4928091f3062403e47f5822a034a39ed2511f120a5485a82770066174414788f924a23e2401987f522ba45cc2e88863100a23141fe83ff08b2115426284b90e7a3fb48b6905d22ca0114105929909c6058c0d7826b01b123e69288f89006645cc2e885b90b6e23e44318805118a0ffc26284b920ba459494c84ae91f349447c48295216a09dc019927e8e7b4944309842e8e731cf43d5873891931f7c3c6483ba50a217a3fec8f912f620ea3fad1730ffa49447c488d3117a1fd446485b90b6a49d2469c5d10b7216d41ff84bf097249c422847fda4a23e248b985d1003e02a47f6802d0ffa496c1ff927724c645b23fed2511f1202a47f6802d0ba2231440288630ffa45c42f592648ffb23043fe893b117a1fd449280a91fda02cc888917324f2234c31d928d24da44b294bc76d08ce19ba947d23311794a362e8866f0ede4a3293bc46308aa49da928d29d252e45c42f590b5251e494400785d1254247fc4318805118a4a9c7f680a9021a457406c845522da082c19f52a7a53a4a5c8b8928f24a2007c8b985d108b2118c8ae916d07fe498e2dc85b70972498a950d2a11fda118c8b692a58d824a8e3c5867aa543003c054810d22ba036422a820f22d94a7694b929d22e14a7e3c583c6a53b17448b9925124b6231440288630bd642d413b928f051d4a5e94b82952169496e1fe80391fda029492d52978cb6184c14385eca52724dc4b48924851709dc145429184ee00dc148525d8c7219b2928d29322e616e42da929710b61fd4475925d0082010c7f6905d08b2118c262915d22da4944228525da52e218c40288c5057a42d401f925d22e617442dd85b900524a6482e929b898a0ffa94cc863100a23148b985d1026a459425c83fea52f0af4940d28121694a1e0209286a5270af485a803f04ee45cc2e892930086417494b9258a5270af485a803f04ee49748b985d10b7616e40149293252f23144028863051d4a560ec8150a5274964200905d097204d48b252918c7619b2947c5eb007e42d292ed25d00c2017c0068e7b1cfa00e401e8fed20ba043406781f103fa092a946c32d22954a2e1fe866f25132304942c95d12754976942925d00c643bc13c927ea50b00640268065250a4552943c10d01a54a164318805118a216c3fa88c90bea45cc2e885b90b6e10341ff84c9097212bc8b252838ede1bc2940c03f04ee49fe2e8828ea4fb2314402927b90c647fa93cc45708ca49de8ae80a91fd949d6227846b08ee4554939c5f500aa102a938d16d0a424592400c80112ae1bc2469d0b5006e45cc13b85d1052211942e885b90b6e216c43187f5100a234c462840124b212fc25c905d22da459409a84b10a1214848ae809924df18e4220526d8c26196c13e85d10d9617b42d885f724d70ad487752698e2a06141b2526790b647fa932d1ff2169498e8b285210961498646989691179497e469896910b5497615e90b4851b00e413d85e50519496e92c905d003e003c73d8e7d07f20ff425f8039006645b47f68f890416028c0b181a1033a092a92cc5e1007a13142005257897a048c0a852558e2a0614276525384aa08b42ca884f12f6245a928c5090a4245943648123094d493e0a8924d90c220d64a08834a49705b437d819b0e5a4926420892112c9491e1e7816b0dfa0d5c396889312f6257a922c7530a69490e05380ce8e631cbc39887c4a4830fc432b80b3089d48fe1969054a47b1d741cd523b826204bc125522f911625a44a848678c3a48bc43347978b1a1a8424047958f2a1ea43cb487182f2069a404c80910e1489643788cf922a233a439d22510e548e63d386af12f248de4bd8942a46b25a446952338fea2322918c8c9245f25a449748df9296237a916c96910e548ae46588d4a45305ec125489f9012227a478c80111e1489e00089318bea102a3fcc7f912612236400888c91971fe4465522592d224da911c7cb0d5d21a64b5886891b3201446c487590d225ac43a52218fa21caa90fc96910cd226e4338969113548764ae8876a43717dc30e5219923a485e4a5882a8cff05fc0c180288cf719fc2da867aa42b06040be8028a42705dc0ba8028a4231d4c0e58534901b037c08243e587960f92405c6890fae160406f825f0b2e245c48e880d1016240c41589490a3e040c22f86ac85f70a0417d82d8a41f08c411c8216a41b118c22c915ea417071c0e58450a41311642329160a40f175439286eaa40b07d4100824aa40708cc11d8216a40312fc25a916a9ffb3ff4800846323393ff623284611ff947fe13b828ca3fb1ec43d481c907393ed6033806b04953d168fe8f45005a00c47da4f45a3fa3d5c01b8f44a3fb00bc01a803b1e8d47ee8fd902108c6479a8fdc46508c240728fcc26107c5) (ReplayFast.packedGroup 6 0x25ec48148e192f62382450c97b1141224e4bd8892928325044ab49139282244a455c941115522764a0889c838725740e1491192ba244246bc95d11ad207e4ae881e90b325a442c47f392d21fca475c96911d51e9e4c087a692f326143d3492d92fa1e9a495c9830f4d24a64bf87a6924f25e43d345b1925216c2492c9270b61216649285b090af24b42d84855925616c2116c8570459214e42a822c909f2164116484390a608b2403c84f0459070e42181c28017201c00548039006002a3ffc7ff00151fee3fd800a8fef1fdc00547f38fe6002a1c3c3cd070d0e261e683888a3b160428e44cf8b06133a269c58309a513462c184d089ab160c26a44718b0a11c223ac58508e94da62bf85948b2315fc2c845938afe164a9a7c283269d4d1e2c49346a67b098499e469387aa1a4a922c58924894bce1e992f2a60b161c98252f587aa4bd297fc3f325fd4d9e12f8596a4c71f6c93152d38c8a4b4a958c3f125614ace1f892b2a5771b7495d527587e249d29b2c5df05214a361f8928ca47b0f5491e52118ada484217fc3d905fd12062c6848085b30a0c16c42dd85060b7216dc28305b514c62c4853088a70fc4229444d87e21132225c3f108950d8e1eb836286cf0f5c1b3436987ae0da2255c3f309550e861ea83a087370f541cd439987aa0e62159c28105650b7e14182de85f702ac17d44b387e612ca256c3f3095913c62c584f089df162c27744ed8b1613b21b0c3d706c10d961eb836486570a1419542e185060b8220dc3ef0835113e1f8844e88a30fc422844b187e612c2274c58b09d113ae2c584ea87db0f4c1f645a78b0e169a29cc5890a7114d62c485348a67162429945378b1214da905c3f124154d0e1f79342a32313ec8c852fb87e64bea972c28325c949562c59254a4d30f5c934536383324d8648d883d92c620f29afc4c521792146428822ca08f411c881535d8aa64c9a9adc03d07fd4d6698a815092032484480489592c622529abc06704954d56377935387fe4d464628958a1f7048498b5045a08a43ea9a7c2f101560b729a6c83712b1181630686050e694d2e1378501035d4d2633886730b9d4d1e0e99244a68b018c037842ea68701bc307841aa6830a143aa874f065503c607880ed00514cfe1eb870b02f20d9299ec57f0fb6165299dc7db0aaa051c98e92a926614ce61d29332a66f12e42629086a66b1d4c2b68790895f0fcc2575047898a411a822c4b9098a4112999c555264d46460bd9190a663094c1d2932f836e07a2996c1d301ce092a10fc7d30b064c9424d8903120a25ec4b8891711f6165410f84d2a6571f4c2aa931d2653095449181e9109b22ec426532784c24c3a992c1c10e9a126c28e408d811a09ac0d346938eaa0e6a2ccc57f0b311a4634986910b9d4c8e1eb817906c14c862bf87d30b2a1ca498fc91b12c3258c4b0531d8afe09542aa8594a02b115c2329014a637426425d91dea6331eac3d9878ca62f00f40a793159f620ffa257c6dd095d4c4e9858b3aa323162c388841709dd43ee82484bb21f541d683a84bb232112be09f84aea6234c445bc855116c94c462aa855f194d3fe67fc84bb1f714c3e2bf87db0b2a49941f2530d8372126c28d530b979a0e945dd53098b0e140413787e10b4d0e761ea839ca60f08bc11c81a6a60b140413785a690fb18ec04b85b1059a24b4456887ca60708dc12281a6a603319c131823904294bfe09a84b0a5fb162c2c38506a5f716242c584aaa5f3183430487c4863b09f418e4c6784c6069a602cb7118ce0e946404bfd97fa126c60252f787e604d425752f58eaa0e72896c7df22594bce3f183eca5e30fcc25752ef8bea015430e92ed80fa4bae4998817922a205a902c7bf0f7a481291bc3d304da0f041f6487fa46e21fa404c0df05d90d362fe86cd069a16c4152880912590e7e1ea839ea5d30f543aa839ea5cf072410b52e58cae02cc16f52e38bae187234fc69f0d36173a970c27b012e0b3a96fc42f08fa106a96ecfed03263efa809d01325ba115c81352dd88aa404a96dc5d707fd404e8098461201d4b663d987a90e754b5e3e58776a5ab00e496852d384f6028416752d18bba1002462c91511894b3e1178239035d20de48a8836a59b118c0f0925912763ec64638839915a20e27d3cfa709723ec2928c46108c63d52423c3a504a607041e68917123225ec4b888a1108e49440f492cb8626050419c487787a61fbc13983ec90571f8c3c946ff84be1f5c2bf868907a2037c1bc8917123a25ec4a5884f10fe25e4415894925920bb408181050d5a1abc16385f700a6025c016863b0ba60b3c43d8877122a2574401892910d6002c2d882a502de1bfc11687a703661cfc1cf52c98d120f4406f82ea928b1f2c3a186670a961de4356896f12e22512963c7cf07c5165e2bf87d70b2d4b1601891fea587176c3b7866ea583177c31d827b012e0a44166922d10b54afe06c87dd0f894af61f7858d0b16106a445c969111506c65ec8667181906b60d6823103614aee09f84b286ab0f3c1aa52b98bd222fa931c3cb24c54ade01983fca56b0fbc03480f508354ace054844ca563072c0e3844ca55f162c33f8029038a092a956c97b10fd4aae2bf859703ce4aa648c92a792e2211a950c26d253b05ec0d752998d5e4a4e91b88e081b31d443a785ce81ab035400780d8a51b)) (q (ReplayFast.packedGroup 6 0x1ab2424c9491091496e053828324b552860d88c08a92f0dbca4b549f86de05ac1abc6fd06ad52760c284f0a937096c0cd54998df61caa5d0c16b02da2e82a4bc16b27d9472e809845908ca472a09cc13d0272092aa4ad1c508b24082a49c6671825524657a866715e1523e2ab85590aa22dca624c16b02da31229f6c7d304b64fb2a46c1c907720842a45c7430a8e4b5aa44c1c9073d521e13392f2a90b0a9c17f5483a6a21baaa30c17328c152060ff923aa8ff029ca3e544fa89e0ff2a3ec64d05b950761de941ca72f09849cb547b8e9a4f02a3cc1c925e951de0d282c4a85709443e580bf2855507e493941ea7770944416884b2775499e05f9266a8eb0384933c25124ce51ce90c8102a847508c08153e384be4f8c08240618afe05b40308598a8e3014c152546f8caa0b7a653c25524cd228e45181e896cb2d945bc8563194d2d962ad855716c951b60be8360a8d711cca34c8e51239519e0c284eea8cb05ec277536ba6d24dac3bb536d8f9a4db2a31c3f307e214caa30c70306a9517e42788e8a8bb05e40d380730209516e42681ea9147212c453488191462202a2cc297101125de0db874512ee07aa94bc17b252d515e3fc892491b311d423985f511b21102a2ac1bb070d514e167805328a3200c43d544f8c3a51363fc88bea89702cc16e54498086017c0145447a6d64da2a22c0e5058e5032a21c83d11660f9aa20c30305b950fe0bc81aaa87b072c2b58216a87707541ce5439861a19eaa1bc8fd12355006a008472a86b051c0f35433920a2462a18c3e503d650be42588b6a85b038408153e5a7ca0ffaa15c667280550a648b8598a55f033495747ff82d2059c18e888d0ffd4fe60db93f8a84f07140e38028a7f30ea49fc54258396085aa11d21710a5508648288e2a83f250c356541d83924ba2a0dc25f0b31202e0e0874d101550663d587b30f25505e063866f104624faa0ac7cf074e4f12a09c70d0f895046219940f8d1e11ca36bc6d70f89503634782eaa8171874a04c7f910b9236646c8854a80f1d741cf54058ea615a43c9540381be1a2496653b787564edaa00d37902051c06128926707521c029ffc0df02054ff63e69368a7ab0eac9ea53fb836e4fe63a28388a7ef193416d52298b1648a29fac7cf07ca1de49f9c9571161056e456851c82ab056c0aa8028a7e3239c49553ef89ee4a7240ec7f910394e169c286aca7db16649b0819aa7d71fe449c53e9907a20a29f3c22727894f9643288c6a7c748642cc53e1a55a20929efc241034d4f763a684330a3d4f6e13785a6a7b30f8c9c1819aa7af039423a53d584a6156c98753d38ebe14e29e8c14703314f3e38193cd82e61352380c745036e0f342ad87cd04aa15fc48b891911424a9c4ab8389070e07a40f587790eee491c04b863b0d96048405f866d126e48b44458859059a0c74380868d124d4f2e0bc8364a7271a1c9c953c981be4f129e3c04501a14f161f293a102054f0e4a786ac90a34a9c42849778ef221364268976a6eb07ac9ba8102a783070428f53bf82f20d9a9dec2dd07414eee93f81eaa77305b40cd53b78f9e0f929dac1cb0a6d4ece3438472a7631d0c28f53af915a25d29d6c5df27574d9441dc83b0cdd4ea60ea875f0a6d1ac60a381e88d571ac43cd86aaa74f094c9d2c7d907c94e8e3bc87a10d594e8641688b6a73f09849cec7db07ca4e6e45b9399923e16629cbc7db07c94e5648f8886a72703842395391a42e04129c7c9490d5d4e3605480d6a71707ac9c4d2a926d14e1e3a98536929f22e44a75385a6fa16629c1c841116d4e060dc8743093614729bfd36926fb247c4a6537b905e24329bcc8e110494dde34782eca6eb485c424537391e2230a9b8c7430a394dbe12081aea6db4da43bc936b92ae2462996d36724320412992c8c510a94c36493891680c3201c48b405f80be018412552db9006215296ac22d12554b3608186ad258f20bc4a752ab8bc24d5294bc41109dd4a060708104a4cf1f342ad9368a4a722a449152478eee176c3bc46ff87aa1bfa91fc5e124cd21f613d887c908f150c42351f98afe494a405c53f1015087e37d821e869b09e41a6512d84aa4aaa408c031102126162c0930c8b2b1f4c2ca498386de491a4c0c5e3250525fe2ed929692fb1624996497b8b024c924b8c46525a925be01992da92d31d44896480987a220224b1c3cb258d257601e92cc9297178c8ff428f84ee0a3a49dc3f12501248601e893a922b0ccc91f428984ee0a221f3c3cb07cd0bae1e882ea859f09ec16742cd84f60b32485c25d10190d5e1e78356854b09e415242a384f20a8a150c27905410bb61e882ec85cf0f441734353879e0d4a174c3d105d10c7e13e831e863709f418d48bb879647e21f1c3cb07c50f861e583e087bf0f2c1ef451b8b02146a28fc5810a3d11ce2c284728a33160428c484f9176213a45cc8bb117122a645d88a8913322ec44c488991762222417c8bb105d08b6490822c9097248442548e79242239a456c921121520b6490882c90832484420400b915a002a432c8ad10c9208e4568822903322b440c4891915a2242401c9151005208648a882091e72454479494992962522472c94b11c922164a5888491ef258c47b48fd92c623f24abc97112dd24164b8890491bb25c446e48a392e2228a493c97b124d201e4bd88069207) (q (ReplayFast.packedGroup 6 0x1f403d861b04ae03843539400aa4f216c147552187aa0f64a77c65701660b82675c3d507920f647648ceb1bfe3cfc01f95211c8e549495b846508ae360c77580a929dd5496463952390ca0a3aa90c5f500aa09f431d91ff10b6218c42e923310b2205ca8fc7f91262103436986d10d9a01f430d861d0d0e52ac3e8951d920224aaa8dc031051d3b962fa923310b224c4322863b08d6113c7725519a8ae1872a8bd4090c35545631d8858aa27191421f4b15962a31de63b8c4ea7334e6444b4c7786d60dbc63b540b8bb2502c14755118e7a01f2a87c58501ca08b2544ca8906da2a2aa86c3d707b2542e307806f0565542673d8f1b0e4a3c3a712c3d707b2112c2268e1f8b7a005c1594d418c9649d2585c01701a103260648e1f161611842318e251a82541e1ec83d30d82372e08a831096172c2c6e59501807e1794a6bd1ff10c623141fe4e23807e179493e84009c3721948ff4e178cda52a449f4e13a85e07a2064c0c91c4610a470d4e0d90c6208406340c99616372c2ec80c91c2e00fc8ff8863118a54047064e0f88ee4902706cb0b1b9600fc2ec83fe9b1b4f948ff40c99c362c2c6e585d90192363401f91ff10c6231442d92331c0a04d42cd83fd1c1a384c29092ff095a171426484d70896383c2358e298bea101a706c0c91b1a2c2c22b84591c4a3504105857b0f160cda704c52124e90326a6b80c89c0f02843228440960f026406343458b36141a064ce0d1616372c01d8b0710c6218441b8941029e381c71480c9068a1bbc1b88e08aa0b1e2ca66c20f078d2c1e58594cd1b95032671480c9098a2c1aa81c5210ae153762cd857aa9af1314714468d83b21a32a3bc3a9175503260648d8c982b225c42081988193382406494d71c362c2c1eb83d328ee30541b78b98982b0f4c5714af987ae0f641e98c1506de2be2a6bd4d701921ec43df873b1616372c71185d9051621743fc94dd0589535e1e98bcc81930324703cb0b0bca372a064c0c91c51260e1e28b2a81930d145858dcb019200ec8ff88611282218c41b84c513061bc21a2c6cb068a381a4c1c0c91c1a0f5c1e98983187d383609181211c2e381470349839616372c01d86130dde053c3e489829c0b0f541eb8cdf827e1b74195483b8c9619d2346c761078d0d161ea83d70d8e1b24195813f1c2d03266c68e0d1c4a2c2c6e580c91c52178c346834510763502346ce2907aa0f4c3b0876d078e083470f43459b1a383471294d701920cbc7038e290d962c2c6e585e31c120e8c66f87b907aa1ec41e483d707b20f4c05b820929da0f1c70287610f1a14ec5c18bab17322cac1c18381068a07b4422868d29fb1bb44ad94a990ca0a2a346c5e304ee1c8c493828b0d1a52a2706d50501920cbc7038e290d962c2c6e585e323fe21844a094fd0dde1bb43b080c91c520f541e983c7041a3832a7ec0c91c520f4c58386e9179e1e2c706c4bf1c3d2c1e1e98bc281932c2c6e583d507ae38340648e0702663824714832b0bc61b1ca81950523fe21844a094fd160e1bbaa82cb0b007e372aa81c3d507ae04cc19586dd1c2e540625c8e28960f0f541eb83d30dd2318461f83a906de2d540ae8b06a9fb0f541eb813306561b7470b86c71616372c71485e309721bc241dd4d71616372c9b28465107553de942866ea9af18eca7b8e0499ff0a24632d4f1018903261618e0d18ca33fc1ea83d31a822eac5858dcb006238341bd8e0529ae03e406494ff1c4903265858dcb0bbe4d94a7b886310be2084942846501920ea433754d787b20f4c361831098cb0f541e98bab29da535a585c2bf161653b47028e0907aa1ec41eb87bf07a6388ca7e8d8d06620ccc71487351c0e3834392931306f630e40ae8c6506d62bcaa7ec1411c46382412187b1046a1efc71487350e4a0af467f81a703262bcaa76c3d507b253b2585ce0904861ec411a87bf07a654041998d8d1c5253f415f8e230e6a1c9415e8cff034e064c58554fda9fa0afc71154fd9a8254041998d8d006a38a41968e071c12175426294fcaa0335047068e0907aa1ec411a823d07ae1efc1e995011b1a08440ef8b2716560db498982bf0e6954067148e090f621efc15f8e230e6a1c941ea83d3262654040ae8af2aa030f5c1e98ba7979a0dac5d354ff87aa0f649fb54fd8d960484a7d831d111e222c41b8951029e0dc437754fb86da0dac0a7934d0ddd53e604b80c6a9ef0f541ec86370c720b840598e12a9eb0deca79c63b25c153c640f885ea9df195c17054ed814e0b62a75c5f529d3015420654e78076053c92691fea9cb17d497154e387b20f4c18854e18da604b425254df85861ceaa6ec42525c617d470754dba3fe5366377894110c1535e1bd8e04a9ab1b2c37754d38d121ab2a68c3cd0e8a249a9e2c7d904ba4f1236bc6db0dad533e3a28778a99b00ec14454cb8fe620c40a754c981ca503aa35c25f01c251ac2cc54c78062178ca62c07d29871cf48ff54c180a600cc03e92b907f552fe12d8199107a246c2cc54bd83aa1d7c29a536b8f9a4daaa5dc7e70e6d52e607380e9005152de3f394b2a7434e841f354b5836e1d141c354b384d2169aa14c7db11c250a2a58c7db283552be12f942ca95b156c0f554ab82da1bec26949778ac625daa54c86510ad529e2f283fe92ef0ea44bb48999132248aa52d21500520c8c1b254a38d0e) (ReplayFast.packedGroup 6 0x3504775554d8bee186aaa5c11529c520a642e87f910c6205c03d807d0c3a037c12b816b06de1bf40818355112a20a2aa4c63b12fd551e2858440aa8b19b449fce1b127d550e2ef92c49abf18ec31c8e412a423b7a6a3cd472a42357aaa0c5f50c3554fe43d882129f154f61b58a9c81932b741b58b7e8057032415d802aaa7700fc0198cf8aa73048ca9bce051e0d54d609081231ba638146f2552d84160342a95c03307fe4ae403d402b81920ad4015550d919e2152a54c033118e22fc40c87f900fa0dbc9714ebf903201f275cc36f1d5b0dc45cc4e1f8c6e19e2686cf3f097e3c9a330c3d507ae0f64031c2db1c3e0b62015c02b0bae17946fb402b8192198401580631a1939be44a88429a1b3a1401f950d1d7e47fc43188c50572349c02a8ceb07fe0ff46de83d507a634347908f3909723bec70283370f16368610683c69a1b118ca838d7680c71ec43df873500c521fe2de867480c70324015887f007e47fc42d886310ba48cc40b88c50ff2018c4b784c5097e12e468648ff91ca23fa686c03f2a1a0f5c1ec8d0d0bde17d41598da11d723ab4006804d0032531c7028189066e08340b14d0da5c61c94a848e6f1cfe01546ac840d031213241a240638cc200ac01f91ff10ba1fe41eb83d92a56343403182b30b6616f430d86a50cf13436a868d0d1a223892764c33f2a460cda43fc0c9005621fca54893490ff0324a868ec9019200ac01f91ff10c623141ff885b246617d4712861b10fe050425d87d10d4a0324330865b048608d41eb83d92a520acc0268063081610340d386870df61ab44a3894311fa4ab426994ab045205cc1768af6aa5316cc2de867890ff0324330802b1c4a17d401f91ff10c6205c42d92330cb621fc15c8d2eaa470f541eb8af982660caa43fc7d100aa356403d840b081a062412b868710fe535c1b88af8a9af05b4a4c9249a492066243fd4d310fe2022015c6611cc237dc015950d1bb637fc7728dd6a44f1dc43784ee58e4a5392015d50d1bb637dc4978933246623140158df11bfe12fc1ff83f90072489c22a8d3b08d6377c6e5c64b251900ae6fb8933118a3b946c4892f1bfe48cca868ddb0bea1ee411e83d707b200ac4b783ff07f233e40008039244e018c2068d3b0566375c26485bf1b961c9497b8ddf0a7210cc65d402ba46612e46f28deb1c0a04d46e9827d0d962164a6b83fd256e00ac01c8cf91a76547e0d2820b02c5535ea868ddb07ae0f64a6b82b30b7e4bdc97f84c90a42101c21a8ddea9af18dc0268017081611ac21a844f1bbd43ee2e2867c9dcb00f41ff8ec3898a37fa730c7b10f7e1cd272ec521095538ce26290fa9c4b00fc72e91fe9ab3015403e4d119a5e1c946844ceb8076064ca62466199d6543433086cb2a5a38946ed8ec31ab2543476194d72a46344431d95211c653896a968e251bf200fc74391ff0e4a397642e87f929c93896a9686cb2a520ae467c8cdd0bea09f41e4951f1bbe54846e7863b1c4a2152330cceb0cc237dc72e803f1c0a54cc77d4e4f918a0ffa330d50d1cc2376c7278ec304ee00fc7028ead0d9212e48ff885b10c62184462894112de4b44378952b0cc22162730ce611c0a3b946fc8f01007e54ce25c8d8c9dcb38142fa83d507ae0f64a948de50d9212e477282b30b7a16fc195801f02660b846c48dcf007a09ec31d932507fd3b961ea83d707b2013400b801900c60cac67c85c512de0b8445e8dcf04f63b92a94c03f04ee17d48ff923f10c6217446287f907fe0ff4a72861b0dc6197c42c4cebaa1a33ac79c952900c63b246978dff1e7e00cca0091feaa5354a4730553180aa064c03e552987aa0f5c1ec82b30b7e0cac0998e052a1a54cca948ddb1d5a54c46d055339bf23c046e09531807e0a3c25d93e4aa530f541eb83d9056616fc195801f0bde16f46ff8277007e0a3c42d886310ba500491988c50ff2535c1ff83fd0c36344432f844f2a522164235849d080d3986a868e4f1ba6398401f828f28020ae46824ceb99d654b66fb8f33007e0ae4693952d1aee1194a98552d807e54b476f84572a6349f495b552f814e0b82a96d50d1d7e015401f83d707b254b48ff800d10b60acc9198dcaaa5b02a4a868ebf00aa00fc8ff8e8510c6205c462807b00fa4adc07c819308c203446de820b1e41372e2de85ef251a11ac2054d03812e0312675cceb1b96340c15c8d2a9a07535c68895212a5a18ec681552da9ae3444a9186c70da654a2688c2b91a2154a601f83d707b20ae468a91ff10c623141fe846108ca3484a948cecaa4700fca95827d2a46215aa95d50d07ae0f642f785f50566018c68654d788ae3a9e01f94d69a070ae46814dcb99d60ae467c4cebaa1a33aa6acc03f1ab23a9c22b952507f9356601f950d07b20f4c8ff886310be217440b88c5250a1fe495b846108ca3ae46ac952b0d4a372aa95d50d2a4238cc31d824307ae1efc1ec861b0c4219ac2f787190ec20acc026807d03123acc2cd85070ae21484278551f806617d402a827d08ae18e41fe88bd118e22fc91988591032547aa94c521015212c422880190b7a0aca712d5211b9e18ec01985f500aa09f44678817118a24c4206807d256e11ac264818908c238946f58df10a42166c6f285070da61c6442c892f29c950060198863118a4adc23284570bea015442d886310ba48cc40b87f91262)))) (q (q (ReplayFast.packedGroup 6 0xac66e8dff0d9612e425f87230e3a37946f58df1026a082c0b181a519f254ec02994ed1b9e18ec150807901f20352150c02b068609e44078815243e222c42c889d05420c742fd8373024a0c6c01582e507920f5c1c0838312562c9c129822c968b0f541eb83d3186630ec1d58b4492b3256455bcec31b1125661ea83d31bfe12fc6f8820b253e0cda32fc65f0bc237fa414c3d707a63ab232fcdd300560d0c69d8cdd0cbe04a4092811507920f5c1ec83d3183230fc55b80df04ba508a32fcd3b022a00ac1a183d507ae0f641e98dff0d960c7444589510de2306455b8c3f186a037c12e9414813b027432f88291bfd23ce008801f0fe920a604e8e050cbe20a469d88f32a4636241ea83d70656004408d801f1bca12e401e895911860ffa4acc03d106a054447cc1d901ad23ce7028de509721b242e285b71a22373c4798df912b23074378895111d6129c28492751bbe191447c495991e637e470295351b1217142db8de509721b244ac86f1183b1d8477b495992a201146888dcf0f7208f447c86451bbe02a46a0853512ab082c06b48f9805609e442c85f71bee1af433c48f38b8a34446e78e051bca12e4364863b11e600147278c2891e717146888dcf0c7638146f284b90d9225646c4832f1bb21dbc3788c2912aa23cc94284a711f24b0a4acc5c51c0a379425c86c9183a256437887611ac930763648c1c9acb0f541e9876f0eda3764621d4cd1be130a6015827910aa17fc2fb8ddb083e37da60ec4bb11e62314253925911f3142422b92751bbd197e47c8331105238141968d650cbe366473a8e6d007a13149a990fa8cbf359419688f9066220a4702802b04f2197c6d58d351b3a1b2425c94ed0ede3644378863b12a2216415f85f71b79197e3d8865b0f721e3c1eb87bf007a131432f8d8d0d92048c61494ed057e1cd47208e9f0ede43ec60e89511826310c6e0c36d175130a609186c9098a00f411a823d1aaa084487d895112b223ac41b84a724ae14240f18d711ad6166c2bb4c1d87ae0f641e98c2929f630726c6c2bf1df5197e3d8865b0f721e3c01582790f7e184c2fb87250e6a197c3648e970ede304a32fc4c50dde25444ac895310b223143fc92590cbe18626b2c331105238146e38f071d1a54e425d8d65057a34ba6b2c193262d23e647c954f1b0523e619888291c0a0f543d887bf07a635946e08f01007a131409186c91d0e0cb475082bf0e6a23e47994d658662541c6a7832d046a08f46aa821107aa1ec43df83d3057e35dc4c0c7350e4a4c4a47cc72526161bbc9a681509053178404e85d71bfe0afc79c409d8bca381441488f9007e02744c08d651a6a12ec6c64981930254cc7028efb09763432a99ce051a1a12ec2148ef0aa5f005c069528383b20352925c011003e034266bc401251219b24c0cdbd1c0a36ac01f8cd71b3a47fc43089411b8e12e436489812506370268ac01f0022034a66bce051b5600fc6e384b923fe218c46284012506370406a8461041e36da04ec8f9013a045469a409d8056027407c803f105247fc4318861106e205c4a0951f19ae3454015803f01f247fc43188172a3e04346974d159c0a13140868d1502461b240a786ef07ae0f4c676c36f06e230fa66bc02b007e03e48ff8863102e547c6bb82c319d9027601f88f91052381408a8cd71aca34d46c191ff0d9212f4091802b04f20f2442d886310c223ac41b8941094a129c92b814f0dde1bc437d816d0e86153c0dc824f0f921cb4925896500a622b411687f3013a147aa8fc053032601e2941c3d907a61af418850fb897a3486364928291f320a447c4c43805609e41ea83d707a62e645d5829b0596216247cc03f11f2386c4ad48f9807e381447c8d652a66360a47cc32f2a4604cc70288f91886348487d82c31d3d2bde1b6837115ed43ee36386f10ec2260477b82c31e653bde2db90fa9a430b0c79c4d1187aa0f64a974c43808a310c78384b51e36547c7964c43808a12e425f8ef12a3e3bda47cc32f2a4616dc2e286c7026638146218d0d11f212e43768e970ec21dbc33e8f0091f300ac6868d2100a600fc8ff8863102e011478384b51e5a082c47c81629a1b00fc6c64c43808a00fc1eb832f02660a1c702802b0f721ec41e991ff10b6218c90f8817118a34442fd93e507fe0ff46868d2100a601ec03e825703120dbc1b881630542082c06f86330f22310c62287d12a6f199c96653e580560a5c1624d11807e47fc43188c5102e216c90f81331c0a00ac1ff8d0d1a223484723c05300f9348668a84b91a5d3446022802b03120dbc0b182a50416014c69084b51a2934367028e8d097239d2414ce05062600ac13c85f7007e391ca9181330d8e17142db832f051e216c431886110ba487c42c88c512821fe49f28d0d1a22014c152882905453436022802b0bee184c3dc87b107fe0ff4971861b0cbe542435281a502c6082c3c886751a19344668a8d2f1a2212e437753e59aca360c6a7929b89723bae39286ee9c8f38147238dab1dd612e46e34eeb807e4f941474e47807e0a3c43188c5253600fc1478863118a38147238d6509760ffa723ceeb29da391a775c03f051e54dc4318837005617dc1ea83d7024612ec0a881d91dd60cacaa9c011003e554608a80d09dd71b1c775554faa0e3cfa775c02b04f2216c4758859094e18ec32285091e7e) (q (ReplayFast.packedGroup 6 0x144428792d499771ef43d787331b7e046c78f8cbb1c571c9473e4e1d8b16163470e93431d6d33062c5858d1c564d0c7664cbb9e3e00e42eb85870b1212fcaa388c3128232ec66085410de53cf607c86a5092d36fe01c8f311ad23be4364811b0baa3b6c04c8f3d097211642c585890b1a325464b8c910802128421c8dbf11793cf613b827d1bea3cde1988e5a9d7b162c2c685f70bea38849a18ebc9b7f48d421f87f310b201342028dbe9dc7161c2c485491dc53c9632686769e231f5c9c24effa6fa1ab2771c5551945397e2ec82909c83142c60c4dbf8bde4af475e4d7b8d8219da494c5890b1a4aca478c72912c224a2477d50500f522a602e85ff08152006364953b24ad1b462c58589095a4bec00c85bf2579114e36588390bc2248409086f10dde093c0dc86d1063e0c742a7851d075205ac483890d112a22a4427949f00ae4fea08dc11b03123c4208dc4531dc6046c31c845710023c946bd8eff0a1612d44778f3d0d92129c00480050882498496848ef88ae18e447788f111ae230c220800325a135ee4008f250236114c77184570b1616241f992bb1cbe35a46df803d098204846c492d09003046c32d87b70f5e161c2c485710ae655542c485870ae615c408d85dd08a63b8c31c865b013200e4a0b414b9002230a08dc58b0b12052c77f83f3257635a425692fb1cbe36fc08d86c71e7a35ec79284c30bc24c5a6bdc5870b1213142b885730ec207642f086f1269a24820a5c14b1af6161c2c48f3d0d92390479285710ae61d840ec820b0bc212e46df803d2a76054a720cf3d08a63b8c28584b708a63b8c2c48455192d052e79b8f3d02963c947d88e40a53f11642004fb19ad23bfc36484531dc63c442c3858908b200e42f084b90802230c4a086f10ec2557a720c0b712bb161c11b823f0b1215cc94f82108297052c01a895d1b7d052e79e814b12bb114c79e8d691dfe12dc77187b71c81052e6df84c303c2114c771845d12ba496472f88c72a9e20e477f8123029512ce2c585890b1a1134225801f0b8a12ca229c58b0b123ec477f858d29f6114c00f84ac9b13362446354fb9f623bfc2e292fa9f6316242c68fb1256635ea7d8d3e71e6e3ec479294fb1e7a1db425b8bf6a9f74f9ca9c8fb19e223ec46df93e70b0e1624aae95610f6e1ebc3c754178ec23cdc0ec94fb282d55862c385892abf05742ba555d841a15caaadc5890b1a02cc32b84529f633ec49f38f369f63556c01a812309763ec44b8555b83c23c940ec84cd8b0e16242b944cb8ec215d2237c4cd099611bc23692d4aab3161c2c48570aaaf0f143c754fba9f63cdaaaacd7b041e1e3aa7dd4fb08ae3b8aaa7c58b0b125052aa3c463080154ee9a686f0aa731edc3d7878c9e231ebc3de87351e2154d61b28367064a0abc2e74f118b0e162c2838f10a81b0394a06553384aa548ea4e93689f633ec40a5550784160352a7dc5890b1a53eaa82c81f102553ee95993e71af6119479b54cd8fae4d9ca4ed37d0d5d4fce40f87faa71f4e3c45a521ba7e61dda6aecd5d1add35a62c58589286135763d787bd1aba00cc01e8cf11a720694a4e4d5d9af6175c6a98d6907fe22fc3fc8d5d243535a63d787bd1ad2527639a92fc9ad3527469c858b0b12055c6c384ad097235a2a4ec4c51b0d50c609a84ac99f31b2c09083ff117a231c461888b107233e2a0ac3f3257535763928d869a8b35749a18d44a7cf16242c6930b8c96112a94fc5870b121e2c2b8521b8bae162c2c694e51aba4d0c90d8d44a4f71f343be50fb8fc215bca594f2d8ac602fc12887cb07564f9ca184b7396e615045b54f078ebe07541cf4cd78bba335a368c6d10e8a0c7a780c57f0aa61ba42ca931f0e553bee1dd92f49def1f9439d4ec3a89a186a756c05d05453a5e04c845d2a8d39d6410927a9c83126429d8e409cdb077c92b4e4f8ea614c2720c5310a16117464b4e1b8c9a19e26ffc6c10cf137c6325844e9bcb195c2284ddfa81247fa6edc571039615ea6ebc1cb0a71374e2fb80530545363604c86391b1936de3aa878e9b5717dca384d9d8bea18726c8c59b23e9363622f843e91eb386c47a4d899072053a6b2c46507f934ee3d987ab0f1d34d605880b3073d344638a949c8d1b04b418f868d23fd343629092fe99f3250418f892107521bc2636c3d507a65412346c88b10b50cf619e82a118da34d434684c51b051a366c1809d1a9604842f2803f0d961a348ff4c35868630d2637d3b7100e22ba636cc2918da31bc6db8cdd841e30fa637c4bf1b8d31b626084c5187e083c7964c4384a650c261fc11501a91a361ea83d310c6218441b894102a21a343784c3b8d7a49c261ac3d7173d30a62f28d0c983304b460c4c1d8bca0a2a60cc6d3094d2d3e22b86390cdd0cf604e833c956f002418f496790c62314200495b9172259a4accc6d18de150c5a74891863e224442b489f8faa1cac4b388b907cd20a63ea83e68cbf0eac5de42a1813a0a846eb437388c24b4204dd3530de1015e13c809b00ae002a150cd3b0cbe0dcc15083d507a620a46c484c1188520a61ea83d304120f1a1b9cdd300560d0c1ea83d71bb253b46e7837b172d0a8619b876106e637941e282a11ba600ac1a18dff0676178436586ed008a04d44ad8163113e06241bb4373897237fa150cdd300560d0c4148ab7008a25646fc85dd1ba6) (ReplayFast.packedGroup 6 0x119401c85d307fa18ec04b84650072030a2d8c5d30b62392a3b5d44d25c516c66b48e3b0b0e162425c89711186250437587610ede15d41068e308afb046c2e9955b0afa16c471f8d691c7612d44b888c3117e25043fc893d0d921daa49ec11b127a4b8a3b5c76d0dd516c608d8d690ed624f42e98f310b623c2436983311cd524f608d85f70bea33022d8c465007218ec13d85b110b225ac40f88bd29f215844b8476b8c7609ec2e988471d7a3be425c86c9264a25c22bec11b2ab610c42be871b9c961c94717457d927a3cc431d809708ca00e42e985870afa16242c6928b0e360ff43b587650dee22f446388c1245a208c94294f3059a53e4681866d079a153c2ad80df0d4e32d49f8940e927b119401c8d69108e3be4364871a908f12fcaa4928912e11c6e31d827b0ba60ff445e88c110b24a1430a866c88df046c23785d51e8511be08d804f1b8a04ac6fe8d691e0a556c72288470b1216342258637007211bc45e83ff09723d0a237c27b10b21b4c1988e628257013c08d812b08de3714423871b1ad23c12423c58b0b1a17dc2fa88468e3716242c682770bb224f438d8637089524f601b95268e3721643648f428943014c408446f88de00dc08d85d908ca47fc31d85870b1a218c42f8821250a340c79e866c88df013c095955b1c8a046c2ec82770b121634259844d089638ec00b86370b7a4af471a85f508de216c42c86c91c9511be01b895c82574f9c02740c38b0e16245b4404f809e1624061858709421c6c095846f08be00e404c86390236174c5fe87610cde24f441080c703b215ca5fed559009d25762e991fe88df00e438d8de31ad23b4408d85d31dde1b2408d87af0b161ef42c48e730e6a1c948ff8bfd29b104ae095895d009e030c250871b0c7202646b484650072046c2e985870b122da42374cbb83b2132a095c04f0186128401c871b023604ac08d804f0186128438d845f0c72026401c85d30b0e162495b8b69a516231c3b08823018e07642ba412b8ba604ac23292b7118e22fc40c87f925c61c6476b92fd056a06247238e1492bb0af468948479d8e4d0c713471b9d1635a4782811b0f5e161c3de85891e861cd42ea86c90e4a211c6fe8e5f10c2250437687610e35211e3db87af0b0e1624199878f0e3715d40ae92fd1e31143637e89268943046c01c85d701861c6c250811b12ba22f4286845902563bbc6f18e550d9617ac13e86c11c3e2162286c04f01861c6c4ae88c71046128429d87b70f5e161c11b823f0b121434199839d17b22f5c5d683ed16d22efc423933c8a1b35a42864cb39e121c9473b4b69818e53e404980991c72193416f495d9ad211ba38dcd69006e046c2ec927d08dd18f6322885888df0ffc2378ed109723bba287c5f70bea37349a18ddc8943553c25083310a1b380c6f48de3097211645e944a18236176401b91ff10c2250443188c52a9e11bc7688e731dde1b2494d446f88b20ff221cc2610fb60f9c932933c8187013c6d480390236175c22c83fd11824a144638823013202dc2c385890b1a15cc2b8895d03b21d846e280c30c723cf4334405ba7e211d2027c11b009e36a46e48dbb016e08dc11f821300b637246dd84bf08ba162464b405b887e12fc2ea80392a8e230c4a088bd246633642c5857d0b12142c2878daf07e64aec6ca827d0d96535438d872110b218f421c892b120211bc26784d300b6102a237c5870b161634659854316d110fe2c5858d0bee17d46c793431b49049e7158f1e809f36fc08d8cbb1ad2175c01c8463024e013c7688eef096a1b2420088bd0256216413b827d1bc60cc472a412b8b1616342fb85f51c2a4d0c755404f88c600e408d85d71ad2162c2be858d013212846718f0908de12fc4b7804f117a231c45f9233243e48d440c88230ff2110421f81dd0a1e04ac75893431c3217dc0298dab0546530430e861b0dfa1a240b587210a2104ae2fa805508da04aa250c463007212d474b9261080111be6b484a0824f36fc65d811b1ad216ac0938ed11e1218f4320846f094310ac68c446f88c600e42eb84bf080222fc3fc88c7103222f49198d6919c615f420e8eb100aa04ae206861d00fa1c6c390951d2955013e2eb804f1c81049e2d78dbf1976118c01c811b0bae15f425a8401117a231c91988eb104611bc6708eef19b6344c25084a70012001c093812b0a1a1a2c0ee874b1c8303eca95474ba8be11ca0eec4630072077407e80c28a1b49cc72644a199c2118c01c85d7096a100445f87f9117a487c91985ab0b1615f42c6874b0a1a12849398eab268638540298dab0546530430e952b0c361bf4344816b0e4203ec07e92d48943338423184b50afa12847204e4d883a3aaa720c58719311286345874b08c600e42eb84b50802230c4a085af0a821bac38d8721124e24ac48b84a10442166266dc42b197512864738472880b128420287f288df36fc23180390236175c25a8401117a23ac720846f1cd60cc470188c710ca397a237cdbf096a118c01c811b08de175ca92840091df03849f1446f997610ac6df84b508c600e408d85d7080222f447588bf0ff216ac30e811b0e421c9438d85af1c8223bc66d846f19f923be1988e4c88df18f42be86411256240448f850b08ba02642c385890b1a128c253800702e204ac26a88ef0b3211bc65a48ef83ba03f447780c28a23))) (q (ReplayFast.packedGroup 6 0x42727a1c7c91e7b1bf40b592d49e6f1f4c78cc25b0b312c2e0068b0a9e13115c95b4f0590de233c4694f0188be11ca777cbf506e22f0a56fc36d15bd3bae3d687bb0c561cd2766c2591d993b8e3338bce9daf09847664ed1841e035245dd33d24ca22ea766c7db273622ea763d2eb00f53b0e39291ee9d7b1d349864eb1854e0d9a755c2a7277d3a9640f886a9d4700cc03d8e9ba5724ada74bc1c907393a4e22b8ff69d23119422b8fc89d1711648004e77814e034a739cbdf1ce32eb4736c3a7177d39ae8e984592059398e02080d29cbf09941084e5588f24a32728cec307f939360908b649c97257c3954e4595222a7c1d48ab280f300c403c4801897a200270bc5df1c2d1a36369868c80c3096c0304e418bba4a2a71fc5d51dd52dce29e8b729c771f247804e398bba500271ac259285138962eb8e249c630954a564d3984ba4f22300c6011a7126ee12a89ba996f097c65b4e2f80724a7a715c5d726b5389e01a8e6c9c4300e4aa34b4f8bba2d3a4c1c3c11305387e1e8950e9c3b09b40d34e1981ca504270ac1c127b9384612e93fe9c17097c9874dfd8a924e024c2c549130916562bf85949b5317946d44d01830234026f1c55f1dc537761d494b49ba30efca434dcd84a64eda6e4c2692879371613793ee91771f6c45d457d828215f26dfc7e3246d36be2c492109b5300fc1fe4d9f8bae4ada6cdc0970c760b326cac52108a1364e29e933c9b1f1c54a334d878c02180c3e24d5d8dfa0d52089c01f0022044c10280d09aa7072c29a4d45847208c41094d398c8e179c2e74d0f80d2092a680c2ad06cd11c6070847099c70994074824a99c312fc2629096854717dc1514079a98601e266dc2590331336614083ef0c1e03624ddc54326d126e64dc89bb0b9d3356129825d04b22a12667c46108ae4612663c49b0a92422265ec657016615b422846998d32173a65bc0df28e64d9a65ac0e10d0e11d2659c2730fde169a656c0b10a521142643c0a705bd317e3d687b50f19316e3aa832107760e7411c836097fb14fc9b34b7d84ce0fb25b9c97b2866164a5b4c25503d52c8e1b6836b16452d96365831c9303048ca73495d96e62db24acc02f2a61254e01d91fe887f17d42fb843f1c3924f604881ae8a1f162c2c68e1926863ac221fc5f70bea254c21f895d127a553c2d485ef0c2633045b2812b0a1e2564018818923fe218c4308817128226045be84b91d612d963d787bd0c261cd421f85870b1605049818506887f24f4aa785f70bea254c2d485ad084a3ac45b4843f16ca12ec660872526a92df62d485ad1dd52d965b2803b0a1d2da60d2895896cb17dc2fa8425056e384249ec93d12b20244981493d848a1ef41b285f70bea16a42d685ef0c2605042be8d690a1e25640c481a512ba00c48ff885b10c6222c40b89811ca23ac4096831f0bee17d42f78613028215f42878189034a257401889811c22013c49e807d0102013407c82b305de38d41bd8e93041203524c0d2bd009a01f24aec58b0b1a343c9a18d0092b3184c3d785870b161ef439a850692a7162c2c68e712686382a49ec58b0b1a3512494d21f101d143e2c5858d0a1d1c6e05382dc8ddb2064468463d8062014ca6246198b0e163436084b6860f0c1c06944b7822a125a095c11b0afa12dc09587af0f7a1cd46e48d9b0e4a161c2c4858d256636a430c863d041e15ca31ecdc51b921edc3d785890b1a367c3c7876f196e333c2198cac8c3337246cd8725008e161c2c48619041e0ce4aa78daf0d9215c42ea843f0ec21bb44a987f925c518663db87af0b0e08dc11f85890aee035c3c580a71b3e0fb41cf93128afb04ac25b84cd8416133225bc04f1ab911be13d85d32a2904ae3db87af02561e34237812b096e0ccc2be8f431e621dcc752457d8afa1db43b883331d4515f6795876f06663a6a25bc46f009e046c3d787bd0e6a12dc7988e830e4a0ad474182450f7a0d9c7108c5f06863cda25bc3330f5e1ef439a811b0b0e15f430c8d690c7a12dc6598cd50a7a331a25bc50b023612dc4948eee896f1c9425b8cc68c7b39dc494850b1ce5186611b87af07da16246678c871ad232cc30c8e91096e32f230cc2450f7a16241b68c5b056a0d9a2bec587046e08fc2c48d871aa6085c3928cd5199e150c5be446f9b7604ac6e28dc90eda1edc3d7878d02361ef4237857d0a7a366c39a8725198d15f66e4811b0f5e1ef42c48d9b0e6a1c94667446f9b92046c3d785870f7a366c39a872519a904ae02786190b1234e46a08da9008e36ec08d843f0bd61ebc3de8dc90baa04ac1968d951b361cd413e86cb0e4a11bc1e2867b0afa19f2237c7250baa10fc2c380d726222d9405392071b2618f44a8412b809e18646e48d39008e36ec3db8237047e08546cf80d7014e364c1cf846f0256365230cc7af06661edc3c885b18d8219ea2bec6a50c6e515c30c446f9b92046c3db87af046e08fc3de832d042a367c1cf8d9b07da2602095c7b70f5e161c11b823f0b120e8c3b8837b042a1e444ac40c3825a1b4c448404f809e4f9c027811b08de04ac2be955b0186364a2bec12b009e556c6c9846f1b76211c6e4412b88de04ac027955b023615f46e885b11bea211c70145b1aab6030c6e8457d823611bc027857d1ad2556c2d8871b018638ea38dd55b0d92030c72545b1aab6030c38d85b08187) (q (ReplayFast.packedGroup 6 0x530caf587d507c92c8e5918c5d06e22c02b01c2950cf158063ec83e698af1bec62b4aff88b254024d6c36d06e22bfa449c9ad06e2224aaffc6fd06a557f69ec937da6fa1aaa0cbc259032d57ee0998162abf3093ca1a55f7861a0c0c3238679090e56e29cdd39b24c557d6af78b36abe717dca0555f1874a2ee2af7c3a5176d54d6ac19534a46f1a4c91b92f4a6631f54998837107c557aea6195eb2bde3bec9899397274a3342af7cba715e557b63ec86acabd70f9c3ec8c0ea663247c425936916064cc456b55e987de10baa61d5c104b2094c56b4b4d8e8a06dca61877895b32d341b58ad8a4a7329c92993f898bb2c8c62e55e791c25322af2c53b25cd578e3d685a70ad2577aaf0c239048202d490955df8c9e11e422555dd84be57728e5c6e90aa64daa809d01308c6472a9d7c7cf074e38549d794ceabbb02fc2ac938aabb7017415246b18ac21ac28a3d15108ae451a646c7d5191952662a2927c95270e9c1d58a9292b7256ca4c55d989ee06aa6c8cd9123dd2a5612c824f1529131e2a884c6ab5709842cc53eb92ae1dd29abc7c30f8256ac9ab82b28cd74fac33555d781fe4da2aeac20304e94a5e27d9296aba704fc25855a38ad21e32560c1792b552aee0ae8c66956b050419d4a8f8642568c1ce440f80ba103a544ca8f15120dc41b78ab4951f2b04547836b157507b642581ec95731bec55c55d1882a01c2ae7c23106cd2b46569836d15a12da60db8b68935b224c1b689ac991b1f2464654478ab6511aae6d17b08ca3fc2ae5c5c30b921a8a09ac13502c5460e7fd845923055726303841aab8f199c9b64c898fa61f5464455c581d201c2ae1c055102156ae03595aaab83098412a825b15a5529668094a4ab7f38e4a8d55b98b6656e2adec01b002e0034156921500e143de2fb90f6ab772c241278b58a5bf4b7c303842eab7316d43514c578dfa315a635c1b9036e31aaadbc5630a9e328aadac5dd1d45562e2e0958aab571f0c3da87c10f5a56aaad9c0a50146092aad8c00d001e03da328c65105b956be057824aab5b4df49ec546589f65192ad5d2f9056556569099595005156a619683a0ab4f1becac055a582e64e2277dc3211df6568e11c8364ab43003400b80d6ab3f0114acec0d72b37007c0b14e9786de3a5aaccc7c90aae4da275ec57f1d7a26ea9c4c543037247e2718c55b271238c2acbc65105b54f4648088b69d2f1f241278147145b1ba492449af849e4f424afc3b906523a5a44bc1472655224e4d7836f1459130e6ae88971126247c420895f0b2a0664261872aab2b055c0d355939e0e15caac8c0df170d55ee2df85c50d4549f62c28e150e9a55ea1f1c24f24fa0f8a4b1c14704b20eac2b0896324fb22cc45b883d109649f2924c16b0dfa49223fec7fd295550ee194943aab1f2f0c1d38bb0a46f074416e4843a46e210aac6c41d09e1562e2e386a2ab13096c71d488f902e223aac3c6470ced56160e483b906420e72ac1c281050a0d8a93ed27d0331555e3da87ad2aad5606a688745075255fe4b68776aafb160c6fe87432af7241449655799bba0ea40db88a28d3b191c33c46998d3a1a62abbc329073955d659c83ab182155ce3e486e90e5555c62aa81470b264d840cb4e8b9d164622ab7c0150046035aab6c36b175155ae8b884651fd9558e153956293fb0fcc1f789fd1a22278aab4c04502c5559e3d687bb0c6a5596282873aaac70c941b144e987e60fbc2744ba79d722e9a507c28507e61b742e749a98c6a1cea4d3c9a71352173a506ca0d141e173a503ca05140e173aab0c1f901ad557e1928364aab715bc3c8536384b6051c9b1931caab31d340e0851caaab15649b455478cce47baa9cc1cb096154163e69504aa630e9c3a295278dd21ddaa8ac0f70495543e12a8a94aa0b155c2c854fb8aa2154c5ef4b6996d2164aa73c3bd0f1d05fe277817f09d1536605582dca9ab4bc429c54219c2a508470c548784b605aca4354c3909a07a28c2c16d2309511ea2394ce9d9b0dc476654c187562cda9dac56d27694fce9f980c6a493492439554b58fa61662a56c01f003203daa43d3630b25519e1909268a4f7511c93d545f82e6134a399c7ad0f761ccaa2bcc0b06de2e8a994d32926d12da69548b688ddb0154a7586ed00f5513637d8bf8a87b1eb43dd8734a8533c1475654178f9a154c9b4473389fe1ccaa08c36d181d503e2ad83ab117550062798d8e82ff05fc25853fb86423bea1b4c3211df608e41b447f782d635722f4c5e90fed4fc629b8531039e4bc29ccc7d327314fbe37d84d4a733096c9cc53e38fae16629eec16b03314f663eb8590a79315a429b5399a732527a9dbc18305654e062fa940aa6ab48ec0c3534d8dfa0dbc396531197ee155c5e95209a4123fcc22b8fe8a61f1dcc3b79178a61b1d8c4934fa19f663e8422f8f52a6072e0c1b88adc881f17fc20752fb88ae4b42975c1d5039a12c2402c0312a36015440252bd830a0d9a95dc031006e3d5295cc36b174903fe90c80fe9d5b17fc756529fa39e1164815529b9252374a73ad1eb08ca407a10ec0371cea340a0f7c38b067507b60f6821d03dd4a2e3da87ad0f1d49f611281e8a46f22546ae5211898a388a903c5390ae9461612c93d8a19b3f4c22c90cca12f07541d05001a57202027fbc0531d451fee37e8e3a8387070c3fd4fb199c2) (ReplayFast.packedGroup 6 0x1b24251569d815200a22b2c76d0ac95a6e2c285810c7210ea714c5850b0638a2b4cc09908795a5e91994eaad2b0154204569384124e3204fd22d013e0b3c0dd87f2ad231b4c18e568f805a01eab46c8d129532194a8d524d8bee014c45e94a9243e51c2040c4fd010113569f1943709a9210e072924c823b047c08e812110855a2e1eb870b0f8937960598de4ad130f143ca56878e121cd2b42c0130042034a7dacfb5056551be1c9946ea9b7178ca6d48a3836e228c9fc56838db21b543e2470d8e1a1f1436c84f0a1a712e4869568188c6367a4adc25d0faa256c1f3567f8e86151c3ba537782b205840784e7d81ca4dda73dce7d1cf6092a9cdc7db273559f63ec939aacf71c1c38285ceacf31fa4b2953498fca4d243828734a74309749d05677a2ca12e48b956758df61cb2b39c62f1ded4e869d08104a7df05b437d87d507ce22cc41e88fd12c2336ca5584bd0e554e0e0b693ee8c534e0cb0046238c4618a2b38c7e30e69070e3eb941a812b02540e146298c520362b37c7dd0f19498e3e8941b123624744b089490e521e8c3574e1f86e2498a28ac68f07a2160445988b7115e23f470f89270a2a134ab36c2651cbe1e2c10944ef80421142040c70909dd01fe040800100fd54ee2f089210d9654eab35c3b9291159a630587c4a3c712d425f91e2accf0a0417f5665a5ca0bfab31c3c50431598634794d0a78709741f2524d8d1e53249e182ec829300ec8ff924d0291597e16181a6acbb1a1cb1549818d0e2602b2dc0e1278921fe2d9887eacb3151c374931aacaf194c22556558c9219dab29c3bf16f959461e08876ac9f0ae40d3539b84c24e6ab26d40d29924f0e473888693031f649e183e082a7179425d8980829b054c002814caa671f5ca99564b844e11cab24cddb1cbe15ea5abc5550a7a2d5ab23c4c51851547e017951e843f14f410f561b8bca586ab0ac20b2c2932363e98c8ca4931d549244a9584ae2a52644c7d119114f263a993c8aabf1c3caaf55638e1e558a3fbc36f0fed50ee3af943aa7af1a3c9eb495f8eb2257a9dac75327694af638a92bc9cab193c72a5479877a51e2288c5810a211d2e2c2874a912309f444847ff82d61ffa96fd5e925bd572eae593e28cd31e2c19f43f98cd24a241fc501da03a11648e04cff806e33fab22c52503ad590e5388a77093629a2b20cbbf2c1a2cb2b1fd501217d363e2088d8eac7b4bfc2b68134ac771594488c911118158e62a6855919715866058852d03ad4d4e8f184bb213940d681a9619207d40d625c84c520691bce2f0803d098a4d4c3794eff8fae3bfc9ec537f8fae4dfc356563781ca47e24a7c94f2c0158d61908692ac671f641f156318c7218ec88743e3828e0f8ab17c4651c8158b6303847d0d4557d6afa8bc8ac57253c9d25629ab721a72b13cbc308722fc24a7c94f2bd9544e0509512ac4b57c45e5562397862cc41d28bb0a68f4d1c6f84fa9897e12d47d4562184e2587e1e092f2a1c71784871505ba0ca12e482d5317824612ec98b561d867e57ec19b561b8bba175c87052ab80664aaa8b5c4c5097645aa96dc05d04f2028496d4f5dac363d7425c8f5eac37131425d8fa8ac3312ec86a56178d961bc2b0ac0450269584e36486f080f3014c03c4c43874a310a17ec2fd0ca158462ef8810ac1740dc0c990b4abef484c0d75001a56e00cc80055efa3de12e48eb4fd980aa014c7ec55d3807a131495555bb8dba574a67fc09719fd562e2ef91feaa4b00cca928d9e818709ec1bd80c2aaaf0db421c54c3852a17b2a34d4c32b754e3e5d38ae28f8357dcaab830d061257dc3da87ad0d021eec3e0943d0e6e1e34309853b271e140cac58b2b17920954a3455cb8fae5272a91cbab16d309545b4538f8f5a1ed43c68681271e562c29d9522ab171eb43da878d0a761e3c1d18681264e2cdc5bc8c08aa4756ec5e49469979650be3eb9522a71f1ed43d6878d0f76166c39b4b798fb24e3c9d347c1abee1ed43d687c10f19225e21482c48f830c0c1868487112e124408a83092bee1a0429d960b0f822de45958bc904aa2f2c2c987d7122e4e144708b83177e2eac5e094c908be2da25bcc7b50f5a0e8c3c74b4ba8d253223e0c30d0606562cae5808b04d615cc29d960f2af61ed434095ef264e1f0411c817525e214e42188b3704a630249d288b711ce58423e0c53b01164c9c085826b061a1f0c3e087bb034e092c4be814102be06cc29494a51696094c60481e9285e4e925a5cb2d16f22d2c1b69208ac232f945c780e508e557be18683032b16572c2b9853b06124c4cb0981792c2257bc1d296150871584659b96110871584e045810b04d61f0c3e087bb034e092c4be815f0a525294b09960d074a4824b0ac36d172d584e59692092c230db4593560f89f64a72b05c7b50f5a0eec3c755eb8a86325a621c1b718854cc613f829300512b7e5d38adf15e549261dd839e98bb0dbc9244ad9abd62b6244bc30d06121244b0783a307760f1462e8bc907760e8c44b4c5d8f76530c62e88b7123e4cc4b0587db0b31582e5ec8b370abe2fc244bcae313062f0c5e68bab036e225a998c7bb18ba22dca61960b264e2cdc5778bf1028e4cc2b07d5f72515570612c83712c0156eeae095baac1b0e945d6560ba62658269938c0aac0f1f0c3e09605827212b2af8d5f1167157ae1b88ad098bb))))) (q (q (q (ReplayFast.packedGroup 6 0x17940058f151ad60cf402d8e9918da5a4c7858ed3183a12fc22a896680b7002c78a83d928fe38f402c8e570d9600fc2f2894b06f6216c430868d245a250477892d31da6192c6a08e092dc2489c78540599c0a3bc478d84b91851002e0058f1a80af06f45cb400b8bba00ac13c8ce707aa0f241ec800b09723bc47028e570d96015c6f5803f00b238f4a7794ed1da635ac31c845701324d949d5885b10c61d8c3b4923510b220846c685ff0bfa17ec06280e100b5016602b8deb007e002c2628db1097e3c2c25c8ef11c0a395c36585dd005609e467383c90c7647fc42d886310be222c42c8821250a17dc2fd8f0f053e2d94b508129070610146b5846529f201643374405848608d4b0a82c3035d0a7e0158243048e08d411e81bd868639ea02bc00b09723bc47028e57098a36c425f8f0b0cb600ac12187b9048e1ec411a823d06661e3c74c80571ad653b41058e3d06f639ec1a18b4480af002c2628db109723bc41998e990ede381472b85dd08ca015c76995211c7a36ec43994f480af002c2628db106663a6401c84650ede18e4720400b8bba0f541ec80571c7a53bc769863908ae53b46b5803912e2026445e88c7118648d441c8941088236340058db111d618e4015827919ce0f240ad8e571c0a3bc43648123094a584c289840510b21bbc0a786fb27061da42fd951c82b7222c13c86cb024221643f9829f16c9002e432802b04f2339c1e493651bd60cc472b86cb10b217fc2fb85fd0bf63acc78784271a36014c005812d037a1bbc37887c90ec61db40ad892a80af015cb71846508ae11846b58ed31e160a7602280a912a9015e31d85dd19ce00ac1e48db1106211944b88e2300ae37ac14e8e56906336c431d85dd19ce00ac1e48d6b067a02740238e570d96048402b925908ae118447c8ed31de23064418892103b24e3260cc279111623ac42c9691063e3064a7085ff0bfa0e0c9e088fb2799015e09086cb007a09e445e88c71186222c42c883900ae25045b2831f0bf624840a786ef0de206dc1c1824f1e8523e636580470c761774015827908ae11847698f0b0152148422684771d6617fc42c883111f22482b71ce231bd60a7472b86cb0bba5b8c20080332dcb0af468d56e38c7617740158279117a21642fb82bf1e1d0a7631d85dd005609e41988e05013a36c47788039012e25c409186c9117a1fcc9168859053a366ab70c4b9097e3bc42908f0aa827162ca0946d78dae0caaa9bc7cb2a6d147e2db8674844310cc3a681c11c2a147c484822111ca11ca1c6c4e70835041e1c6832a820304041108106adbf0f3c0b5884e8dcf1b9c3318774adbb08e41ce56db8a7e10cc28fd3692866147ab6cc41d090156963e995a4aaef1d64abb56d78bae54aa9bed37d26cd5b569498e18ada7072c9da856d042a5a9410b55af85b202acad756d18d1245ae3eb949d0385416e25d9062948b45ac82d4a43ab7634424d9ca45148600a24d8c9b3136200a2b67c49b2955510e12c9442ad9b3cac092502da0561c9481656cb8e4a402ab64c64b08a1599e312862b0b9d4d569aa824aaa2f2f7c1d38baca71f56ec19b4adf95be4e3aa78c5dd0bae17848fb50e38bae438a060c03723fe53c406054cba2ca12ec82e4f31a926303a795c5c70b7219d24a2c3a312893be65df8bdd06e22b9276dc2832ccd215e38583648d9b0c8c1b0431da84e0842172c091035904962cd901280b300dc144885b245a366c172863b0bbe217c942888b243e219413c821d252209443e58125054a01643668856824b16b42fe831d1256049411646cd8d9a4b52753c27900a6064ca654e8386d62bc272dcb9b177e0db45ee4adf87b62b7a6fac25904ba2a326ddc63b0cdd35d65af8c9f0ab6326225bc0a9250d10fe2fb83430c3a24bc90f888b054a001c18e412b9b7610fc6fa84b7025600f408d85d707fe230c4a08f311cb638fc7414d2584f6025c3f944b7887e0afc6fa443f9aea179425b843f1d4e16242c692b31db61aec22b8f2a887f12dc3528ef91a4a179408d843f2a2e546a25bcd750b0e163425b4ef98bca00fc6ba842d023610fc8ff885d0ff2186c35285870b1a043c24b4d759aea00dc2f291ff10c623146dd8e2f2d923b6a6ddcf31098a12e477c8dbaad9325c49f38f2aad8f115ca8056c5814e4a1a77ccd691df149ee25c8e2f26a2584a33bc5e70d7a19da72dc6cb0d92396caa78ef8a2771f3493d5053a276415425c9052a277131425d913aa8131764a8d94091b394dae2ad825526d549960e192652c0109a60e582690ad60852b61c54712f5508e06f9422a5eb0edc97a48fb920a23ea9c5c25527155b062b49244ad6b074cb5a569d80825a72a2dd45b0eed5afe4b09572ad7707549e984af2d755af60ea96bb8ebe0e72b5cc26d07d95ade0fa8162ad6b073c01456b38fba1cda277c4ef0b9d5ac63a98538a7a707549e9475b87820fb23abc7570eb6173a9b9c5e126e55abe009802502c5566e007959aad5b0c3406a40038b0a160400156ab897e3c32b4cc0392d3249841fe56a98662369a212cd5b19de10946b644438b0a1604050864508855a9e00c8162ad270114b4956a581520114069443d8152034a001c8cd2466235c45e843d00060ff2b4cc5850b025a62b51c20b278d5a86365831aad3f12fc2b2c5810afe15929b9c4b907fe4dcc251c5810b06) (q (ReplayFast.packedGroup 6 0x1f6c3e78a7e81d703ac24057258fb21abab91c6870d125c8652e949b1445286607080df14315c7e2448674abd30244af4571d8b9616e42e385c1140d384e70993c2a8c702fc65b53158d12297a843c23f0f89142e28584c1262941f64328c1c8a170fc41f9907d210e423c28584b528c55c663858362a18f527415e90c6a8c70fc41f98a651c9e518c93d853114d608bc3d485a72a7d03fe12f80ff0b255c3e1f8970ea92b3cac80ed71729294036806901cae271f349c4552d80460054a9650c7a18e527401183f1183a218c4628da9250e5c5cb899494ae2f115cb8b50c787e2431ca4e802313e64a1cb8c571b806255162ef9544ae3311647e6500d88aa118c806571788ca4032b8ac63908ae19b2b6ec32106c60d843d996dcae271b04b845711a49a367a784c5dd1e115c3e811970d88b2471ab85c6890d0e286650c949b148d5bc62ee866d25124ada74dce9b00f95b963d987a90e6d52761f7842f0c261b0c50585cb0b72008c2e385c1002a0fc433c89f3293a526cb4889f70fb21a1c357894d123e20b447395ab140e1244069898f292a0974070810308be4ecaa4ec9f30b72171c33c8a0b0b9617041f889df0d125b942488115140e404c3eb853b29395b964ef89f30b72171c33c8a0b0b96008c2e0801507e2034c4c79013292a5b44b788a07142a120c2b796e5138d576e2ff95daae1316e42e38678ae0f0fcc99bd337212a12ec8ec570582ba06b2b81ca3d1a2229ca540c53b0ab615045405701879e0f4450b56ff861627b2b7ec30913d95bee01185c72df30b74a0e56b187e20fccb5856f784be040ab7ac6310e6951ce12f947326d15bbe0ae82108ef314ec3bc543382f65bba6fec55b04aa1f346fe943326d156c63608f2a8a9f153cad889d8ade715a472756f18cce27caaf4c6352bd15bbe1f783f309ee13aab76c3f107e606e40db8a01286b4f4c4f4485184a2297451f89bd14ce161407083cd036e5bb44289434addb0fbc1f9816b02da5bae51c8d1114dd5ba652596df2dcf344451756e58ad216e42e383f10cf227dc50089f3086602fc092900cadc7166c81056e18866295a4cdc9931a22266ab5cc22f07d95a863e98590ad2713fc659549da93a1642540c98b24f6267253ed69314fa1f5c54056938fa21f4c53d5691860227b2ad8ca7f0a8629e2727c3f107e6393a71ec7451c7955fe3438f108a9f55fc2a7855b14e955fe4eb854113a954fea9f85610ab6299aa9fc9d10aa6275a274c4f90e1213a2a90c321066d54762b5927aaa2b038422c846527664a4ca5155098fe653d60b8849f09a553be1f783f302f613ec27554e184be0414a6dd217123a070aa67c70909ea13a2a5ac3a9299d526e35083ef07e203d424053cd847208c410a53ab87e647529b6c3ef07e21a5424051d5a3aa12e48f4531587e6475425d908e8fd71254011801501a61faa93dc1cb28c51fae3f594b307e227cc3608124a44f15742a28a78a1b31ed424050cda02e424c3608e6ea1270fc48098a489cdf16e42e383f11cde292280bc115004600540694f0f87de0fc406f80e11e1d3d0e29f8a4894c70fbc1f9816b02da298a3cbc0f50f2d3c6e131815d0429215e19088569e2b178493d4a63946634445314f0f94ae1e5c50e4f0b8e8637f43e486e9120655fa778c1c502b20852769c6d909553b0e333937e83df07bc19f4e919d224332759c3a7239514ae3e2852b0ed13a9e3c2877f0f8915de2bb90129d3311fcad84e6f8cf2404a72bcf3308ca35da5b5c53f0ab215445b54e3d8ab609549b64e2f8c8e19243e24e2182d60dbca4d4e05ab6654526f5c7a90dbd36de86c872521b936c676191ea9b430f6407680b1049536363f18db69ad7424c26291ee9a37405c25c902299cf182c384841a990f026406240e781d6039c2274c6d807230e62eb85f71ca130d60c2841a9833437484a833323312ade1bd8ab7059d13b60bd870909fa13b2602c64d190d2d1612f94b491ff1bec0b6868701c211cc47f84d2887f1b2c21f414da62a05323b5c76b1b3d2b4629095ba92cf54fca79495584da21c247cc1390a4258142fd84db0b8a23e249ec60f24d20aca47cccad049520c6329852708a11efe059865705b91da6b4184b08d1b02b423d844c8cef149cb2b45fd8a5207d42b944a791d6129a2fdc5210961144e28282e4894b09bc0bc893c884f1c2c9df44058aaa10e214fc16b1cde1fda123c251017e500a0f5c36b129d016e0db83a903d501663f496b880af02a43fa400b8056090c1238235047a002c78a805929fe38f402d8039012e015c6d8829f1cae048478d8e7b098a3a9cb72429f80ae36c402d80b700b2090c1ea82470f6208d411e83d70f7e0f4c702832d1e364cdc73d81ab0e6e3a641088c0503be3ae4568405780163c5402c94ff1c7a0ccc74c83311cae0dec015824307aa091c11a823d07ae015a02dc00b1e2a0164a7f8e3d0056090c1ea82470f6208d411e83d70f7e027472b805b1d320dec73d8737068630e415f950880b7027472b80590056090c1238235047a0ccc78d8db11cf6131461a40599bd6016478d805b066e3c6c01f85e500163c541ea83d323fe218c46281bd1e161e2c14f84c51b4236c214fc00b1e2a179478d80591cae00fc8ff8863118a06f4785878b0d96536c7178ed30c9619dca8441bd897e388202dcdeb007e) (ReplayFast.packedGroup 6 0xdbcac44907ae8a4c5450d47eb8e8a0984759474da92a082c2cd9706861f14ec93d92268443087c50a41ed83b2087c5068027002a0fcc4ca830f0af21d343a283a903da293452487eb2cb23c2c0b19433149507b63a683a90e8a087c0ec830f0af226545068023002a07b45328221120e035c1f89495201e1224b704907816e02fca4a8495133108863a683a9141a1f243a281b714ce0954a238e310cb602dc11041ed8f920fc41f986e9239a477c3bb8459097607b44ba474d843e07641878579132a0f345068023002a5b3452a8a790e9a241c53f87d313763af448b86811206385453080eb125a03443608220920f29ac9d58a7903b2009c00a83f3120e058c4e08147198e13cc539490794d614049d5430f920e0c3a4cac9950ac6157c535499594aa1584524490793e6076410f973891bf160cad3430f843e5d0439f830e90a3333c8c4845523391fae5068a5114aa292412a91ca861f087c0ec85b90046171c00a830f01a219f4110c21f03b215ec50683f12e060884849430f843e07642bd85b90b8e1fac187867d2ade27b4b81933921251fae10f81d90af628341f88f2b2ade5c0c7378221a026095452a83a92395087e3f58221043e393c29d96f30b9616e42e385c1061227b41d29327140d1fae10f83f31b5e271a110c21f07e636bc11089c68bd317a403e42218046087c00a96b103665bcc1e68a0d004e007411087eb14a226543e98255263a28644918851136236fca4c48518afe0fbc1f980612dd11fae10f8e4f0a765ac411d96f306f2283446f87eb0fa629f49b688508fd7087cb58822f0fd6587c4f64851933e02fc42848df843e5bcc50688df0faa5bfc53e48df9b7e27b43f5c3a5043e5ac40d996f3131e172c2dc85c70b8257745034221843e393c29d96b1047608e40d996f3079a28345338a4913323c3c3e982552bba02fc8fc95d7074a44b4531807313da050470e89b6843f087c50088df09221fac0e0874d0b020f3450683ef07e629244ca854904a228642478a53044222b4116897b02ca292c27984ea8fd7237c500874d043e0f343f08a0d149227342b790fb0fd61604013801d004600545298221260a13cc48089b12d9e292a46fca01043e241c4de88df0922120c4dc49bf8fa2091a4dcc023002a0764068854d07e6295c4cb973d017e52742cd89b90936406246fc9bd1402241c2a681d9043e0fc42198e151212237c4df84690cb65cda4dfc5b90b8e0fc405b90c70cf204924dec48f043d241e50089070a76151486649079402087c4de89072d2227f44e49421137d27f62b7848f139f16e401185c7002a0fc433c96ea937b27442b790cc920f28040e0874d043e26f42b790fb139e22e49848a0d0b9616e42e385c1120d273e10f90fb1402243470a897b1373120c2798a58920f120c24784f3120e126cb2195c1137126d612c9600920f0fc41f9851d2376241c21988fd14b252ac4da49bd9402087c4de8501218d26f6013801502c626f42cd90c6937b26f421989bf8906273a4dec3f107e646ec25d907e87c71f541b883e284431f441f783f32e1624ac37d86fd2dce292a10fca012e3a0884b7f89bd13f6283410f843906da27f24dec53d1e8526ae6df8506933b05ac4d7499b8936517a286c6870d12265ca4d8990844329f41e68a0d07de0fcc110892d14922944529970b149a265410f857f0a7a1d349b3850d149524b650683ef07e65b6cba1949b125a29a453d8a77144e268410f857f0382037c12f8a71168a34444918a3b2dbe53bc4df492dadb65d0ca4d8a7d079a28344ce85810e9a266cb258a6714465c8c4cf87a7125a151406f92171292241435693c112f6117c53790c7020613ec12b89bc933707043a68581293629f41e68a0d07de0fc429f85911246247c4cd892b0d021a242408a1d13225cf406d821f04be5274b968a1f2dbe13ec4d5499b8df61bf4b96880b133526765328a75144226742a8868904be32dc232937eadb711ac24b5499a67227b2110c4872e865b6ca4c82212e8b1a1c3478a26844329f4110572b87de0fcc37d86fd2e555b6e2c28a7d079a28341f783f314922944529970b149a087c29e874d149614349ec5499890e5d0c2c28a7d079a28341f783f32d2252645248a5114a65c2c526821f04c214f43a68a4b0b2a143668889170a1a28baa4cd691090e5d0c53e96db04432804a4c853f044152661e68a0d2c96526453356db8f421a1c53d8a7704c20704b6d574394fa0f345068a5714ba297c52d857f043e14f43a697310b221bf448f892b0d12286caab9690941b172c2dc85c70b822832ba0c3f107e614e46ed8530a46348c46ce573f84c214f40708cb5299a04142fa876aae7b10ac2dc80230b8e0fc433c928720395c0e1f8901314a103ae1f783f101d526ee3e989baa6c34d842ca56eb8fea404ab66c3ef07e61becb81559984b656623f6c7ed2ca5592e1f783f30df61bf4b7553b191ce22b4219964b276129b62c1858114d952561f896cd29295c8607080df2e415cee092901cae7316e42e383f10cfa5cdeab78125218d5cd61908338ae670ea4997573187de0fcc5188d1114b1266e1f783f31335277e12a9369124615fc4ef83d101be47e4b6f816d13f95cbe9399382ae071bf4b81572d87de0fcc50b8d11143d5cae5368d11146d4fae9f58918ae5315042ab8a4cae4f))) (q (ReplayFast.packedGroup 6 0x4f5ca648125abb621d496940eb891a03ac2458a3b0d021f045178a39147a14fc3338efe8047007410f82e90e16167400e83212e320a9c42b82390e163bec1f983f127a6049453c8a750046153c4ea83ab264d049600e870b1df60c84b8c82a710ae08e40b283f307e24f4c1f78d1114da09643698a7f00460d4c4eb40238046171c09246d3803a1c2c77d97272b5600741909719054e215c11c89231172008c2e382dd07320e8c9cb459d8fce13fc4d4450d852e0bb21a9c3cb037231ba174c21f04b20dac00e82e92936143407083531461143610f836b04b20ba428683031325143610f836b04b20ba400e835386420a9cb8c42e9803a0d4c385850d1df60ba2286c0db003a008c2e383ef07e2037c0708a1b10ae0c843a642e986a6036c36982e926da0c344c880e5132d0ba61a980db003a008c2e383ef07e2167437c89911342143442b832105d21d3611c84810f6a4ef237cc3530df2241c174849114450ba63e7801d044e0fcc1f893d301ca296cb988857064208e4b8c8a57052e151c24d93711212243444288b905d20f9416383a307311be600e870b07e60fc49e980eb09161a043da8a5114ea29ec4a28a8e8da700740118a291346039442b832114c208e437c97188b3b0d4c00e80230da6167451388570642039411c971914be1be607587b505fa0e82369c01d0e16036c1f783f113222a0499380e50746265c86c8a8e8b3b0d4c11383f307e24f4c2ce8a212e5a150499e891712064dc424d8a1c8b3b0394344801d0e160fcc1f893d32e523b0c9938a47074603ac3da8a8e86a7285c06f80e5132628c424680eb091628ec34087c1145e5c9c51c93850cce28f210fc3f307e24f4c00e969113da1fa41a984c3043e167443b83ed0a9e09c44e886f90da6263c113887701be5c8451487cd13bd1be600e87e907da08c442b46d3ad2227b41a9801d0fd2130c10f859d10ee27442e585b90b8e1704b808a3302d6281c1f983f127a61b4c53c938906161f5c54146d3ae2628022cec3b313d9130e1da8b7c843f0d4c4f683f307e24f4c0c48027002a058c1d98877043e15d426181470a17422425c931a8987009c0c4801502c60d4c1f983f127a627b41d988770aea142c00e87e907da09c4126969113b227244ea89d71316505c27c891b122e274c47e92ad093605b426987a30e0620244e582972db90d4e00e89ed0fd25a4401185c70eaa0edc1a9443784b61f4c37e816b09850d4e1f6822f05ba0e7a10fc21f0a7a15544ea421f93ae152453a41ed80663a6a096c3b70621007600e89f2824b0ee416e839881af1bf4496401d93f61be410f86f9025a27ec00e8a0d07e20fcc09284370ae215ec9e98a410dd2035c8df90150976082c84241258df204b409289fb003a28342e585b90b8e17041f883f3086e281c4f496a127a61d5448d89170ae6280447e889511c21674a3c81ed2b0a121424982e30626278c4fb898f0dfa266c1b6847128520d4a21bc3f107e646ec25c91cc825b049401180150da610dcb79951d025a16e42e3867d0e9910de3698437024a12244fb474d87e25cea37cc48f0249087e29d821f1c9e0c3a369c6d3003a0fcc1f894348da70494369848d0df215c42dc80230b8e00541f8867d01a6404a37cc12526da08eca4d80230b8e1be400e89e88df30b7492446d3886e27da24ac6fd06da1caa21bc43314010496505801d07e20fcc4e790172e1240740928437286a15ca21bc437003a1254a4d859d8046171cb7c89e8892b5c241f89017203a049421b801d0046171c24b89e92882507221bc9cf13f628341f883f31e5610dc374866707ea479425d909f022a54b221bc9cf13f600741f883f314824f4c2b8874d0af10c3e4ca855d061e2762203d20d1fdd0fde25c918c84431ecc3c8421f8aa2151453a41edad225bea096c49501a1007600e89fa81af0fc4ad891d2803b27cc11085cb06f22834013801d0046171c2e083ef07e20fcc374855d01ae0cac0f683f72d220b84159812d141a08844f9855d01ae07b41fb89ed043e15c42bd859d2e810fde3f5964b0f921faca988a3912e60db4b5f43f5a02a39aa0f6c9f30442157450686e9043e5ce40f6896d275507b6506821f044227cc06b97392a3a0de401385cb06561574374801d0046171c2e083ef07e20fcc20381ed2d220b84159859b025b47348ef91b3228244a488386d3025a0fd41fb85ff0c8a4b6a203c55d0dd21bec37b86f90dfa5cac4c3859b080d07b62ae86e90f920f6ca98897312c255cc1b68893146e50cc4d88a3481af10dc06b927b03d9035e21b89f3044228343748023002a2624a8e859b01ae5c3a4c4c3ef07e634444f98221141a1ba410f857b12da141c0bc8091157525b6b87820b2e0d16763d49652886f0fbc1f98d11068227cc110855d141a1ba410f859d0df61bdc37c972b1312101c2b883f1086e166c8e344378b72171c21984572e625c7c6c8440787de0fc48e691b3086610dc1fa950d080d16764f982210aba283437485b9043e171c1f8859d239a115c33e91f48b3b0fbc1f98d110442283437489f3043e15e42b8896d292a083c105970720ea16741d38b7d13d925b62448a010aba1ba43e483cd1362296470a927d0d1e240c50f896d2a625a424d8c55d0e8a0fc41f9849b2d8646fc481845712da1dd24ccc25718b907b60f689c6925b) (q (ReplayFast.packedGroup 6 0x16ec2e489ff138a284c4fa89eb0b021d0c0dc82511b9a1a3c3e78353115e059449386f506a228344f04a4d891e2822525c06d1a1d292605f93ba948f07543af94bd095e0e72520c5052ce528fe1319307042128f63f183c3266903ce079802883970f140e5856d1e3528ee12f91ca94730ee4b9a4a3784be4cb251acdd106210c1e053947f060e386a519c03f2a223072518d50d081528be3a9878e8a97152c34393b08c43155c761461f9e0a576a2d4c6210b52187a303c6072cd128ae9128eac94530aec17f47eb8fd6124a00ac0152ccd289e00a969c89df00542774757802a1d5a511c0152d690c7600a831c944300549574a1f802a509a311c0150c45287600a934894370054b3d4a19802a4dda50bc0152bed285600a95e0941b0054a9a4a0b802a4cc2500c0152b7927f600a94a493f70054aca4699802a1a62300c0150c0127de00a94b882ab00540aa49f3802a496a34fc0150d3d27b600a94488d23005434849e9802a4afa06cc01501b1278e00a921493bf0054909467f802a19fa014c0150051173e00a85ce93bb15ac65949d98e1213f439b49d78782284a4eac55b2999274e11e908693a309741f348758f9e21d24e7c6892e4924f6037893c939b1164b4c49cb84c249924d4c25b135127263ed95aa871b182c1c644a58a021292083c13b020d252e01b894a837b17840de49c78bca438a4a9c5d912a51d6e3f4875a8d9b09846fa417d82fa1b324e0c3bb2c6903c600a82e3089e03c2229c58108a526f61e78f3c93770ea45a649b984aa4ca23ffc24f2ae109f613e87fe936f00fc91f49b187b62b62358c24f0d6126a62a88592934f1f3ca9849a38abe58e2304c60926ad268607995d0933f1c14a5d499b8b7617246ff4997a55a20223cdc25d104a485c95688b510121e6c1f345c18fae17024cac3712735264e21490fa93231f84a02498f8d1258aa4c5c2550b2d262605f89f0930f113c1c4c2e306210d4645792ad116e0f4406f825d10120d44116434d870e0d341c44973850a0a04b8c496d916e239ca644945807253e2496c27f050a0cda492c36306c21eac486c23107d924261339424869b0b2c1a6444f93ba0c0c227408182f60202434c949242e09fc140868725021abc03986130589113e4ee8869089e0c1424b490781c24e8247dc25d2c01113e4ee89f1060a113a449c25d2cb9113e18188690b9216ec33c96850042113cb9d4875874e4f0a434c0f50d423b6a3f5c8fb12f51e6618686788efb1d4c3c8477b8ab24c9a013c1d5004d1d36142828307761a4a3a5c69b05fd1c6e3be87990ef51a2e3d987ab07665ae41ce448d891a52c218dc6cb0bfe1784019805304f20d0caed886f10da21a44678817118a223449288a91ab201ec1fe8b6506361a2c21a80e1032a063c0dd874a8df30e741cc86550e351b4e105867581524f1a314c7070c210f863e7921b07c1153e0198e408a6715242b0855519990fce12a825304a22afa013c28505061d7c1d0402384aa156405f95d6803b14e429987530af5005600e80150a9e27b200ed0c7003a13fcb8e401593f6431c00e85050046009c00a83f32cf2058c52245cb84b218a466d45c78bc20ffa2e0c25f280516e63eb94be8a9f008c9cd45178aa210e2274c05904da0cbcb2744938e06266a1f8c2632ddd0fbe34496d52bd903ae06d84808047007401185052bd1008e01185cb0b72171c2e089a6804703ac2488022861f1f94b7a4023861e008c0758a3906d65bf2011c30f07de03ac1f88309004627b41b58a2b146628f41d3935c87e3096c075802307e658844f6836b145628d45198b73267628dc6d789ca861f007431a801d0e1603ac249848700460ba450596fd0e6a1ea4ba0857107e228fc53f8a5d14ce294453a830f0cce4eba1f8c0eb092609642dc85c70cea008c1f88115273a404ca8b40eb81d610ac86343ef89d20072075c023031200742e58027002a0fbc19580eb0fba145cb2983c102c60ce228bc3ef0a2e27b2075d49d003a0fbc2a784ff0da627b400e80eb2ca65c7450a87cd2a7e271c4c796ed13bd1b4e011836b04b228ac51c8a3d074e4e722a7c3ef2d22145e1b589e287df007431a870b07de27b43f4873487df0074a4e863509fe13e4011825913d20fbc00e8a67273a0ba41d38a6a8a1b1a2428643ef84b200741f78a6f05d24e741d38a7287df09641e5801d07e20fcc2c1816d07de267cb9082e92e4e29fc1d393c3116e22b411696c3036629d429c848b8f521cd21f7d39d074e285400e82e98fba1cd210fc90b27c22022092c7b50f2103ae3f487e50621008e1f883f327a6087c1b582e9004628dc075899307de285c24581251471123690c890a824b0fcc1f893d3146e0de400e8a331b2614f448d8917123a23f49568903242e123427c8a3502da126c26984d10f3e1e8c28c8809024a0baa246d49d00e6242a245c023043e0dac17483f307e24f4c51b80eb07de0f6c247831087df526c51883ef060a28ea1f7c993003a1c643ec868707de28e4a0d946b122e247421988e1242e5cfc51943ef93261a1c3ec858104b20f2c00e94cf146a05b41f78105104a2384403859d08e61bd428b892687df007403984ff293903ae10f836b00460fcc1f893d3146e0de41818a1701d60c3451d40eb81d628c412c83ef092228e21f7d3e3122e4ab44708e7d281a) (ReplayFast.packedGroup 6 0xba237cc0a70df20b62535c693247a29aa622cc4506de2c32652c5eb1e49321e282873898df337c19c451d8a3a3ffa632c19320d9313605295609497292c8d04b79803a15ca5b2c7dd0f1d2d8616987b7925a0a543db4215847608cc10a448b8f66122a5afc20503f208fa5a6c4df0c1a0d7c0c38ad98a0a1c5a541c187047d2a0650d845294ff175c728451d8e4a400a268c7c501a5133e50f823e822304cc01441098222042411f42259236245c47e8903099e13443cf82250a3929f653e8fd30ba63f4253ec5d90bbe40aa53dc68716f129e6347946a94ef2a8454e836d156114d6511853494eb02d40144a739c1a0a22538cfef046e45da4e9c037190d14be6818d25103506861d38b28833b14bc4e9415583a200a2068c1d1039a00a202fc045033a06843e2815501a207c402f4a6f81621142536c36b06e2313a2c5c58b2b4129ae14a867c94d32d2c6534a67876e1efc7834a6584664f7a531c3d702f208fa530cf072b75297e0ab815f01e1173619083b30b99055600987c5008a05540684a5d8fc215a42d34a5b8ac2066a38dc6e90ac21c6a52cc26f02f6576252bc3b310ed295607882fe94a70bbc3df4a5188ee4d0a527c06b00ce08fa525d0731f3a46044ac8819118e38ac26291a4941317849ad450b8a1612d425f908c940f1c2c39a49ff8e8a0ea49b549f384ce07241da821093e3582c7b4404f809e292a303c04f0c0d27b60278da093d7013c70249e9809e38ba295c04f0a551da60278768930f013c7534969809e4d52398c04f0e61248602795ae8daf013c36b48f9809e23e23fec04f2c091c36027870c8f8b013cad947bd809e5a0a3d7c04f1f691b46027968a8b17013c6714589809e361a2c3c04f2901150602789f28273013c09c450f809e27b202fc04f00bd133602789688967013c97c4453809e27a2125c04f2475091602787c4847f013c125419b8f92549a095c1b70e8a516a093c7df0c620ba43d98707143a1e3a08dd0ab0686428a027c127047e10b408d819b1dea013c1228f1e809f15040958db5009e13346b742458972175c71588c7118620e44a084b28337049c11f842d0236339403985870b16162424c8d692a9e3c7c6da8e59007a131471582450d9622f446388c32ba6222c41c89410e4a114c7268921292e05ac1278cc90ffa066a259c4c5007a150409585870b12495c65d9612848b553c78f89f11cb108fe2158126846f4d9401b8c64824f08dc11f8237024e5404614845913fe12cc689423f94a233c211bc237024e00c460e8863102e08fc12281891ab2281a122c7af0f7a091211fc127185216242c38541025615c43b082370f5e1ef401384c5047e0624122c9eb25f908fe60e8863102e1794018863d1ab2143c6b486d11b4908de09385410256161c2c485710ae63c7c0ec85e3046e08fc6da94c7000e052211bc7611ad23bd4013c6c9004d049e0938def024e08dc12287191c06261cae94245846e1c640938cfd1412380c4c384b9255508de52982450b0e162c11b8a4f034e141a527c1270c2605040278a4f1a7d294e214811a94a3293c67b8a51024e30a467e4a51898a34ca527c541099a04aa526c81700f9284e42e87f92a8128266f48d691b15281e66085e50c7927c62f08e328afb1b2c1a18e4d245e38fa093c2450b0e162c11b89f10afa069c2838db5047e3c7c68f802f057e046c2ea812725de2c6c75b84bd0da23bd22bec2bf0af9281631385ce93ff34cc25c8d1893e31ef43d789eb8c6a1cd23dbd5770b9d09262329500847f09241228237047e1eda4f3c5d7029b00f40a649e187820c424ebc5e32c2d261e36486cb1bd2553c6ea47b79cf6347c0c98db48a8315043db89868b1b0dac62645418b1a161c2c4854113ae328a3dbc53b0f6e1ebc1e2879093af32a42a38c988a8315042a9853d1949150664f8541192d150e2a1855b1949261e2c68589130e26ce4d985552bd526ce5b0853d16bd18662e285b70cf1163622a861927ce163230cc4611dd2118c30c8d62931b0034a97458d8b121634959846108c636024c3c5870b12261c5b68b630a8a2dd24c3c5870b12378c4d18c98921b155c21c474d8e06517a345ce151206245ca8245cd8d162a3c1b287a91219122601e845507f5026e91894ea804f179401f84b9013500962f084bf08c21db40a592d0802726344968987078a27140098987004a1d344f381b7125a0f04227802705c60c4449683a30b9a16ec2e485c30912281c3ed95dd13e1261e0098a12804b24b44eb89ea80370244b824013804e24b41d1802500360084009898d130e122418589e113664e7c52749e193d624b41d189e11409261e4c38a0893eb1f3c69c4987925a27d44e283bf130d27d6227942b13e127862ab932693131f2c33394d2914b206ca7c4869a5421c24a6f461f8fae1aba1c4c0df146d0d4e333894e869f1564a314027869e009c49683bf13890d3e22783510d4a0e22013c98d06a60d4401389f514261f2c2c289e70e8a06dc128844f01be1a241e88285050221a445288530f4e37740b2834f06c227821a9c35106a627ac1e0892c86a7113c06f892d074626249e2412d82d605b430f4027889e0d4401386a5125a0b8c0968a12804f26343b081d9125a0ecc013435186a20c2c5044351949a281449683a3273e27aa013c92d078e009c22780df07a2)))) (q (q (ReplayFast.packedGroup 6 0x142e2858e04880f483420384551fd136066c084651b0d38ce327844a8bf736542e285fa833b06749694d3fa58e528a5a9c7e323c9193e3278d3e88a7114c68c892c967f2d4ca648b3e99ef353c2328e8699c33ec467084c123e52dbe3d093f496ab1f7467b4b498fba1e425a0c3d71c652b565a48b5515aa2dbc0f58b40a70b1f044c351eda5e24cda848d091098a47b2170c1c905c1474e8e98ae2a6ef2f748eccae5177e26545ec5185896a476264ac24f028e15844dd4b1198e632745888c950faa461228fc5c50a3d43263e08d189f933f2422a84591f9d3f267e4846321912d36118821080d701ac5a6518586e2461221bc36f086d28b63e48a2ca6ab11949aa41eb84b207aa18ec92d06394dc612c93eea5df1564977536d8bbe36ea2a1c5590a8512563ea8494891313042444a298d4228a29b5c4c52a75334e3e88cd2a6bb05e455d535b8fa64c721c6c03f294d01b6036838ca6af0224042808f002600a2259c2970965384e1288e12945b0dbc51653558c765bc214fc3cf053d07ae34481ea813f09ec04f411d879e0472373c7d10dcd4d261e795a4a6631564a9948a38752228a996cbd927362efa994d2bf25de2db290ad2151799362607b823e87f700f46c483fa98f31b2c43e4691861a004c34841078676041c19f4b5198f2156c5a8436586ca560c4f1531b917a0ffa689cc2921692c8e61490b696272c8c689458d8b1a2c4a629c36b18a53c9e22b915e94df29bc11f413b827608fa6b8cd7108c2118c6be4d719e4e11946b85315925a27da988c4651f1d4bf622f915ea5f3055c0d552ef8abe158c66152db864e0e627d1c7951e8728bc2b946918d223d0a7a6cfa31e9a115c7aa4fa388ca11647d142e1815e0b8295fc58f291e4afa5b3c55116cd4b4e09c8768a57f35d45b3c5530aaa2d9a957d39b16bb155c2ac8b5ca5571f349f59368a4fb27fc5d5527b95de302c1b88bc8a4cb489c9074df59bea091292dd3b5180146768ce8ae29c7b0ea471e47938fbe1e4a8c6d18d179148fe19d83bb065548ee8068bdd177e2cb4b068d02a463404c917c0b10899489e06580cd005148968468bf0a25344a45714a2197b22efc5ef940f1659060e0c18a2099cb24b4672833ea4370c8491b521596760eac609465f874a197a909c755162947963a98244a3bf4e6c60551d3a7362bba28ac2590faa0f9c0b693ef0df614545f751cd8f6a1e4a8e2cba1033146fe57a855715c946ee50e8cc6a33b2bd41d38ae0a31b53046065189874e2eda8c0c15902c200a289dc7d50f9e304a894caf507562b3a871d5011ec943660af8157005143365ec939f177d431eb048bcca1571f245ef4fc3943e3f0a50eca1d0e0e0ba284bd4bd095e3af2259c02b0965424e5ef8bbf17b24d745e9508da9f64c42672c16119c9422611c80b513c5421e50f8968a10712bc99b475f8ebe5352537ca2314dd41fe00f8df0a03f092c0b1501b98e64e7c64c4b6b86424f2a5b1c9b3194632642a48b6293672dac4d950178ab644ea388c7110c2140562e784178e22105a737c2091cdd2dde29e8b76a01f01b40bd841aa00716f420d4e6f865e39ba7e1c0d1078d0fe62ee84bf0eda0fe232ac65505b515deb2b85769d2711947494fbd85b234944904fbba2a211947f24c7782f61c5a301c6030e2d2c563ef878e8db71b6c19b4b058e12061a536c27f052627ea4d6cb1514da26b45824a6d94da31da7dac257153130560b58c15293d3da6ad483c69e8719642e74f3d846a090c0d34dd58bce19e2396c7d10e59334e3e987c919a51d662f085e50bba43921d0c3a10eb23752795c91f2d413c960af89fa82a7064c0a94f1f88aa471239bc7bb0f5a1cda3aec7590eba005260ccc1909724342787c75907413c2e1b18ec38f663b0a68fcd1f12413c163258a149deb50dc3a64ee99c821e3276dc6050e6a1c2c1594a2181962882753c6551d4d3b0e32c870e9d7b1d7c84b4d638406358a75bc32d074207440e68a0a9a4b005c6924eb383ee1f144f5800d01a53a9e1c982da9cf71ef49784e6f87420f1a735c3c501a9396680f8725204539463f48a069c9f09941094e418f061d4cb2b9012987b1e0c61e4e3fa7e212aa719c70f048938c63d9838f06c938be38582e89c571f743684e0d82ee01c2285c4c10a15381628584c52635380e32487590b9d37d6a0987110b9d37be2629022988b31146474417882e1842494c92900f937a60238e769a2731046898c8a9bc7096c545468b8aae1a2a04dc725013537563ae85ce9b6b4b747a7445b9fe63fa422d8fee9b4b12ec262901a9b431ef46c9c13925e1362e7e284b91f7930f63c4824494db29b461e4d8788b2420a6c0cfc308ae3eea61ec36f187935be6b784c1098a45e26b7d065097e417a387c7130e1e173a1c8c2e3089e0f64168839113be08fa6b4c757144614da26ec4dd26850b7e16f85c50655358e68a80d3030e1f1269fc653048934e64a08e3e9a671c5c1224d25803e061a541d0b7098240ba2c3c58703fe07cc5414d1f872208fa68cc7810f0e0912689c36f1611343e119824114be069a632cc651f2d340e8a591950e4a466267ec263042119f633e874f0b9d292e525915099ef286c39a4cf1833e068c11f4ce582b227da21fc7250baa10fa671c9e9130e19f2667c717130d33261cf875d0f6d331e5b28cc18f66) (q (ReplayFast.packedGroup 6 0x335a8a3cde9282639da878cf0b15dd4226940959102093efe577939f15c53c2e5e4836b17453b0ea9e8aa09d6f1c1c9f54e6d861a1a948a394349bdf18c403446db8db62be266bcd250f892d6e6f78fbe945728ac4544b47a6223d224d8c9b1168e2b4c1b78b5a98df155c95540a5852a011c18680d3014a03546f480131da251046648c6e991f2a849cd8aac95ef18ec66b4451815a114253cc6c305891c8694483fc80d31b04034470d86c60d8438782410c964222319c24121110fe65508ab106e22a1a034c63307f201a4386830b191e1c8453c8485060a0b1457b8adf065a0ccc6a2836095ef0e8c186927b15ee38669cf8c0695ef404c1868af71c82232257bc32d078e2bdc75e83612cae060475b4a79860a1ae4242853b0e42323c1858069074618cc1868013058a2b7c93d90c7052a0cb49cf87d31e162e0c5508bc1086229e2390cc8f06161c3403483f90c660c143908d699ad2118c23291769ad33fcc2308fee8e431a94390820d2b9a4824a12820d078a540c52247218d4a0c3429d920908621214ae683a328d2445c86387211ad22e0c5508bc114f22f226b4c3df273e22dc5568a49166d353e904848524811c36034830b08930e8c86644179d6e0f1a034c3f90c66121436286b9191e35a418584170e1a2b7c534806880db2f045c18e19178d01a656f96dd257a0f5c352842f203a11246a791fb0ae2149c3038245277a01b40348361240a420cac78bf68e1b18cc20b830b1ad2323c362848507f22b7c95e96dd0e1a141c6a7d01d162a28bcb2b470da4f61a94283870c980f2cac05f8aa08e1b39d42249313225226543928b2b24fa2f3a224d11b232e3e5c9aa8ffa882f0c2c6b48c8f0d721b1424283f90c661a946369209083a0c1420b844924f2595c58a4449a412105c95886a50892085c29d85712c4e148488b870d08ca1c4625c91688e1b12e47f54449858a1a94a149209082e39b414982951a9e31b41868013046208cc0388ec304320564283911700521c4438685cf0892301c3b8930f22ed3b0e904853b040215c42908e7f948a589a736d4891e0e595a20bd20908621a94a14830d082e39b4afa931327361f4c5e08aa114f22e0a736d2e91e0e48ba20bd20908621a94a14918d255e105a2bbcf070aee0e7a647c48507f249041858d69191e48226b4c30b26ed323e80e8a6915bd311619c8137141529a695e8506882f1a94a14918d08722cac5e08bcf14d22e0a1fcc633061a02dc182830b058a011c20b84850d7203546f480d301520fe40098295078a0cb47858af713590fe61628047061a034c05480d5041237a476895d507461a94a1b8f271cda43c431d83f90f8a141c26d850b20350fe673f83f91d19105e319830b060a35a435c80b7058a011c18680d51bd2034c0548485082e005c14a8ec30a0e10bc9de860b15be0d8c1b3833127992bde5448b13191e2bdc2ab9217188a511e48e89c89d8702dc009853b0416323c76183630a0e420c777ceef15d14ffeb7b94af2b21323e5448b1304be2bdc617d2190b25105e18692bd082e26b45448b1328822bdc90b891d139254145a28c8e95ef097c9ff94af184a2bdc6174d698c660b14023830d0d4a35a406980a90a0e50da793d44708c23c9a873c7b30c2139b688a8e6d21cd43c68bd90f11cdb4e5c61c4d698c660b14023830b060a0c3400992bd090a1ae406a8de901a6105c0528cc91cda451ca2080a9014a332400b8047052a31bc6b49447261e301e6038bf7172a30345f58bbd0a7a5082a23d17708aa4582637c20b0ae231bc3ab8dd69cdb0b147369441861a004c14a80d9162950de8b78f8921de45c48ae80330bee115c53f5435a29e3e048768033187150ce6f4804714a9445e8be91171f224d547fa54299f0245447f2935522192a361288a8c950b097c12a8a84a0b7416c8b45147a28e10f47dd523fa47e0cfaa13c23b00e14bb6976861aa84b4e749cb83ff117e1fe430d85f7281f503c7eb541b8f7a12aa8c5d1990972462a57cc33715f20cfaa09c045067d3a1ea8090b49c5b03dc1254d4f9a9e38b474393551a11503e23290f0a80b1244a0252a5a54a21daa02c48f01aa43ec33d52a5a54a32caa01ccdd19654fd696f93b1085d403e807842ea7df08d412181aea7d71ecc382869087d70fac7538244a6df08cc9b742d585aa0bfa9f3c6a10f2e03d4b32419d833a08fa9f0ce1b0d3a0bfa9efc6a127a531b6ab590ef22de31b47f651c188ae47029e9c0f505fd4f06add833aa77b10bc242841a96db0b4c5b653bba5e608bc92453b1848a181c38b53af802e0064b22804ea7570034b5353a18e1e0d8a9cec5d70bba45ea9cbc033007a3d629c4d5692b3604c40978109278d4d6611d82fe85f70fac1f48ea700c6565c17d824506be347a963c13706554a4e08a8e769d7f528c9498cb487f70fec46380071d7d33469a1842e8ca30bcc3284c898d124cc2642c6891e21320e3f48b7c96ef322466845338a66154c5bb483f910a20fa631c69f05fd2db6078874a9347268c5b64c419882321464187eb18c5424e59b81b7176d39b65d68bdf1cda424a906c5e323ed13be32784ef082638ca8f2c6a12b91146e0dc851a969b08e45a64fe9944614e20fbc20303ee08fa7d8d66b065538163dd8ec29487290c283413b807a4d6209bc1370275361e18693850cf5) (ReplayFast.packedGroup 6 0x1eac1104f438dfa227a774ccd5129d3b4e9a3930a9d4f12ac978907f27e101b6656806c9d3734d4b644e7fa1a212e486e4e6da27211647f14dd78b8e1784a414c7d9cda375c25c84591fa931ee10081f5047d31867ae80a51b564112351c4b30d45309e63e8c2718c2508463d4e6d9bae11647e543e1874e0f8253ac49708ff105423f847714e929e653c8fd49baf431425c90ce9587403456146d98db2464a6bac0d90f212c863a98ed2896b12d45904c9b8f7a4bda5bdd3d127052d8e58191d49643434c86f4b1fa3e612e48ed43f787ee467a581c4bf2309268e4d989a316c51b6625f919887373c1cadd839b07321b649754b0196022c8458187eb163d2dd68128459239115165b185450abe2dd22a3cb7b0a8e2dd2561cac3193132369948d749587326c63989cb158531b609e9618896b12fc25a90d498ab0f44a114c2f9f7211648344bd7895655eca0d4a7988b2433a530ca6119bd29be325847b14dd27ae12b8a2c93cf4e5473e475788b211948e7465386422dac3d9839a8bdf194c946457781aa05840fe84d0818708140fc89ea814b4d4c26284b9211501a603480a50186321a293c7570a71072e62a8338818718c4052c5270fbe15dc034830d078a2aec9ae815d260228fc1218175014a1dfc19c91472cd61adc36b40a580d215dc0ae8527078a4c0455d856f147e02dc29d830d02ea4d746e886c3090a4a2c05282c5286629dc61792b0814b01a42bb815d0a4e0f149808abb02f615bc361824304c61f7c0e5830d147e1214959928b04821ff429d817526ba37440ec8189058a0a4c73692131bd2029436b85ef13ce589c53c9631273a115c887912b0186456a53ccb9b17aa2eb43f58bd693cf418c82d89e722f5149e360857700d2057429349df8066014c74d45278a4e277c034857718ce098c983930102ea3cf4532922910e20efc36286b91cf6142c7df49df80d20c34009857718ce098c2939307042629e40238d6f13be02a47938bd28a4f1b042bb806902ba01a42bb81ad1e7a098c9838a65245231b451f8c6710e21b0c35c86c51bae0b14182830b291a0a4c1d1859b0a760c3400984850ae239fc50a8527048a1bd486392b1191a5a842bf939f122e2e0c5d58bc12cc22f3a6c5cda51b1539fe7538e189baf0c2c29d80690aee098c36286b91bae08340fd81ad14ca3cf4633859b245205d473d8e7e9baf01a46368eb70aed31b6186801300d215dc1058c670d860b1402389df015205d479e826303f229949148871035a166c36286b90ae239ec20e8dd70f66184405248c986660b122bbc6c10aed1d7e783943b24821d7a2bbc069061623242bb96ad0d8612141628c6d1e861f7c19693231dd2396a7a1cc6d0d860b1403493bd091e31b429d83a3060a121418588c9061a396c54992b114ee431c9ff92192d41386616d87bf05b2171400f94d498db15dc3ca85770fbe123c7a14a939c3228823afc1d52d7a0c9c3af48c9ad5a1b0c0348189061a1a941858a93091e1b044648d690a76301c51085172c4d23262bb830b091e1b04636853b16c61d4c4644c6d977e10e45ec4a939fe23d247eb85d70066014c2fb92ec8aef1b042bb4a21955a02fc59b4577891e2884185830528261b0c1628069061a15dc1d1832d26464ac453b939f090a301c9874577a8261b0c16296ad00d20c3400994250af6404c242841d08621efc6368577278e46345499313168a245c48e88e1242e4ffc05f8b2f29922c92a12d4132d5a15ec8fd541397be2cb45ec93eba7aa2efa9e3c57b1ff94ef6196932298db08e411d9307026202c4038804900512a4e1d18a7715422accb6e8a92985f097c61793fe9443123cb568c6d1ad20c2c5104c6d8d865ab43528c6d0af54c4690c8b44a61f2f3c5e0947516554ac65e48c0b06da2e8a957c4450ae549f606c878ea4f34e6c59b4ebd878e0cbc75e4fbf973e2fd41b68bc29d6f057451f4e5d93be319a6f7cd0f05fd358e0cf87c5278d31b62cd8c6c80d3123c0344c55895e2912388cbbf06e22f72295cc5506d63202224c4d90a5501b623d823e80d337bc03487e5140e01b46f78e6100d101b6360806d08920c2c034830d1bde122c1d187112cde0f141dd853b1f7e3c2c866939f1306301ca91471180d237bc036844906160c1416282950fca1cd41d18fbf1e1643349cf8bcf2a0a245c2428eb688931b046f780690fca01b41859687061a0b1414983330e2201a46f787e50e6a1c14b438449241235a472e853b1cfd1c4606a80d3002e358a036c6c10e220c2c6f78069061a004c8dd806d01932f3cab68af480db37bc034830d00261f9424287350dea122cb4391bb222e0c14162829500da032448b950521e103269568eb7074e0eac8b480c924fa0dac5cb9279173949f68ce8ae724f35114a445169959e0dac5934ec39d862a1a75bc8e1255a2f045c1940d29920b1c2188eb680db0c347df8f0b17423b0ca82939f1236245c48e8bc117062f1447e88e1242e038426994c900da5bdc24c84311bae301a88bcae51a9f2efc1b58b9a8b1b163463a47119bde01a41868013061646ec3888cd7979e4e6c6064771a61e45f43b891768e2337bc034830d287a1f9439a870509165a1c18586a519ae0b141498e6d265a48246b48d4f1cba14ec88b96270ede1c4266bc0d51a2a451ca448af90dae011c19c80d303fa))) (q (ReplayFast.packedGroup 6 0x33262f192c4824f24b409342d586e24dc2076c0ed05a932c61db8d8c945303d45144111850a0442657c739247514561b88514869b1e7c1a64c7d84a24dd25b0c7811c812d4e5b08cc8962f0eec90d495d925a46ea2a3c30d1cd5147e28f96550fe234ca299c95d0a66151a561d16722be45e478a8fee94f31a0c342885894eb2c5c6578995196129ce701948894cb156c5f84a1f990a55fc5c349bf806e29ca4d1cb8327362e3a28ec51d1fc9265e50f821693273ac41209484912f10ac44b46518ca2091223ed2690a0d036606c847d0cf654a430c8013132e02440d6815d01aa055c0af936f259e264c2f596030d3a386c325915b14e9265e04887e1261212943bf912a932702449b7867b1b7e54a430c801327a202440d6815d01aa055c0af919f26520b141778b1288fb036404885010cf636fc009841d0852125c4c9815f02ae068c077847d1d35264e0488501067e299423ec5eb273a580a126cb2b166e2ce44e58a9081b311f443b80130cf654a4666847d0fc60f4c30c92f3046208cc12685eb0662580c15f82bd056a1a7406c83610c9641fc9ae424d88fa19ec1808ccd1326566ca3e93bb25e608cc126849701aa1f8c1e986190cb60cdcb0e8af9008629e44d182c5052e0d6c4cb8d8f1faa4bdc3bf8b63201a2f4a4cbd07f0d02049429d93c7132e302c5568c09166e26fc5c749978b263bfc48b8b91132e2aba53cc3d30cf649c423c96c9058a0d6c5a949a3802618048ad49938cf6374423ec47d057e19ec666847d002618643009271132610a453c84970efa4bfc56180d50bce386c938867b0ec231f411d924913463626b20963e9587179c70d867b0cb62b0c63e4cc5817e2a9a63ed3bd06212b0e11d924920b529e620f89b18f2e0c424c9c013132605840ac849701de456a23ecccd2a52186433d865b002611f43f0877d090626c42f583312c060a4c70d80d9247a1e4497f856f0b3616849d5959b02c63314098812f2cee2b7c1eb93471b1126c6561867b08fa120c66686190cb643544d849a398fa268c53c49b193620c4499482c515f20bbc92492eb1dd2475656f96769dd32b7c77450d58cf61f8430c842b0b364ca43c8875515f12b0e33d847d0c32475487d447d892e11f42f5869d1c36435223ecccd284611f44d8c0432c3911f69e994232682125c2178477082211f430c95290e2e035433d876106220f644c382c505de0cdc57c8f07282a2d8c4d88ac2a7a7125c666801313424ca419b8043084204cc9e98028a8474d0424b8ccd0c320564a119425085e4f4c9ab54258026056424b816101de11dc208841525e2061c005857718f62d8c80689ad1585508e009815902c22684994802908424f4e18882b90f2e1a8405993d2a68310ac20e8497199a508c13a8e9ba652186433d831107b21e5c07a824b058a0bbc19b8af926823c1c74d54238c32475433d5413a82630548e9541397324e6c5d151d588564ca457c82c506220bbca0e44e789ce08fa774cbf317c22f0c3438ee8a0b72a9c5f08bc317e6588c4494ccdaa5219ec19f85eb1c361a7419c865b20b6475487d877d2b764cdc15f82bd10ee10bc2418ccd08323314664832703a2282a662ccc52c46340a662cc81198a2b2465893131125475682d833f052654a4009867b0bd6036470d83390c3247541e98dd10fc64bcc06a82bf057a08bc9ae832314e9475619f85eb1c361a7424b90d586220ad49e9505b867e17ac33c864b0cf61a7482d887725e608cc83f505b867e17aca9480130cf6036419c905b23aa1f8486a51d5852617ac33c864b0d3a09d424b91d5282604dc07a8310a8270f641884ccd999a0c428eac01301de41fa82dd529002619ec19f85eb01b2475433d833f0bd6386ca0e86790c961a7419c861927de0cac68a905b20fd4fbe28382b5257944ae280912b1b8a4fbc3008d32a7a31804938915aa78f2e145ec8bdb0d122a1478853bd8bce0aec9f0539d8d3a192c83f535d885e125c23e841127614d66896822728e52a1612d8a84a6a72fc45cf939917e94d1e153836104824f82994c2c5261f0a9c188477d8fc215a43be52ed98523f1a95ac2a72579476e21582c4a3ab1f84aad4a7994f230a4b868d1aa33f4b3c53a515b892e406620f848093430214156818113411a6638785cf0d32189c15784130c213ea612f950e851312d401f828910c6205c03e8fa79f523e9a7e7cf9109723e1a53ac01314ea10ba589c2bb268a0aca4d8cb13135a26c48ad85591f9e40a40139018a3271c3c5065185885e120c20d515b951202fc4d8514785764af2895c50104de120c807d00f035d437e31382af058943562cd87908a9b56dc2a650d3a6b2501a7d6c0bf2599333695a934305fd31fea4495929883292445b4c2d988231fa2d1c5a30fe1067626d84d9033930ae5118526983f1b2ca7e4a278026492c5134c17982e307c61687eb185532a611985a68a9b32a42a68ccc9f4b3eb425c8fa4a1a3058433f8c7aa19f286482d50c78f424dfa862c2670639421e0b09086a1171f443564b5d8fa61caa4d9c033007a3d5a4d1cd1b08b2009c8dc4545936615144d14b5196ba2d4283fd6d9092d3a9675294f8a0b708ec11982109faf02b46f84fd59faa10ba668c48319a11a8e344892a81e71a8c12240ef81de03ca7eac9e92c5a0912092c7ad02493f2e09b86d68443) (q (ReplayFast.packedGroup 6 0x4a74967936f061a12442438543201e0cc419985bd0b7e54a46c98ac3073248dc3df857b20262d8c5e94ac39c8203ccaf784651a3529ee86a922494d7014c7c0472da63e1cb2525c63b21f9012e045804a93f73efc73547b196ce1ec2025c115009501be03784230589266e6238c9d06da31ca4bed1490972454a3d8cc0d0ac22cda28fc871034e0cec0ba8fcb2af60caa025c4290a02012a0aac789270d012e025830d0a3e198464381548cc317ac70d4155861a09ac085804b06120c0c28f82b509f6107424387bf031203e4330857b0b46404c5e987b1033e012419995c502aa0f54b2094f11a151ec60d38f3d0a1605d402646618a3e0ad4181804b021609ac330819f009257140aa87b10f720ccc3c746618a3e0ad402583030f7e0c2408593070cc20cb42578b790f29198679e93070f7e09ac0c480f912fa0ce432a8e1907461ff4330497d8eaa09ac0d381751e7a4c1c0c4830d01f20e741d186610ffa01343c493a88cc300746308573249105560cf8283049633c40aa89208b233dd47cf8f81087e3df228fc10b00960c0c162826b0cc2147c0cf8cf11242347c1ca83368a3f21c4749404b8a02012a20bc297005621c498387ae87bb57d4b1293d90fae24744a486af0d0e0e965e08b2f074a2eba144cb371792302453d8be481e7588c5ab408d8f0e1e0468c82f701e501366c9957b1cf5012e1818309061a107427d804b0c3219ec4cd8417011a067c97b815f009a1dfc2b98c7f05120ad4b01864b24790a2644b83371d922be41ad9384809b042c18483030096266c20b830d0c3219ec04684fb25ee1d84a94865b090e088476985910a8a2b0c4fd804d056a0cc453593bf2bea588cb1287eb07ba287a026c4fb011a4bdc2c8854513f61d84561822102be067c3e08505083a10a4135818901f2225c764804d138227f472095f52c462dd47e48fa712fa147a026c2b31f7e013414449fb87ee2d5a2c8c75327e10236135808d10e24c1c19c817525d20caa20bc30d0cf61d8430c84fb0a0a1074214848701f20e8c951878122b64fc47538545082e0ccc5618b57248a12d47d38a5f0e4a147e40291b2882f09ac186808d10e2147a025c4fb0a0a1074214830902160c3407c804b125a105c0cf815f0b2214ec74d85730ea628bc78387b11c8233c42fe852514463a2c80083f5247a013498995f52c4a1c9415a95fd1f425844748459182be067c496841d0612042c13587950b220ad4ae28f2513f64a6c1ea8d711ce527ee7fe90cc8b231e5449684fb0a0a09ac0c48897066e0a5c257802b0b224a6c8c689fb257e013415682891f7e2c8a2c8cb57219a43541fb4417925a121c184826b031203e40468871260e0ce419f84af056a0a541498a150862105c29d96490f824ba487387c71c82292c98995f52c4616440e580a5208a3d7448b923b11c253245ce8c8d86da2f02525c339095e292c5ab84651ff1105e3ca850b191a3efcb13404b82160c242828429090e0e8c025814106660cbc44b85ed05020a5c0158cf10366105c2fe8fab219a4a24904441783660cbc0a083a3082e433475e9230882f0e8c1dd9319279639049448d688097042c184830309f61414214848704d602344388177009609fc15a8293142a33841e384170af6425cb2b4ce1865a3cf413583a3031203e41dd8ce111f240a65ab8c61a08a29147ae807f101e487c630834320a5338613588711c822d5c9228d6919c24ac43928551205211948fa404b82ee05d427d889700960cec14082b3142a12bc2de85bf089648fc16f832a96af2fc49cf8bc292fb0c3411f897d03a202c4989962509021c9450f95fd07ba2d5a94dc26b047e25f40e880b10aea404cb2052899f7e4ac49cf8bcd26562caa16fc57b297904de0578137072a0b7a924d013203543f62ed866f2512496286bc4611c453c7e2308f1ea0074e6c5955001a412390228fcf3d200217ac149851f142a0eec9fb500180960b1450a8e9383de018a2a1d00f0a860b12294c529245d0b6616c82db002e400a685d0011a153a2e7498e8a829717840a55025a1ae40ac2309024a1af119423191f09f8701c47e14fab9c0a4f2a03cd0fd1f5601e486b4d758cf654a46ba4f058cf2386c7825245979a2cec5ee877b181544ae895851ea4774a6c03f520da3fe562c9064a7183c2159a43fca71216d147eac3887f0a3d378e353930c8d9b1b346f14abf8d9a48ec12b8abe95731bf455c4a8d849e2a3291ec539284e3fa291dc6cd1bc62c2290dc7cd0b31478e5cc84391745315612b8c54a1cf1e3c873927ca3772cdc60683a9176d20ce4658832a33f426c2328fc0a2bf035410284d0a2b73a9c769428d90ca0a32895d5290c321a7438b8d188fd72f145cc8bc70fd62eaa6f1c25f1bc54356846855d1819433e9a98ae89fab123c33d4ee98d42125a5dacae517b22f7c5cd8bdd01ae2f4a072c0df01ca2a925cbcbb526922e5a76bc78b01b13a6e0ae857a9cd72f0c76b8bf09c8359048664cd599aa2b4a05ad2cf26de02d24ddc2412abd1dd62b189ba896712cc159460f8f921dd22a1c60f085d14ce2a185328f371e6c7084b1f985615d252fd1e3163d06ae119824114be06aa716d16d08c63fb2701d59b026a4914b644d8d8c6a1ce2585d59b1c5a058a2c5c58b1319289e5858a268a9b24b486745438a861532666c1312d6d) (ReplayFast.packedGroup 6 0x12c05eca9101c2097c98880bd02050be6599811d062a2cbc3e187ad260a140413785692bc62cb459a8433093646e45eb82f92c0d11ce23a811d0f5a1a0459e86e90e5211cc4a3908b0cce2cb2394c53b260a1ec2239c11d08ea2ccc3e886fb12c21ca4048861308e62cdc280934b02ee4b7a239c4750fa2047418a8b2f00962a4407080bd28e50476567811d08e61a562488a908a63551c5964473959e04742418b2f01c2095c2398b3d08ea1a5459c87d10d022cb4a8a953688e714c45488473165914c65678491023911ce567811d09062cbc34a8b3908ea1a0412b80e10e662cac239894d2116196c22b939311c623a4482882f0206119c2988b351c2a2ca41db88768a6304744c1899088e72b3c08e868109062cbc23a869516721ccc595827301c21ed448088e708e610c42198b350ad2297429884f3093252ac599473381c2095c1b895c1129e22dc41688e71e02040a34acacf091e047223acb3b0c6a2cec3d687bb2aca2cec5678733023906860b794d2823b2cdc08e8e911675047659b811d1cd62ce208ec1a11522070c48e811d242e02f4a57431588d61a542418b37062a0474548804b03422b3a18acb3b062a2a440258e91159d0c5659d8b39103a559c567411d823a095c59786a1164a037c34a8b390d02270c2bf89951e6e2cac78896d1122e247430a92ad242e4b2440496f7020a233c04b863b005a014c06389671036487c3f9809f054a0c5414f411d965e1a8459280df09062cdc08e93112ded04765678b2f0d422c9406f869516721a043dd825f252e2ccc5a296d11236245c48e861511fa4ab490b8809020a0a5c029802d00fa4efc4078b272466102c9e740bd84be4c44940802d01c21f4c2bf868113862d14a35891701324ab447084750806015405e8acf132a2cac46780c71036487c3f981671d360dbc08e94be9d371a04aed83011d27202459240bd968a246c47e8099005a1eec4e1946516662cc437d80bd018e542440d40bd968a245c956825f0d021eec2a8845f017a4dfc5958b3927360db434b8b27164a51649df4e919d223a0c59c4e918e32207454881a1861a2ce412d81890fae163c3da86810f764f8c788891d0cb6252435786131d222cec1848b2b0c1a4e6c1d19169198e2a3c0d08b3c9d2326541848b2a903b096c3eb86811386070c7888917123a248c95688e1242e252435785d302de2c943508b2f11de51ac65a94af00ee117c04c8d9d103a031a0b7c5d304b615fc1e880df10124b24b7b810500a617dc31d802d012e1874497921f0fe6027ca38816f109d3a0e3dd830e9cd726541858b2a817b02f472748cf919e393e1858b38919f233c56780bd8096386459e80bd0aa22cc2467c7d31e6e246c44a88cf02d60dbc3fb94bf06260c240a08e1906720f0459e48cf86022c9446783091521233e79b891d242e096c06f810500ea5bdc5938949122e2384956891b11fa1f4ca6986892da2117c23982ed0c2a0a5c15292bd10de2ccc467972e817b1f4c2bf8189009609b4548825f26d2245c48e92ad12920c2c59c830125e62c941db83d101be32dc96494d30d122ca451b80bd05da533403985f700a6583c03e8b33101e1bec2378749124d39061d98b289c332a442ab87cd04be4da448e894913120c045924deb8d122c926b8c7d30f9a304a69ac25b26c20662328d46f0ca1347e3118b649a1718ec1674cf79796012c1868e83174933865ce94c916fd333ea2b8aee993b388c85a4c7386e22f3a630c3d715be33da623c7ad239930f690c81009833130486b4baf8ad652ca5bac03129892d9e15a806896471b04a714243848643dc8d64b03a1f63f52561c7d1283d079e12880bf03cd29eeac68506942b397c6ed821893371eac6f547898fa61e221d2d57f074924ee02593888733099410b815902c20e6243fca7b17691e263eb8c0e8dab1b545ee419b83361e7cab946d580964762306cb37273e2caa304cfdb1e9e12847e645a3a3be2f322a2cb390abe2fca2a1d5751795147e285859b266d105e26d8d9287bb51dc5e742438bea17fc87f421b89c2182c36a871681174a2c873404d9d8e1872025c21b0116012c026824318cd0136025815d009a022c21481ac809b022c0264399841a4c5463d404d809605740268505035909ae30c9529199d0136025815d0099086e0ae804a809b0c0c184810b022a121c248826b2c1e012c18682e5260e21c451f8e4f009a225c20b86090c1a30f42d185710436147a026c04b022a28fc18683a304d6069c0ba83030612042c0c480f9056a0f1419685a3009a40a20d7c17525f101e6841833a809701e4025800a80f3045c08a807882ab1d543f0878e80f30e6424884870c5a189c31a804b057e0aec184826b0606184c0d68141035e05e494e92cf061a03e40af8079125a0cdc50b8f05095e024c0aa87bf0a8905564968f05142a150c49d8d3507ba2c0cb114079809606b40af830904d60c0c0d7817902ea4a74967936f061a03e4895807905061efc50b809302aa151600e85450ae6404c5b1899b10fd0556a18804d02aa1fc203cc3a300960c240d6814100f2150e5ab95ef18320a261248d1a80f31d6402581ad065e0e8c184826b060606bc0ba929d259e4dbc18692f7286201347878ebd0f12012c0c4830d01f20a2472080f30aa201e21ccc11500960c241358303035a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce437480bd254a14c205ec11d159e012c54880bd1655068604a8b37023a2b3c6e28b33049a068431a8b3a83432c9c598811d159e0684173424d96620474567824d05cf36fc595424d812a2cdc08e8acf1b8a2ccc59381a11676140c39c41a1823a2b3c0258a91012a2cdc3f0836d11f622cc47e8493260a15a459a416f857601a205ec36d12b5025608e8acf00962a4412f857f138602f459c816f167a1f3490d891b122e247449188fd242e22e40d08b27049a2c9406f830b1656242c4e88e1110ea0db459d87e50c622cc404a8b330e1213f439d4095805a0f3c0b9874d279e124c403849f00aa0252126c0bd0e5106860d08b2b023a2b3c0258a9104be05bc59e921b124622e448b92ad017a2ce42c7824d060a2c9406f88751652194cb6e82c7052e0b9a126c3a30c19068605e8e4e82df02f459c858f061618341d1816f024e2cea0b7c11d159e02f459c830b16564e6c2c7860d07461f7c4e2836d164e05e47d186710ce6464a05ec16f03422cec08e8acf00962a4412f93e3123a252448b86a50b1e0c54595824d0c1a0db41d18b27092a05e405e89cf0d562c9432d84379a763ac205ecb2916560db459383a307964ab43eb86a50afe0474567804b152202f44e286130e3e024421b8b250d124b241bf8926886f05e41538eb11bde0b143d58713052a198493e416f886e2c9c59e811d159e012c548825f27c6248c45c8917255a1f5c2bf84ed16661c5495e816f052e11cc75587a31d2513b60d08b3b0df610dc5938b3d03422cec08e8acf00962a4412f93e31232255c48b87d70b1e15fc59887b108e62cac30689a716520e8c24ac11d159e012c54889c30dfe5b741538b2488e717341808b291bd6534221bc11d159e2cf40d08b3b00962a4412f93e31236258421b8b3107460474567804b1522097c37491cb092a1d147208b2a886f1bf459e8917123625843eb857f08e62ca4a688689086d11ce08e8acf167a246c4b0804b1522270c37f8437964a2cc4374849506022caa0d0c11d159e012c548825f27c6248c45c891d242e245c48188e11142246c47e858f03422c9c18a8b2b086e2cf443a8b2908e62ccc3848081080632d494b8b2e88e72cc43a6849309320b7c59a4437823a2b3c0258a9104be4f8c49188b90fae0c5459593c30746245c4508903123a485c0d08b271662246c47e87dd13b22ccc2498b350ea628bc5a4865b0a764df43098c86862b04745678dbf023a2b3c0258b3d1c322cb20d0c11d159e012c548825f017a05e499f870b062606840b7826d00b21fa41d186d10e7e38c45948387065e089ca2e41a1823a2b3c99f80bd1c561d543a98b3116522cd4add853d12f613b4599416f96560474567804b15222cf443a8b6b165104762398b3704b605bc59e87cd086e2ce44178a91023a4f8c0d0892306020a9c45c8b2b278621d41d1881c823b11cc59b816f03120c545959169023a10e218ac301034311cc59b825b086e2ce44178a9127c624744a49217122e4ab4491831502de2cf43e689c3164a1a240d096d0862b11cc59b8437167205bc59e87cd0afe3cdc48d8917123a248c4b08949117257045958315164e0f3c1b786fd269a1cac1808de329a62c9218ac473166e10dc59c882f15223cdc49188b92b822cac467891d242e245c956825b06820c0459283150d124b2440480df2da201dc6d58ea5020520be21b8b3902de2cf42398b3704b62cb4310868906062c9240ed6dd165110de2398b37086e0c2c801443788e62cdc0b78b3d0f9a096c2cc8923117210dc59d87e5061a2a440b78b3d03120c2c595881d22d110de1858b2b06e211cc93c4381923a08a49c8416f88e62cdc0c480bd138a20bc0b78b2b1392248c45c838116720934ae091691676238c715438188e605bc1c08b3b0c6218341d1895c870311cc59b816f132a2caa0b7c30b105e2a442398b370ec2096c4e18b390fae070c48b891d12464ab490b894907020c0459283150d12534c40496d12592174c6d5816f0c7621ac46794f6870311cc59b882f15222cc40e1891d1292485c48b92ad12461f5c1ed825b0afe270c1e7816b13060c04592868929a61bfc06f96d125922ca4403816f070210da417c30908e62cdc1868b390fae3c6449188b9031202f44e28b2b105e2cec3ee967d22d21b44471c74f0ea20054717482f965611cc70f8b36903b02f436889c510ea2ca43aec75d140d206e12c86fb06e2227a239c47316661f0c59d86fb1662206c592858305aa2cac185887716720ecc4c186890fa22ca459e94d112862624596481b88e62ccc1808b2b10360b54598481b96761f0e27f8d8c8e530c1459c447388e62cec34ac7090b3911ce2398475891e2ce2239c4731656120c5978b2d0d0e1ccc34a43538d0e0d4a239c4f3017a0f4c3f78cb3165a124424180d5254a11cc593871524aa091429196572e7511ce43b8301164a0f442418b2f0d0e161459683db0fa21bf44c183b3167a2ca43338745283d0c564068b2485f30a5c95e411d8f622cc205ec7bb023a0be459c80bd14822cea05ec11d062a012c17c8b39091e2cdc05e8b2e85f32cc408e804b0e522cdc06a8b2d04de140435284750fa20c545978a910f7611cc17c95e328ca100cb8b8ebe88e7047459684750fa20c54597804b15221eec59e84730cce51942018ebe8e5311d408e8315165e) (ReplayFast.packedGroup 6 0x448240ec5fb21d203e4a8f880f243e16ac8538dab0e751cf62fd90e90b56429c07c832d0666443c8939109209e0d0ca8f888f1c991cee15f91248e271194ada45fb8b560ad485345ab846e16ac88f80550bca03e440845ab883a448a11bc1171ef101fe4a981930e7a01fa01dcd9d2a8249cca7588ff1ab100be01790ad007645142ef85ab10c6208440b85fb01f2045c08a8f7f1fc60b342329135046e0874707910a8bf700bc856803b228a17ec1248fe28bf71c4c0078011008a17ec39d91388bf700bc856803f007645142ef85ab10c623141fe83ff08c2414c2fd91408e7716ac43188c50076451438980411e123dfa389c02f215a00ec8a285ab10c6231421e913908ae36a201dc6c100761c4c7f18115187e19ec2448315092e4f7c51a47138b56218c46286c1005e1c4c8a092a3066d1c4e01790ad08c636a22d5c02f183a42b20d2c043034a04d2244cc0501aa51e433d43fb808239da166c0552d1d08de7f1802f215a44e473689d2807700ec15d9142807708dc177910b05c600bc8568e691cca1764897803b1fc61224148885b10ba48b43fc83fb059a16ac321863f0c3618743e8871f283d00ee11b82b91efe44bc181803b20aa00bc38983368077064c941803a8e67068c39d47298bb2284ca8d43878bb201545ba4237846e00bc19b87331fc6122485682bb228617640ec83bf057203047bf80f9070e0c4211bc7290576450c01790ad066e0e1c11b80f9100a44d420e913e846f08dc18843878576450c01790ad2a36217c94287331fc6176435283870d8245121c3c4650cda497494886372272512c885423787460aec8a1802f215a546c42f928510b648b43998fe3091200dc14b8e6707660f04185809505f6442c33d914508ca18ec9b695451a1608dc96086a7036e1d141c3888110111cce0178733066d00ee01790ad00761764a8d814910c6001c5264773841230fa39dc04b1ac51cce017871306751ca615c8f7e8e27082406a82091cce24ea1fdc2e305de0fea244c099012e44e4529910a87f7366c885402f857e450c89782bd1efe0fec8a2802f1fc6119415a971121d500be08a82b504d603542448339077e0c4482a912f057a3dfc017819321d6014c17182bf0e66450a244c0d507f64514199815d041644cc8a087950ee612248978af5179e0dac1b88ba918260ad4b8c448986660fec1058795228205745be967910ee0ad43d5836310fd0fee38987291fc60fec19c8489008e10f489c881d056a43ac89797110e75207622a95072281122639481151fc50fee3898915225e064c3948fe30e7e450402384890cf60c3421e83fa8913245489781930e523f8c39f9141008e0f149c683fba2721154260802f07f6122239fced10f1650e239dc2bf22851cce4948dd28e570f0433d4729a25e17ac05b86c1057a3dfc15f9143056a43acb88926d1cd91c4e15e8f7e8ca7025c90e881f250a53cc06383a91b750ebe43c88ab075d18c68e091e68c474e54964460d82065bdc55f456f925a347a29bd0b308ae42ea29ac491062114c6154831089db0c44275c2f5058913963c686230731127e13f8311056a318a24ac4ff01b111d620b823e88e74bfc3a7878c882b2444200412f825e04221ccc48b0f190c562b783c50f2a0f142b78491062a123c06c43159692122c3a8811c830724b40c1920e84d70af45b342358d0e1cca0f9ccc517a5023618a8fd50bce1ce413586c11dae120c0f980d50732023421780890bce1ce495287e1260a03641d185a7046216d4225842f00e608d42f58135278108d65b184eb201a2c42046c315090616d47ea87e10bce1ce413586c11dae169c11a80d9254a07cc2f5865b08420b14668808d09c22d8c1dd905a87330c547ea87e10bce1ce413586c11dae169c11a822f01b2120c2f585b50b665b049e48df1002e0e64210841b058a13840464399862a3f543f085e70e7209ac3608ed70b4e08bc06c81f30bd616dc2418fd5279237c400f800f2d821e043f093051d4e380ca00923e862b179c39c826b03e61b042f585b708e60f642d88ed7092e03643c08787062a10bc20a8091010a02241cc83e904e910563cb8de505724f7a18ac49707b2108420a8411062a0b12239c6c10cf6179c39c826b0d82278406c43998f0216ec2db8a230a6a14dc23d847914de364c2728d1885cf157c2ac8bf084d707cc36085eb0bce16d42d9811706120454085811906060b1414b802b090e10bc589867b2b724d0c58b81850e2a495411f8987219231b46574107a756041a0f9c6c10cf60e64135966304d617ac2dd85b705ce071c0e481f3044205844fe8af885cf0e6413582e704ca0f1410b4399822a0b9a135c2e7022a1b0433d82e708e659b40ac85bb02c227dc2f3800b254617ac2d981170cf61f04b36878504ca4e141cc847527f61ce41358303276e0b1223ac33706ba3f2a239c6c10cf617ac0fa866885cf1b041738dd10cf50b9e2f387390d8217ac2db85b121f6125c06c87810f0e0b9c162842f29c60c441548411062b0a9c9fa42e78b62179c39c86c121f603641de849708420ae4126d3e70621068615a81150622345452a411d8d76375205ec6d11609025604a8b3708ea1a9404a8b37023a2b3c04884a503422cf408e8acf1662025459b85011b8a2ccc2528b27017a363459d40bd823a2b3c04a8b370a02)) (q (ReplayFast.packedGroup 6 0x36c5658b1d1986095c2c980ff122e062c09d811f100d04be76f80450416265c0b18131025e492a4cbc20b12e7012c06a4417840a105c5af481f80960c34a48451592e6145239ec92d103d0086010873c91d30524474473382921cca33ec1490cf9260e2ee971492f7175caa0448983de12222bbc1490aed257631a8c8680bf052402f45418292150229ac7e10a69139e2a984e6839b073496d46cd957e163c366495b84aa2a324a9c1ef1ced1a6e326934e81db1a6c07641ef861a07ba4a7c2610b1e51a40258fa8928f311419f483b82ba421a1f5c3d307d520c649689968f63178c60f472786de305231ec92d24f914d63a995a28a2b1c2c4fe4227844e5772273c25b27f912361e787c90dfa1e9a1c0c38127d90b863168a0485bb093c1288253151507be0f78283811a386a0f7c3030c9a0b7417093f7194a0a0c025959b03dd0b8608b82e10c9a0b7400b84291c3654a42f582b305890b869fb864d05ba02bc9fd42838096193414182650cf653fc181947f05c20b749fb94d92cda08fc0078017077a51e49738d870642137c43543fb86121b52166c42905990c1e3f084f31a650b3631a86bd059a1f8c3c387e101b20c0c1fd42cd859a1af418386350bce1a74938841f07f60c2424b84810466587a1fdc6d506210c1e9528534859b0aec35e86350bce1a7470d830314520bfc11984971dae169a152c0950f6229945fb419597c22ba45e18b8917ea14545f64139977e2e142468bd88227382429085c50d1a12c4089813882df42540b7909f032a119422b8fc5210a10ac7af841d20f60a94214909c854b05bc84f846d2b7e40fa0cad501207e0a940b7909f08563d7c0ca909d2a020afc81f419580a600cc2ee8d9f0bee22f461c8ea303da1dac90f86a904ae31746d5416f832a05bc0d08fc482df06544a3816f032a0af47af8d9f060e0a9615a904882df06542f5816f08b219e43259084832b20ec0ca81171ebe03e481f909d212a201420e907a832b40fc0b787271ebe0a947e28c3f0cf6374418a883b062213b484a909d058a0bdc20e907f20f6350402a856d032a28ca152c83b207e1c9c7af909d02de19ec1528dd1213a4254a8d9501012a107443180bf20f6205c16642a582de1c9c7af903f054a41949879095083a41ec1fd8eb9281105be360909f0e4e2d9c81f816f04923f120b7c72716ce40fc18286c1213e05bc82887bf2d8e42120b7c72702de42747af8b67207e0a9418286c1213e0c343528dc70c765c6c394845708c218f483d86b90d8a03548429099001e3a640fc82051062139c5284947857e427249dc30d1319204602a803116ea47fc40894090e52095c42d87d129ae5a5a393c2b9212a0af444b463d88ca115c7e2843d21090d0e1a1802e8bb3010421e4307a49a41920d0c0470b6230fc2f5830704d61a746e881a088db02a4224c0470fe90a9682485f700a600c4147885b243e0a9442e87f910c6205c2ec92e300f6553431e87d1133106562eb8613213200cc0398dc7080617d402a842f20ca24ec03d80f908da3f1468a8195081648cc45e892f256e0ffca72954108aa142c38c86a5210a036433d86191caa1e1c22492f088db118cb8890492a020ad481f419580aa00cc49d807b01c211ac83281950bea196c05b8dcb210a1154236876b14fe1c9c966493b80aa17d42eb880f103248cc463840b2d024adc2358fc508aa372c842483b885242523b4c64b0a423654aef801f09621da42db87850d7e20ea48ac21901291be69a183628147035419883330026052402281f103fa05740518915052a24ec37c82bf056a0af4034831116fa24943d487ad01a602a43e28d250cb210bc271899b202924ee18282b5014607f4105893b0f5a1a842d384969277004c50c8de905fd24560518333057e0af415a873900d20362051c0450146034a3dac18106c1028e15e8333014602a45b387b510ee2df43d6907e8f6b1ed415e8b6706211ed602287b501a52446488920122f1244690084b922cd1ed60098a19014e24443da89149223029c0098a191222245615a82fe9223029c00b81fd029207c40098a19047e057419887bb0f5a0bdc34b965306c6421c14a84db0dbe127a3dcc10327d2066211ec20b187d0526aa580b7013a00ac14b891129da1ee411e83d302920cda488c2bd00d1242e005802b052e476a482cd5f1e651dc63b89153229a1db48a848ff861a33da433c8671b551d2618a925a86331d2418c945491d35854105873291c71424add43fb9ebe0e1c83d42c187f6057428283b92e0a0b0419f43fb84c6057428281ad25b259aca46804b07f5233e56393271579223e17782c489cf139c12248818fc609c243fca6b21d909c613883ec90d7421c80f4835849e094c571482f879e0f2c5cc481f81a24ba240ec5511dfd1cf62e7869f01d9089624d853d044a4cf22b7c56f198d1cee00a848a8cfb082c324c7332711031e9b288631042216c91a80370c72026422093ad018e142465d4633867e0cdc02295070416012cafd40c3931a030c06a45fb8c9219f20a4c5471cdd001e0038075029116ae00f800f05a2295221fc6331c0a0d9a11bc2370b56429c2fd90e90e7a443c1989109224e10fc39d473d8e7a443a40ac4c514111cf6893904f0bf643a407c951f102a20d439e811506723f7440f83411039207e88c8e2714c2) (q (ReplayFast.packedGroup 6 0x2c73d4a4f80164eba277c00b09dd29360058d9283ef002c0fb464f8016193a229c00b08a529060058d86945f002c9c24a29801638ca511c00b25a5284e0058d189413002c8644a05801637d22c3c00b0b0d27a60058cf093c3002c54049d38016293a4c3c00b19c5162e005858a8213002c084404f8016013a303c00b0c0d25a600589e8926b002c4c34921801625a2398c00b0e61242e00589208daf002c36b48f9801623e23fec00b0ff91f1600587c48f7b002c3de47af80161eba482c00b2451162600585888a1f002c28744cd80161332125c00b049509160058244847f002c11f48678016368223ac00b08e921262b68b4901b11d6e08a8de88eaf156c12a8ca72552016a390c33307d91a8e02a81ec8983130439044e984e61d6a213c179084e4cfc274870b1482109c025930e8cbf3c1c4c88dc907bb025432f83dc8d2f093c9ee46018fee0c4c19c45ff8c6a5a1a267c00b04c6133a239c78d0ea611ca2bec4650ede1d5a206c1ef01a90176a8592552685010634b8f5b05721a5c7ad82bd0016410c34b8f5b0c0215f483990310d46419c02e85ff109241c41248fb90082540423084571cee41bc834904d183a30a442d923308de044c206849d20d51a5e482857d20e6242c7dc846510ce1a5c818490b90ce40c42be90731216219c81882bf20e20ad4821924d20ad242e784890a920b2414838490b88da41a2482c867057e40c2433c84920e215f4839951b20da38e420e9066909310a48364721897e05ba300c1171eb61c8408a8fb90afa41cc07c86008e4315f483981151f7209248184601856a410c02987128afb18047ad86430afa18047ad8c2f0dc710ac046888a8afb18047ad82bd0af9190e08686c10cf60354b6283150572507421084971ba20932300c60120e2190c7dc86c1022a19ec06a81a1062a40c424b846b2a36216c919927320ce1a8e20e906c8c8718048388643206217ac05b888b185e1a5e15a90572e22410a321c64320de19be23195008c8702dc0b7800b2a0230a461784b90ed241aa300c6bd0bce222c15f86010c7f045430dc63501b11806617857daa0240c2295c083034d0f66300943c83e707cc04a43d787a21a8a1eacdb721690f4e2fb8866879303fc87043438106021c068433d867a33b4574433d8a562c6a16ec6971dd10a86392816e843b510c66d41498ff2553204ec2dd152a3352014c083010e00a2026c5e5007247fc43188c512e2119442f92851042216c916821d10922512005c9d3009a002c69382bd013a0cf40a48d76813b274c026800b1a4e0af46fb80b71d0a027472b8f33120a385c35294e31cc20f2204ec9d3009a002c1ea8d268017002c4e9890a8057175ca27400b809a002c15e8d09066633cc015832d1a5e3414262857c809b002c4e9802b0066014c1e9826b29c603e404e82a1009a01ec4078819243e231c6d5832d06850a86a7180f900563a1415083331b7a547c40c88c724b23ce204ec00b07a609aca7189d3013a0f5c08a8d7687af03e401580530066013403d880f1032487c4638dab068700ac19983d706863a321ebc8150e4a36621e9c9d300e64f92150c0b71cae118c9518f208017274c01582970542002c03982c48017002c1e98d0907ab045c59143d387a603e4591800a87a7274c1ea8e6107ae0f4c1e48a8887ab274c1eb83d30096398453b43c980960f5c1e98ade8543002c4e982bd04d6538c07c804b0541013602980330bae17dc02642a18bd60f5c1e982a10792281474243c98056014c019827907ae0f4c2eb85f72dae01ec40788190cf224d431b861d10b21c643718adf1d190a861eb83d30791002e4e983d707a6278400582bd04d6538c02582a10793281468442a1809603e401585f70bae0f4c01980531d4601ec40c89350c3a1c6408a8c60801700ac4f085f700160274150833d007e0a3c0a4885b10be360c6aa8d4b1afa4a143b786cb169e11bc6a3400b80163a841248dd8801719bc6fc89e10bae00ac2fb827900720a3c42d921f10ba1fe400588590c3a30a43718f3e801733a401589e10bee175c1ea83c907b218dc16d8e430c7e190c0058d2b1b564b8c30d86fd1585002e215800a8cdf0f541ec866f0c6e18ec16d82491b9d19be232803913c2175c39089e10bae11941ea83d31ce219ba4f0c9d31d3e3ccc48285dd141237dc01f91ff10be4a144f092c31e7127867998e5708ca2782504c9d307ae0f4c1358e8529c6012c502ce6115bd27860a4833c93a710a4005484984a211949488d9b29e625146dd85610f965ccc424927693a313142f08cf8939f11dc94649c58a4237924e1c3ff117e1fe446189410dde16b497149a7a33647cc3b791f09337131483a421184ce08424ccc253105123d626284c123d11d5e3ab85af21f901c60388a0a8297052c2e3488b8c9637fa400cc4d0212457a3abc5db0de24d444b846dd9bca5af497244178ede176c31d8dbb126e48b444586cb156d0fae378935112dd0536acb83ea827f1a24176413b8bbe23d207fc45701fd04c608a80a2825f15b4add40ff81fe404432d8756823f0af40d640ff81fe11848e4811f031247440ec812f21021774262814c823f25cc07fc11501aa470c8e884612392166c107918703b204540979081007a177405b8edf1dba3b84262876f10024dac8de9137027e1b742588417276a) (ReplayFast.packedGroup 6 0x205477988bd0a4248cc9598b3108ee3ad21bdcd1d0066001c9b98ef3132e5852115c033007a33d2087c001000e3c5c6d98ed5007a13140d2405f8276043c003822b097213147798db300be5852115c0011e2e04ec003822b1b6600f49b981a51de6044c76a422b821e541a09dc011027634dc6b68011000235fc01e8007098a06946b0859b04464dcc6b342238b0215fc2908cb8834b2cbc93092fa827700440008d7f044634f409d8d671ada166c1158d610c72115c59788db246a219449b81a484571484aae822a827700fc00880011afe001c25c813b0945088e00882231ace00441bd83331aad0dee00384b9094623ac4a88011000235fc2ed8d20844700440008d7f066608ac6b08b2f24be088a115c0111aae16042bf8521138a2b4468695df1a920e6c6a687bd06f6167c6344223800e00440008d7f1aae1dbc2c0857f0c72115c59788d5246a232c49b8223192e327c4c88c988447004400384b91ace35b42cd81a51a7a088c26b8d5b056a026c6a141a5802200046bf80072586355c10681a5199233ba086c10d144d088e2c1857f1941026e2c28583081d00460008039044610240088f171d6a08ac21d40118446004400385e10002160c215842d1d8a34b404d8e88885b17844e6803908ca10ec45e88c32466244c7148ea9085a5a7c75d442d8b0215fc290859b19451026111803900021024214842b1d823cd4694843b251e2cc2204c011000e17844e680010b0a16042bf84092d563c5c76a852108ca324c2418ca28813088c01c8001000e171c45e92330812119479a8ec5085a2cc469644098afe10242418c988813161464842238022001c2f089cd083a088c00080070b0a1604b558f171daa148423284771925088e00385e1139a00e400085850b02171c4618f171daa244c232856508ee3c342908c928023001c01c937300023c0c21d88bd24660044757841d1de500467148b311dfa10b468b4001800e00442f08223000200e44e68b3326e63b3c32592710cf23bf42f5808d1bce10747578e29246626da000c5850b06359c25c93730946000401988ed19de232c21084091ab5088e0038011044617842c18d511ada10a420e842b1af2356c04d8cee8447001c2f085850afe088c599867b0ec2110c31b8491090e2f9231bc64b0cf20234215841d0c3204742c1863709062c3c2908f231d76348c04d8e808c6f125c7eb84f30b4a2932111c6c1000e17844e680390cf61d842218ed90f163a543a485c7117a231c9168865129637842f586791c3618dc71b92e104460dec04a8e5303be5aa23a4c0070cf618642628da71daa4bdc27c84d914823b5a371c6c10505148e3de8a8b25fe136429182448d7f045c67746b58d7e1e1433d44898d6a1a72221c5810afe06f423184bf2c7510362f089c2871b171c115d28f1c51004608a8010844716042bf874880231b0400880b70cb630fc33d87a50b02088c115879d0afe0c549da8ccb259a2b32008c6c1071a372c6a096a5087a0044023867b0c32035451e831127be0a9c91f4397897e13146dc438da8fe0c141c68c0503de0354244867b161e0e2c1cb8848871b0e34182947e871b103418a867a851b17ac445407f851a2342003c38d1e82001c776807f0dc634c203fc07f165a3b2a03fc07f1e761df459b8e0080ff001c776838d18763d02003c38d1e82001c79d842d083e179c35d8d311d962cc446688d71c36110c7244007966a36140038d3108425b147658e491c5248ac22140078efa38040038e49088652a446d40078efa38042f28b351b0a0e347a0840d12a607640228e8f02de33ac003807e966b1df459a8e00966f5a347144b358bca2732599c5850afe123c2428be48efb15fc3be848317b20e347a085eb11163bb40d084591b092c3e2c0857f18011df62c2858117c60e347a085eb111606846c28b331faa3bb415e8d310b0a1df42b483331e5e4c240b78e8f08ba064c5874b338b0a15fc5f2438d871a2cb620e8f1c871b0e347654b2b807210ea1c6cb2b1a620e3415e8e0096570e3470085850b06015420488cd11ae2cac6c28b2f08da3bb2595c5850b0601542049233117a00b421dc5dd1ac90e36595843b165a216c9198b311d96045491a8b2f1dda218c4628da9071a118479781130da6107499b4b318b0a160cb4a4b2f88ae5a6a596d543087734c421d8b2b8492361221dc43b096e3bb221dc5850b0218e422b843b20fa236a0a6c2db029a242c2de85c502f231da594c67b0c320f1457c4b279e8e11947b74b2585d219ea11bc097013208da591c46521752c76a808f6296371aa4abc97330d96211442c85f31bc5085610a84ce9633133c9834b178a02006a267c04b0026021c04184ce96270c0c5c44b11973e0dac57449e1a87a2782585cc53163125de3e58976960b0bdc1884acf851e4832565d51b214921ce4398dba9587264c1884307812a094c1288aa08017002c183480180162002089c00b02252afe00592c68ed3002c3b4486b801621aa324c00b0c91030e00580c2957b002c75942fb80160bea328c00b0ca1060e0058182826f002c09b4ab78016457a54ac00b1f792a460058b0a833b002c0ce4a8d80164342545c00b193520ee005883a9513002c63d4a8180163f2a036c00b00d929fe005941a94df002c5af44d1801613424a3c00b128d29ae00593b094cb)))) (q (q (ReplayFast.packedGroup 6 0x4c15b408b878a03042818111011604946e883112ac64c3c00983151a764a2c68089931d6232f41788231092e120480c94c3082600848c08946824b030406c808b8222030400985030fbe0494045877f0ce219cc5a0408b82221b0c06085031a76133404582b5066e0d64097408b860a1f7c1158b150caa1d3c69d86c30ada004c03482bd067e18cc2f68161011613bc21f412f9a76140ca618a0c8223374428180c102220c443609688824b1adc9454111844234040928eb1132608c4120920f0a824f32060c503078a03040978181145e0d7c0884181878a24b41328ef104423404913821902c220c2097c3c50a0605f4097822103020d9a097c0c10a064af40be8dd103de0f144968265062a28bc0ca812f06ba162c67292050cd1162e283830d0c3224b4149833113ee0c8e3a48eee825f24b419c833702c217ac38640c1878a140c060812f1a760d8a0cac1f9019a032c4f18108825f0f1415a83368183140cb4483c501820d64088c2b5067e339454440c18a060f1449696890646162c34d83151ba215b4326812f03b20d9c5a6816102220cc404992bd0a0e0c0c08b875901f2182406084871cfe065234dc3c51a75193669d8d008b1707e406680cb244e278c2c54181925a060493242ad855a1ed2281cdd115bd0e2e2818d8c85b71a6c360867b28fa02bc0f786c10622193416d87e307164bd234dc6c10d360a0a3ccc7e127b51a6e177889687171b040f7838b06220bbc34d477da6ae223a34dc6c10506198444b438b87161d5432686c10d3607bc43b87910506047476b943d20fe0c043df461fab5a187a3a4ca4d266d08de3d687bb12d23752062c0f9046e031235fcc09273e2f2a33acc3d16890c3e33a842b12761ae43f286c3060a09ac34f87b3061d1a7e36884b3058919d636187388c6f486490d44e38d7e123c242841d084219d41868069035a4d0c31b800f01520c2c182805d09c62adc360869e8c6f0c3406a8485084201a49a1841f083a4d1435f81ad091e19d4186830b0d821b14182805d01ee13842718a6f0c6e1a7a35fc485083a1084186804500d2034c18680d5268607f43e284e3060a017234fc1f126ed19d649d841f083a12146738ef68c6f193c4e741e383c62a72318d037098a4372300cab1153a078c55645e186760ee436b45db84de298a2ecc4651c45013e047842f0232042c243804f186a08fa2e3cae5017e2a1a2cfc6b904891616215943e8b07012c51a4581862a04544d88496889f0b8c227869e842b4c049e682148003000458d43d780020f5a246c001091915fe0008c548acb00046f1453d80024b52287c001283d0a7e000829e89cb000491c44d780025b7a251c00111e1110e00089bc885b0004ac044258002534220ac00110a508b6000822c881f000440344098002213a200c0010f4d0e5e0008978871b0004495437b8002249a1b2c3c5067d044608883648427098c1098d4504762c6215bc7dd09c908ae3aa94e6844723d4260908e83c71f4c543825b02d60dbc0f1822b123616541118ab3056e02549b18aa6856f0f0c13396d3155614f455342238dfa088a115c00103c61bf41b7816b0fa6096c41e889503321fdc0a0831306720f041df83b306160c045598095153e2abc54d8ca70e8a247c1eb41e386de05ac12d8aa104562acc15b838d107a0dec0cc809503c63b321c6caa11166387a1bdc36f02d620f444a819902820f1430042b786de05ac45d933d1a6a0e8c48d8141112a1802115c6fd06de096c111ce3b154d07c678f8630834b1cd4245870b1f6104ee32587990879043e1e0882a813728845ec405f88423712008d255083a3442003c4830ad61132001c6770b3e0912000c001013604ec0018011000e12fc1cb96ab1ae6028c6f98cc910b648cc598841d1d75000604d813b0006000400385e10066043c0f880a30456069402f96a51dce115420088c710ca33220d2c003013600cc087813b03e201140008f29034a10f476c41f18006026c019800703e2088c15b8001000e0dec02f841d1e2d0dee20e8f0c856f00040038ebb00be3b12115c001000e37cc02f8dfa83e300040038db900be370a04dc003000e026c25f96ab0856348a04dc09b0276004c001800104563ca469182b71b72028c6f9803f034a3b64054867503e207f40ac850e856f00040018f29027600f40d285d91db108ae0008007056e00f402f8d2d000e00f402f800104550ade04d813b056e00fc1bd80a31b6610ac67a42b780020adc003437b9bda10ac67d42b780be34b4115c42b1e2d026e0038003002200046bf8d7319de118425f8565021e243c01f92331a7a0adc6a1809b084904ee09d811500221afa09dc0030022001c115813b097e04546b9413b827600cc003805f083a3aec598928f0b8d017e2f0805e827700cc00396ab027508ae0088001022a35fa111cb31251e205209dc115021f001c2f08011000235fc6b9805f88c210542b240038276017c33e805f027610ac003822b26e6000c20e810e8007001c11593730b36000c11181131b59088e262881504460e3445e4003800e08ac2cd85e10002000c262837a871b48cc5988d16800733d46e18da71662115c001437b8002001c2bf838d193210a407f8f34821f166c00080071b463abc76284c504460694754405f8276001c02f8d1d00660dec6d9810f26e6) (q (ReplayFast.packedGroup 6 0x50241c3872924e653ac01d809f10b2095c35486a701c21bec0b686cf0a79001e8b884771d0e55ac23084e301aa02a48b68007092d0776094814921de0ad485a96c722e104a6094814924d504a630980730ba2222c8ae8e870d82116422a8fed025245b20a4c61300e60a5c1628413029245c40d08fed0d8239e40ee808b22d904ee023813a882745742e88413111645c2209d15d052e184c03984131fda11b41624419a2da044c36994ca829318e40a44413805a104c20c88bd087510668ae85f7243e374c171846f0831104e01680b70cb639e42d7956b18721a9c20944198f7e44420a4c4570ba617dc13c814910aa23146cf414988ae174c20c86a70cda052449c44199cf2104e2fb876b0a9e0fee37b87410dc21f241bd8e4a87df0f2c0478f89061a03e420f823322aa45c402a81150e263fb21e5c1151fda45bc0478f89061a03e411991710ba655ac1248ff724d642d2001c48300050d7e07f909a86ab00fc4d9433da6062e4a166cb17012904f609e953880e30ad403842718cf2125c3258796846708cc20f8739022a023433c864b0116403410d83fa8467023c217808d0cf2192c33d808b059a045480641cf8b12181c217408b846607bc951808b043615cc783808d0cf2192c35a892d0c3254a433d8487009609c40e7959f27560d54149833d1b110d56b1e8c2a867b012c13894690cb60c0c8c195f5143e58920e7c23301164a8c33d808d0cf2192c3b09529039e0afc33441cf811e363435a821b011a12244c38487085e0cf419c81cf09c212ba0e7c2930d6a09c42b9892d011a012c5bc8c2b045e073c62684190b1645948ae91731e2a3fb219ec2c506060172045c233090e07bc025853b0436196c132808d25461ad433d9529091224b4138933514e6363404583030216288cb3b828380964ddc5898c27087229d465f83ef197108ce6c682f08437123c141821b092221dc18882b906be08ca141c2830f163f52141c491254a086c2478311057208ce247808d1faa4f843f08ca8843712441aa808d0d820a0c7ea8b03280a122430c86790fc225a41e5878b19664c242d383110466127ca428739085e086c5b1833d03e64bb21e5cfd50fc2124404686c1002635d41afc49106aa1ce4178435d81224b3a1aac6bd0bce0d542488e1b1baa0d7465985a704660c4415d874a86bb124435e863505e10d5635e87e10cf501769a184e100b90bc676b867a859f04d42578338852355dca0382e0851f492c9218a54818b0f3c1e583cd186501ee06f810526f25322000c00108524172000c07b1f6e00048318413272e3d642779061051e0a4482c84591b3e22f4463923510460b3c81786612546412ca8980c508d6036424b859b0e710b3e000906308263d6403d8fb70522416422c95248523175c03d8fb70002418c2098f59059e25bc4638865051a0a4481742cf89de0004831876914890a3e00086c120c501ee00090630d8219540009063082601ec27781298e7e045461f867b01b215b4641943d062a1ce46a084ed20fd01ee277800120c61cfc35d863e800304a49cb8f59059e0d744638865103222f490f80011f6e01ec830828f205d0b3e15f902f05e20afc2c641298cb60d7a000c0011eb20af428840018a06418423280390bba365c6cf8249117a231c817921f1032182415a80fd01f6410413c85f71872014c6d58dd30ed601f40b586fd05c6000416387bf2592416444188870132225411687f302520d52000c50320c21194124902f056a41042fb876b1b3e22f490f8dab0dfa00e461c86a70d5209e42ee860901fa230494288c7104648b4277853b1b2e412c31d8097059e25146dd800108591446232858c8a07092428144ef8a823d6427790630c9a3edc01c86710a22418421d88c7103222f490f85dd20be118c15a8609208203f461c80531b56374c03e816b20ca211c964883f0331150615e86708a230afc33844ef8ce213bc33885eb111641642098f590cb619347db905f1b2e15040eec0992d02231c41181dd117a48d490f85d70072118c2fb805318723fdc6d582a30ed607b43e880fb02d61bf4344850f0a2219042204671a05e19347db866f20bd193682f864d20c611842c686558c9a418c32a835d117a231c90f8819057a01ec7ac4655857a4e5a326c6c10cf606841b28c3e8c1719fc4004609856a3fdc820458daa0240ba2a0c2b52081140e15f902e89df0afc8304413857a104a20dc4fb15b1104e817842b011a190c4458fb715fe41621afc2bd20c640bca8082f185e230a203dc0b7057e0ad4830904100a6374c6d5807b00fa095c06f816b0f710d762ee83fd07fe0bc65228d6f08ca115c7db811320b10b5e0a38094845700e4019803f1e8d081e1ee81d12aee173c16b940683f72fa457383711781049e12e825715c50446934841b0c161be2060c1110d86022c0888127061a004c39c8e2f05d2287438380c1060a07ec10387af085601a20cac3c5024d04460458dd1022238bc174848b0e0e1c140928a35078a2d940c08af90bd60a4c15a812f0042034c2a64181878a0724a0e9479064e2d4c168877c825f17ac330849e824b0c0c045811109161f74b438e2f1ba20c541e28b65266a2d2432d81ef0a76507424388ff024a3bfc2c68c2d16162c041b58c5118363164a108c36824b1a243438c171711044631a808a8183) (ReplayFast.packedGroup 6 0x15961808b888a9f140408fc2730fde1c8408f82730fde1c8415e82bf085e120c18482730fde169c43b9403254a0efc1e083b3065a1ce42bc854f266e293c29081110aca40745724565a03a02545ef8bdd1d2e2e6a2a7cae903e636d22a0c251017e0e92295d2cf26de176a175c80928a60baa113c7cd044e499a292c7ff045228da291c2bd06c9144e24c8dae84270574109450da4a21432288c6cd191e168c4d180df0c1a485c48e88b5168a20a45e4450d9ea211947d745038bea17dc87c44ef8b8a180c32744e19b62001a26fd6cb200d13765c08b95074e2e0a25bc30b0e55039e05b80e684670c3411944b182ba144a17dc1770a5501be17782fa803f08c4037400f801e007a253c3bd242507e62e181f880bb137402e42378d6608da09bc23b026d11be199816e884734ec94587950a46141c27884230f1e17b466c400b89fe002a22fc2031579031e22f80c688774eac54843998d5215920c1c7dd073101be120818280cb0194037419d833a219a09bc22f026d0e3e1e3838f0675106643b89aa882701c455843fb8cce15741f7cb6f2c550fae2ab95c6827313fc10d412f827204ba1e5cbdd17aa2f4c1e58bbe87b313cc10d43cb85aa2b9200fc01f014e29521d2c66712ed0e6e06f8345ada2070c3098917255a143416242b18d12209441692ad129a04fc14b82c50c261aba095c7c90dd204aa141c3e5274a2dda102c561114507e62d985bd05624e820fbc5e52b8507be2e58bc883c317d4015413b8d8204ec6e5864b096e49c433d86190cf2023408a8c3f058a395423d8d1503ee01ac509413b8bd604ea0eec6c1092e10ac10d41db87f621620c0c3031705052e5e5830d154104be5ed830d154504a65d18727181504263ea87d1179503a63e586670ee9039e0a0853b03c22452066c7252701032e20a888505d502f62e485bb0cf1022e18483c110ee125a038c0bf0129012631a8e2e804f0c34045808f00960014092878b03de1e143bf859b083a10a463f80271c5e5a1c18695290c3215cc025892d15f217ac33c864b05260b3c6158b79002e0064074823900e100f63438689170d009e02580050f1622042838adf0e2a28ba002c007000a1b043c5892d007a009c1e58049019a032c30540498f161b0430c803d000a009c1e581ef283a15b46e883150a76196c0a54027800a00f42b6804903ba1e143b0943d2d0e29fc08a8026807b00142b68dd100921b040ee878b0f0a1dfc3b080d9062250f417496870a0a29fc013898d1a2a07e410280bd0f8a08fc55b9287052613aa013cff1004e3faa002c04901ce3fd40ee8ff10baa1b043c58761007a3fac36484b90212036438c84ff0dd6375c2b98951000a142425341098baa023c1f58f48807b039c02486c103ba1e2c3c2803d01b20d142798108807b3f947fa943d2d0e148c25780011fbe00f44e841098f1601240738fe50d82196c02581ef110251a41cd95f52c4a121c1d240e78d82186406a955301ce4bc4258852509b60422073c78b0d8254a42cd95a1125a15cc31985eb008e04ec61540498f161b043c281dd02525a1c09780d90c32012424380e705c62c4c52284d9145d039e097878b0d821e140ee81292d0e036430c804903de1dfc2798c7f2c5224d426c871509be06045bc864b01ce046411f4181845e08ec5408338809307bc3bf878b09e631fc2b9804b125a1e149d5959b0f8228bc24385230e2a37c457c80491fd104be3c281dd02525a1c05b86c10c321e2c29d865b062a37442b6812f03de50740a5c3030296042c2438a892c52137c49a414b9cbe121c09e8a45050504be3608ed68253052c0ee83d91c5e1b04a94812903de198451a8181165104a60ee8e2f1ba202dc360878b283a2ca40948619146a1534097414b87b20774a1e878b0f0a1d841f7852303b6454c8a4897d0d9200e40a541db83ba0f641f781411c5e14ec09484ff0a0a025404d81db0b26246c41e91c50b8d0fbe0ee8e2f0e321b043c5865b0ec2000419c84af148a0fbc0f98b1303be012c44082e315a90fbe379915287b31b043c580d9068b012c1a243cb8f160c54283804b01b1009e7fa85d50d92009c7e382bd1e9212e41f54027804e3fd20eec6bd03b907ae4a783f316b10776214808a825307743c5892d061a18641ec89350e121f743bf86d109220c0c29d878b1102478c3bf81ef18fe0c3432d83cb0ada04a44d196270fd64e6c0f58c0887970c3430c804b0a762be41499603059e192c5bc9627199a29120eec78b125a0c3430c83d90fba1dfc36888810096196c0928095060620d424888ff009643c40a4c487143d04a602591d281a71bfc0e14007829242d400391710492034c7f64007800e3e2432181290d82022a094c1491c5a04a20a4c007057a3e22094d16d193a12fc8b940d3a2e2344c743845708c20fbc20c915c800f0774094915d0152001c8b782bb21de0afc85a83cb22e2177c6898e870942118407c80d322da01140a44129800e45bc1e59171057e04a21e5c00722de077435e927107de035420f867b1ba216020eec1dd1fda17441e5888b22ba116474343cb83ba42d47f6824922e1077600382bf22dd052608994ca8253115c743400783ba457430983cb025245c42e9814921de39e415a8a53216a444413b80310c76546c42d886310ba48cc40b87f9000e455402a85f5100a))) (q (ReplayFast.packedGroup 6 0x2f6cacc89231172387c5e5805f17f6246c47e93830806245c481855704b605b42e6965317721eb41e681a918061a2ca3d81c117ce10c4075840e8353017c5fd80d715e22f6cacc891b124622e470f8bcb2ca61ea447e94ab09321d846a98bf30422171a0d3cbcb00be2fec99381d5087105fe5e582d517e5035e5f9804b155e017c5fd835101ae025458b815d04c6302412f817f17961afc4e483a31236247447e92170352304410a856d18062dcc2498bb9174a05e40d341a981ae025458b8c0917e605fc5e586bf04c605740258aaf0aa60e9c5dc82c1291a303c05b95570cea2e94039887082ff035c04a83bf01ae02540258aaf162e30240ae8bf31b7e08449e68f1b0432319c0e38e6281af2fcc0258aaf00be2fec0ec8bdb0b4e035c604817f035230441088dfd044e1d5c60183a3148e2ee206bc1d917b615140258aaf04a60bf406b804b155e2f6c0ec854504a60bf42d3848317ce038463e81b714ae2ee217ecc1103b22f2c2a18c411b99094e0ec804b155e169c5ed825117e6017c5fd82531806120c5f380e10866040c9bd898484a709bc2808a5c83532fcc6df817f80be2fec60481d917961afc0ea840481af0e8c43b40818ac6292202fcbf302fe302406b8af109ee017c659853b0fde012c5578b17012a09446df8a5710ee304452c8bb9074627640a087452e66303c4268a5a80bf035c57881a9181e017c04041a9979604240d480d715e22c5c04a8c111b9a22dc42588af1142094c17e836d06d10bf606b8af1179604240d48b17012a30446e688b112ae012c55782510ac2150c37487770f3e227a0d4c0d715e22c5c04a84f704de012c557817b14ba1e646018bdb0b4e14ec0dc8c43177214e44cc88b7109620b40f38101028201cc0d4417f82fe2fcc17e80950aaa139c27a8bcb0b06303caab9339174a3bec5dc458381ae2bc427e96b289eb05fc06b8dbf15e1139e2aa817f01ae2bc438a8709174a303caab8dbf17950bf60bf80d715e20bf429d8dbf1796139c21c87150e1250445d242fd82fe0bf46e884e781ae2bc40bf858304c605740bd8bcb2cbe3aac1748ba5181e0db49cd42fd8b1e05fc11083a307861afa0bfcc1102fe025406b8af109f6329c49188b91b9a2f2c17cc091254105fe06b8af102ba012c557825f02f6319c5f98073282e247490b810501b6133a06bc17f1812139c6078f37122e4ab44ca8bcb09ea2abc12d82fd1ba2304417c8bf301ae38ec5d286f50f4606141b392b5052e174217cc17f1812139c607899517960bf46e88f37123a485c48b92ad09ea2abc0c4836f174a0efc93492b51722037c17c96f717ce02dc2088d8f14862fcc108890885f30be473e44f589ea16ee1848bca8b6715445f944f582fe30242738995181d139e31a870902fe3024b4387a90fba1fa46088bcb0d7e4e6c1d183a706d616ca238d679179505fe0bf82fd03371fbcb29417f9796096417e831518222fcc0cd83a7177205fc60783710dd2227c37e836882ff0bf418a8c1117e6066c1d38bb912be1f3c12c87090fce13d4a338bdb175e2e94601817f06d6100c1f388b711ce120c2488be7155e10cc238419b85fa0c5460887cf04b20f9445988b112c2255c27385db06e2066a273c2fd062a30442ae8bda85fb025417e8c1109ce2f2c2dd8ba506d6258c5f945bb85fa304404a84e71796373445788a1116e212c5f9946704a5139e27382fd1822025443b83a307662ee40db85c9174a16ec453884b0d622fca2e4c4e70b92176e34a8c0e8ba320245c845c985fa304404a8e9717e5139e60484e717e5171e1848aae8b7716ec93444e7812a0bf4608855b049e139c0a38919254e5ccc5dc8095028e0bf4608824f0b9a2e945168c0f0b871fa42ff42fd812a170c17e85c7179659c41e096210c3615ba2e3c69518122fcc202933b06d62ee41b4d46717490bf65f985c91812303c04a814705fa2e941b785c7107a22cc4cc85d085fb172460487e1181e170c04a82fd2ca22f2c1b485490bb6300a1b4d5f107c50bf63aa93fb06d2270412281d105f9176e0c28c0f012a172460487e10b861d4c12286810f822abc95a836717220a5c40492ad115e59445e5837113311746b288bca8b93303c04a8bf30aaa051c9ad891b1232248c41e92a71172387c5e585c7174a1734b108bb9155e06dc0f38bda8b8f0dbc34b45c3812a1c543848ba5181e05ac1b785c317962664459883d135e2fca2e1c715174a1c2404a83c10b8621dc60445c3981e0dbc0b5878926c62fca129c095182215845e5825317720f1cb9992cb1bb916ee18983211bba2ee22d9cba5151e2ee21a1d46111321652112c78f000a1e420eacbcb2c4a150c0ea93fb174a0dac1b68af112ba303a0eac351047208ec0ea81d1180616cc5788343259e4c1c28290d9181e2fcc1b68225174a100c50045b386e20dac6078857174914e6a338ba506da303c263c7dd13b1069e0d380730686041406d823e842330443e6825f0b1e14ec5ed857b0ae2376c9b4891b123a23dc90b85bb15e259e460780d70dd22e941df85cd2ca62ee43d587a90e8a31bc2638211016e16cca3944c781f2004c0a08161098e119424c94af0a7227f42238be68b77057412f853b0f9a4da448e9217077e33f405b96f70b67037c1808b908b4f01c45ed458d9e622f722c5cbf30b132fdc2c0c66717a5) (q (ReplayFast.packedGroup 6 0xc0c17482e7056a18140cb869f0f5e1c140834197878a331a05ec4870cce0c2424880bd036201fc5e78beb27b2096c181836b0d0e246c48b84dd2b9620f49568e7d07a6065a2a5cc852afe30922a2cae5012a312463a8c232c6e31c22a1c0eb017a433229cc33d108607ea084c7d902122f3228cc0ff253d07be2dc81ee8a27082443b44f782ba030202cc30900b113d64f4959a89d30bd415944e78412192209ac13527562c7a146c71d0e461c9427240b3812e02cc4b341dd812e51446cd411d898a15f205ec1b10cce4e7c5e7408b800e39d42708725017901fe025881f15c9002e6b48407051a222c04688971ad2101c445808d083a0a3416d864b023a0774360867b0016022c6e8846b012a01fc231855f25d9002e6b484071116023436095290c32139c33d930f160a13a4235930b092e1d4c00544e99ad2101c445808d083a0a3416d864b023a077403f84631fea12fc976407f9fde455c8ba9113216e3e2c03f927289cf007c6b441dd822e35a4203864b03ba10ac242808d0cf1133636287f0897b12bc19b449588523632238cb231f8d10ce3448a2a847308e411d8fc2882b2b7c00341879a2a26340c3857687c308b4443813e84a70cf4344927b26621c4412943af84ba098455643a58d0e4a649d9436da28e141a1b4d41909990b0634487d10d5d0186214800680b30b045f8836d00be01641b480950b8615943eb8ae907a2037c5f689f9038601840db8bb107661bfa1b6c56506d22a5c1608ac700be0db45e94369954e01641d28368874f34fc94043a580be320c1da83c30fae2ba412b87190602170c5c483d10d12037c64296d10386174c5fb8bb117da245c48e8745255a0dec90b88090e060f4c082436997e20b062748bf700be1f2c16084e917a6162427f848313ba2f845f7854b129a528a160c05f00b22ba404a8877076613a45fb824f17622f4c0f983a480b30da4166805f00b20e8c1d382c11ba22a9c5fb8bb117e21d1412f83eb17a50e9e04a836986d236fc5fb436d869e2a9a1b4c05f06022e24553942b17a50d462b18bd286871bf41b78b5c821f1d4c087431d9dd6113a17ec4950435078e0f18ab085f7256c5428fb485cf1d443a7873a810f057413182fb147e021c18e40b38cce0ebc68540ab815602cc24042d595c62a1c4498ae684a72b945778c8915b908ce38f85f32815089e12c8b7b1051084608292170829079e5ce8c8d17d1075e34387d728d5075618490cc827b06dc3a2853c817b1194811408f98ca452a01ec4f90e71007e119830d0cf6009c248861903ce007c3ee8735287a5a1c2458221074600f43258e3f061204f40ea808f03ae2d5a047c30d0cf61f740f3808f00964eac05e41d7804e142a0eac30d0cf6079c00f80270fba1cd41e28220827b0c3433d8619007a0c240f3801f0916009c3ee96870c9638fc39a822107461244199812b8a162d5a05ec3030d3d00f6186952903ce19ec05e801f13c217ac01387dd0e6a08841d18e2f09165a1ca1e84910c32012c243915b1d4e4fc401e83bb02160464540833b2756566c12581d7124100f602581251ba2045420389112035007e186867b0612186424884870daa08440e083030612009c248804b0a0e00f4132801f021608fc09e8a7a807b1074186812b0096141c26481e7011e03e432d8095007a0b9c0ea927b103a3bba0ead1751f1607548ab4211861a19ec18480270922012c28383a314121c5426c8adf122227ea0f3c4290465075601986ec838308840138d3a834f012c56f419b878a5aba0bfc4fb095d035e02a900680bf04ac06b8af100be2f2c0bf859d09fe1c2c95c800681d712440bf405f8b8e017c5fd80d715e205b40758bf3028e093c095817f09d230445ed855f10ee0ecc5dc9733036e0f34422840f01c2120c5f3417f97b603ac5f9855f03b230240d3830902fd0666954973282ff30245ed80eb17e6157c06b8af1028e093c0ec8aaf0b4e164c48c891d254e485c93f81e682572f6c0758bf30abe035c5788147049e017c5fd816d181e0b545e5812b18121e242ca936312320dbc9538ba50b9a2ee40db973303ce3044b108aae8257303c06b8af117e6017c5fd82d517961bec0758147049e05b4095819910822594ab99651182104ae06b8af117e6017c5fd82d517962f6c075855f049e07640bf8877155e0e8c1e083b30b4e30440958bb882ff035c57883710b7503ae04a80eb181e11c404a8bdb01ae05fc0608c110336035c04a817f018230441a880eb181e2bc41b58ba503522ee41d3870b264e167460441a987720c84ac291fd0eb905fe06b8af104b202545ed805f17f605b40e08c110f9e06a40bf83e7181222dc45888ad12ae2fcc2ae821d028207545dc83b904d2300c3a1849b2cfe115c28c41d58e8a0f820e0c09517b60c5460485b3087105fe06b8af104b2025402f8bfb02da1f3c1f388b3116e23f445681a9181205fc5f9853b0ad608746018141097a55642498bb914722e920d4c90d17b505fe0758c0f012a13fca5b40eb80be2fec06b8af101d605fa0cdc55d17e503ae04a80eb03363022075c0eb182206a46e88bca8353035c0758c1101822f6c578805f17f6387c21c88b30a7e23f46018513295503ae06b8af104b6017c5fd8bdb02da56642ab89231172387c5e583bf01d62e941b78343259634d2075c0d715e2) (ReplayFast.packedGroup 6 0x3d9419880d51eca0ad416d8591006d03567cb80a31e9600e416d80371f0210747cf80cd1f25028e05181a1004e03541738045041610f442890e285cf06847b280412c8e3e7a051c0a3004e1b0406c41a183420b9c23684571f290b9e16d80371f02028c7cf872517b9028e38c82db006e1ce40518f651c4a10747c940a3804e028c02082e7034306847ce42e79f3e131418787190de6160402f42db88523e5a13fd3251655030eb56814b04fe01a41868d150d82129c3ef8305041e0c3c185820b016e121406182db05a22b0436b833885b70c5418680c10a2109fe18686c10a8e1b0c06a826b06160da43c983050ea649d405b814b058a09fc14b8f2715462e143cd8bbe85b3035428642d787023cda168c17902962aea156d50121710a162a98b8885031fa427e886884ff030427b930084cb0ef43ca426182d6087210ac6a702a5076e15a817d1415054e32e81da819f057410a4037a29e054c13085dd006e0104067919508563e6c15a819313be43d2067c0cf02a7098401b804108ca118407f8fff233602a422490c1232a044c215918f02a63e6a130d1a10d8200dc02080270cf61d8413082f123461c6437942618d8209fa01bc03704c23e6c74e82b521ea0cc489891a30636465420e917e806f43041328fff050200dc19b42818cde466a132c02704ca1b04a83827f803e19ea132d1a1047a466c23080ce84c310ac8ca4221828e2e22067d5012181007e360801f04420ba406c4037866204cc01b820b12e655a201bd0c11ffe033c61490c1006e468c2f191ff10b648d425c918f15a256ec8c3850908b2381c16d911c819f3ffc8608249234100260048093252a033a12cc425122d094e47781fa832b2f245e687fb1785052e0ca87ed029602440eac48f18162f243ea830d00e649ec24281d4829706543f6830d04a6052c1fc823e82970c340ca82530d4a1fb40a5815d04c64e6c2c28a7684a710ac242801b032a1fb40398007018207ec6b888ee847f10ac00341958fda123c03981950c5e12142158ef70e16006c1868007060a08fa0a6c26d029908fe3668ec3019243c431b9088825f123c3528073060a0c2c09741d597922ab44838be480c70bbc03141c1817e50b20d8c74514b5032e1e880ca834f282c19882ac83370a5419893a0832f282c19682ac8303037c1cb853d11120d1c404416794be12d46ef85a882c70c14a854149927a4d0a092c507000d04660b381691005045e0db822c822b1bf41c6410b93360102083d35f000103e695e84af28da4bc2075c6e9291502f686392aa80ff0b44328404f85ae2b92025cb2b256e3d22013c07f0612007c01386130c6a045418182bb057e1d640258491022e03e436a8b47281e1284238404b8922012c18680eb04a60252013c04f004e0c0c18484910096066c9bb807f004e0a5c243849100960c34075809524f60cf40fd855913ce262a027c117058a0c0c08a8309004e013c05e81a7032d02f60138491009629a2027c027052609fc1818115061202f400f94c3090e01fc2488117009610bc00381a718b64af40be82d9087e058c02791fb26ed013e02584870232042c1848529009e16fc1914027817a009c39c40bd861202f2062c6f5084902f6248807f018a463405e804b28d22f241818260818b01fc05e8281018a012c2489469020e04945ef855926fe1a241818b94824b01fc025849128d202f414080c5020e4afc9bf868906062d0a083c0950ab60eac1f740c580961244a348b5126fe1a240c040bd861a03ac03f8095017a031433393ea818b01fc04a80bd00962f3c5ef85590ef610e41d183dd0192548415a96dc817b124418694a080ff0524025819b024a01fc0cd804b024a0c240a48115061a07540e08491142a096408380eb0096066c092830d0b161244a508309018a39cc2a88161028209940ea8719021619940d881c7047e059405e42598096066c0928149061236340eac491061a16341b880eb1dc61b520e0c14907460c24025819b024a03120a4c30d060607540e0825b029203aa0eac30303820c242488bc90612012c0cd81250922096413083a303aa24b493d81a921e10986248830d01d6263c5c741d5a31230320e0c1150612012c0cd812504ca1244025830d01d62b8c577830304c22b74344898f26fe0e8caf2919c83630c34075804b024a124403f81b10a2a4ddca49866718e506c606486671a9d066e18481150606065e18680eb0922012c4d191d3003e121c99692090862065c5e48be512da26d20cbc25b27364f8c5a58bc0820f0454132802709224b9c2b8848709f21d7a062c491061a150a013c1971982588402584910f82041c0cb810b0232066ca348e2f0fba09140e0870507460eec55f81b106760c0c14a80c50cb6009c44581150922012c18680eb03aa101c878939f190a2e0a062c1970f8238bc3ee824503820eec08c810b0e0a2afc083804b033606c419d827f2c420a545aa968706062a541d181830cb214ec47c84310096124424380c516ae43c45224281861a03aa062c30d01d6012c248939f018a2eac3eb9469273e152c2c9891711c22cfc0db8b6908ca15120d8c1171191066e3ee80c1078a330411241978fba1f04398872f00960afc312862b05ce114c31e828503360cea083c10705021f041738730820f007c71782810fba1f0408b804b0232))))) (q (q (q (ReplayFast.packedGroup 6 0x13400084170afa3d8a026c65b168e48447b182b51ee63d247bb80970c7600e42ee865b168e01341628587023a496402088bd02b60cb47bd45879eee196c5a38001082f0cc41998f7b082e0102026c613057e3d8c908804c8afb09247a4456b88b2469a293c7d91c25135e2b08bde863315ac52341198d12037c1e8825f27c6538464296d1044a245c491807500ee4ab496488090c76025c08c809f813e06d4452411989ae103c6d5811910dd06d606f81b485d7014c18c41b5836e06d417543198c76025c016807d0bd2203c409922d10b2194c18c8d0a89eb15545e943e5a2d64f8c3d1872c84fb036ca7041dd8df6135411482248173156c9b3891912ae4a9c48b88a112461f341e694b51bba06dc02d874524a602e43bb86cb04fa102420780dd03b9030e02f93a7116e20b40f981008093127c1e283c10a0a13e41d18049018618bc242842b219a2d5c2938b61003a59bc71780c3093e0f041e2827507761f741748e83060a530c03487070e0a0bd43d78a9509ea17f46c54049893e0f1404a83bb0782141400e83a300920adc29d8b5700be157c2be85930fae246449192a711720f945718bab028e4cba2becbc915de43c4b19456f831e47e22b2c6ff26d10166185805889eb1b0434844d9857a29b20e0c251038106c61d481b082131a94084422786e2089a24fc1390add0be627d82f885fb0bf400e42f18d820bc2244c15d0e650996211826485f7062417d445fa54a007209cc1390039108e18a801c87b30f6400e43f3803a108a1f4c5e1067d0f86398869e86970e8c32f42078746081a1a4c45f187d0c260ae858c85eb219c2ce8a6485431b142cf421b8436007208ac3cf022908de1e8834906960f82117c25504a210f2112d4db2ded07fe7df800683d70fcc4a7830903d506766068bb715de1f2c64a416780b22f0a09dc4af206903660d183e903fe09d2046c2a11f81007e3608618803b0234215808d085216c409d82370f661eac3608619011a036427c8e2f003e0c442b281670f224bcc2b9822f033a00743258a672c062be20cec4af25ee0ce20b3c6c109e9007e36086190602007c2f58661093e03d4181401f860216c406c8e2f027608dc3d987ab0d82186427682c5111e0aa400f879118fe2be200fc08d027616c411b87ab01b2141400f84f91c5e089413a819d07461e2c5ab85b1003e023406c87190a0a38bc1389117138e08ac32d84b514be502c0b385f1103a43c2138c00b12222f4a112c7b30f560304002800b044a2f4c2c38d6e81b31b0406c85b1027608dc17a84f506021b0433085eb0f5609c217ac6c105e2036404685b1027608dca94861909ea0b1414b8301054e106c38b8adf09b2244486742378d822c9450980d8827716c411b86c10c8e580ca1e80d9058a0f042ca401f8b621b0461f8dd10622122400f82370b2a0b1200fc5b1187e15f415d82f50c9604ec93a856d003d0bd636085b1187e3744188857d05ea15dc046457d8b621b0461f8dd10622122444b808c8913145447986c10bd60ad4505869d001d0236360867b0d821b8c0468d8d01b21e1c1e082718d8254a42be84890c320c0c188827101ea52142088a6a8b6739647f644f587820c4226dcf37123622543e9836f02d61fdc96594be85430a84000440987a2037c20444518a423434a1885c509b632b46ca8451151213d2184c25d0611169e18a8c3e85b303fc8f54027804e18020cdc02705b1002601380088027004c0cd43af804e0eba09ac0130269078e01381e2830f009c0c34239802608e216ac02705a90bee01382fa8053004c01442fd804e0bf20d4c0130351104e013841283d7009c0f5459d804e52b2147c027051d0a46009829084e3009c13842f1804e0bc2103c013040d0c1e01383068b2b009c582409b804e026a2c8c02715850ade00982b683e7009c0f9458d8026397204ec02701390b7601382dc8b17004c8c042e180260b82068c01301a11626013930e8b0b009c4674583802621aa22fc02708bd13b601384ec8b03004c86c457d802617ea2bbc02720fd14c601385308acb009c51a424d804e093224fc027093d157e01386cc81cb009c0724557804e2ae22a8c0271c8910ee013843a8a97004c34c454780264e8206cc02701b115160098a8c81df004c0774543802620ea23fc01308fd14f60138c0687f3009c1fc4527804e2a4a268c02709a10e8600983a08a2b009c4c645118026149a27ec02714ed13de0138ec289bb009c64744cb80262812253c0130e1d0fce01383f2802b004c00a44a1804e5a8a24bc013143512460098a18890f004c50b4453802627f2224c01313c503de01380f68623009c1884275804e09d2220c027154d10fe0138ab2887b009c5564439804e2a1a203c02715410fbe0138ab0877b009c54e43ab804e2a7a1cbc0130b9d0e360138a9a8703009c5524369804e2b221a3c02715890c8e0138aaa861b009c5544309804e2a62181c027092d0b9e0138aa28027009c00942db927e4db210ac1470439045e1da91fd0985013e0278bd281cf0f3408b40d588b6119c97e40a392e222f423280390bae09ec57b8a4b0c2a0852020cf8101463d2c16d803701aa01040738f991f2e166c7cf8725098a2fd41738c8316ad0b9e01380a303e63d2a0d0c099160e076431c88bd118248d49428441169e142426540d581aa) (q (ReplayFast.packedGroup 6 0x240b340c38012030a0f5c00905f9017e004805e83cb002414141d5801216520e0c0090b2106f60048588836b002427641a9801215da0d2c0090a6105d6004824c82c70024669415b80123cc20a5c009062104be0048c20825b00245124123801232aa08ec009255e0c0a088c00908f2577c2b48302821b037c12b829e81ff01c421f40fd8012017c5ec8b8505ce27bc08c8ae481ef14f45df40d781fa55e206ac009060502b62248360814304e4178409987220f1a03dd0ab17b9008e01180d522ed01a606e810480bb30a485d404d86125542012c0ad01ed008e29d80d508b611748b04019adc6409a004c485060a0c2c247800917822e0c2038bc9177e097c00c8ae300ba24744d48bc280330c2c004848f17921214182802300d2101c12f8bbf17062f0414b895d108639f45e688870fa6247c416936908ba4ffa004c023091e1214182826b0d721b14004801900d20a5c012815d15760b440ba83e8804b0ebc04a804d071a0e0473e88850049013604a83af004a485c44293ff00e22f4473e8b848033002424783af090a0c145f2843d171e2f64026807b116e20b44738018809b123c5ec8305171e10f42428be500460c2c03482971cfa221c41681c1012a12c416892b08013123c1d78485060a0c2c026809500122f9421e8b8f17b2017445a807b018249ec8788c0d035221d45db407b875e0f9c41483df0f9e302c1d1849f1819017690b88e5003350b422c94c88013008c2428305288e2214004838d070201ec73e4009a88e485c242830527fe00249cd8459004601a414b8485060a1b1418586c30a7200641b58e35140e3382004c04d00461a94242830500122f445c28ae50d1e26542d489331042017410f807b852e01a202ec02d1c6a2c1ca64404d891e0ebc242830506161b0c026805d00f60264012921727fe02fc9bb809b80921ce204cc1d917ca280c5c78bd901362bbc34781c100ee209495688e11cfa5034a6493d7025a191405081b50afd01ee0ec807b171e303404d918d13e901ee0ec87db27aa2f7c5ca807125de0394a39405d83b2123c1d78485060a422490b88b51b9a009418284852112209495686a5187e008c247826b00121b0c3608be5171e2f6404d807b1cfa29f47aa84350cd65532012c91d0fb64da42ac84f48047123c242830b0d8601cc048842b029602540118025009b10f417384390ef64f544ca83a3087e127c1f740258d860c2c242848f00e60244215814b012a008c2af83052112485c48e87390abe4ddc0ea87db2aa9008e5e0840717922efc07080230fa61ce45e6401995ce210c56e4009890a026402686c30d8201a414b805d0616006481295cd0a320024247853b08620b442588eb703ce4ac41d18843060a4c9c5c14019809a138c012400980ba0c2c04c8069090a013436186c1204a573428c848f0a7614a433b86b9086249042af826b060a1b14150800901fe0f84382801913a60694100833a80bb02640348297090a013436186c1187e1464218805d00e20e040388843060a0e3202ecc3f090a013436086c30a32409433b809900d240ac7a985dd021a0624135830505423f4402e80d716e9043661f8485009a1b0436185190862409429d848f2b9a0264034800902220254117810c822301242bd410d861603fe0fd927b15be164c15389172bce0cf2004c0690d8610bc00481628133013436186c1029610ac73a810d05b10136097826b009a1b0c07f80992a023f4207fc6c30d8254048704099860a013411586c10d86586c352824907fa3db44609355250a42a43df8983219501ae85c917b04923fc2026c069060a0c2c28a8c3f04d61b0c18786c50d722f741568bbf090a1b0c026837105a22b92026c2b3135a46440ae826305ea02947df402584d61b0c61f814b058a0c14360842f009a03fc0128fb2809b1b14242851511e609ac2f78057251a0a8425980450b8a01ac1ad834906690096b0d80ff079246d48bd91cf00aa115467591f10cfa0d7a008c1eb2e0a157a004c47714a2004420f841d268a2b44088400580123e3c01280050b6100960048f8f0b623e447c584bf00123e3c00e858f0ec200947a4800b037a230c4a089130ace29c40f2800100820ccc7b189d7065e3dea012c0091f1e169c00e40099f2200247c584bf009a3d2401c80091f160dcc460928512fe16bc012404d80123e2c08e81311ec6026486b4009809a196c5a38b1d056a002208ec11d0246002615f800882470ad408ecf630002048c7a4811d0bb1048e7b18001009a30647c5404d8246115c7c28113009a3e1a091c09917a50136026815b08ae30fc11e8f8503b200049cb80570246011c7b1924f1839056e5e9804d8976013400040999f223f3c26284bf00023e2c4748006809b19f400340099ee63e342fb82790bba0b140268131008e4e5c2368f8508ae18e404c92d1117a21647c886cb0d923dec7c3845725a2231c41c88bd246a000400488e324dd026608e8000809b0b147b98f8d0bee09e42ee865b168e013404c811d00020cc47c88f7b0d960ccc020876f12d618e436e8f8481333e347b98f49009a0b1c32d8b470bee09e42ee8d0712e222f445f9233243e48d43fc815b1f06234c454897b29ca3ab437d86870d525034b268885013218e493784010e8e09fa0adc41d000d04762628f90809b3e447bb865b168e) (ReplayFast.packedGroup 6 0x1fd400e820b02ba02a40d481f101f9043e1d98c3f0392130c3d4839f0eb630fc0e484c30f520e7c19f804525250306572801980be030400c810f024505161e0849e810302044a689752745048e5778ae3003e2bca087c10f0872048c0018144824703045774019818200640018aee8033048c00c810f0872051604a8f2d15e9048e060866715de000c57a40198fa210e408780c1029e006456b82470289006600187d10872043c00c8adb048e048a00ccae9000616c421c810f00e230fc00c414f821e10e40608ad31612000c5869129010225d438d8ae88033157400c414586022bea087c0c108722bbc00185b115ea199c0878af3003e1f9c0a58ae3024e2ba42ae83fb074646744af8695063a2bac18c8a7f15da126c8ee859b23ad043e087871901822bbc0018af50cce10e443b8ae3024e053c8ce814506a6120c5734145828a2b7a0a7c48305a9043e0608aef00062bd421c83a3077e2b8c09383fb15d103060a7843904be030457a91bf0cce02f4310937d0d0a1a0c1808af515c6243439285d5134a2ba437295188183043c060815115c6145c57441518602053e21c89a5021e097c3eb8add0d12188457a814b078628f4576853f10161594570410f8b1e1f5c21c8071187e03540a781510cce2bd404a8aed069e2b7407a818115e605540e0858f187e10e403880d5088e111404a8559003a2ba40d781cf1b4a12a46ca852d08ea043c13a41cfa6b210e20e0c01d15d2141c0d7d1fb0a42346a0c0c49f07464e7c1e08ae282a3163c21c8c3f00e2035400e85c1012a2b742ac898b05ba03d448c88dd08d210c411b414f812a10e4038853f0fae06e48968151029d05562c7843900e2035412f8797080610440ee8aea82a319945fe8917120614fc22b93170a35053e21c80710a7e142461f858f003a15cc8134145837a5b720a1c13104120cda091c30115f9044612e83e71166258447e883d02da4ee4b3a881b044e52ac2e5805500ee1854205883324ad02e605c81431371016e9b3891912ae4a9c48b88a104be1f5c3a2805b296a5ccc9298ddd0752491c96b80bb0242366c18b887b10f220dc4a0814f0dde04449cc40b9a6ce2464953825f01720514b9941118dfa0f3c9b3891912ae246c4b08895107a245c3eb836f0fee3884a438343269a1b2c09080770c2e374c437886d106e250444681510de20c7c1cc94b48167165c48b92ad123e248c344937f285e1f5c65b83892592202401680b306fa0dfc20483d70302063c38f8377113636aa04fc6150d0a54ca04bc3311699014e4048053012e00b404f40a1847e001203cc2510279008e1e787032af9007eb49859b1b19000e00f859b0ad216843f080a10d1a000c3c1807912ba12941ae800d09060244482844b09de008a03cc0a1003e15a403c83152b36120c2264003813a000a050d651013a01e400f859b0ad2168418a80a12b3625742528091253a4dbc3fe823d203a2f4c72d967681871b6c3c740a18186594404e8079003e166c2b485a10a761284050901d04c1030e04e83bb02a902860068580813b028400f408f9ba6014c4944079803e166c2d087e12ca2023c0d7943f035a296415e82c30cd20cfc19d80790e720eec36b8bd31f7e33740889208811f007c2d0859b2ca215a418a80c30246147c04e8339067e0c8415e9623011e2ba2091d5bb24d21ff44dd84aa8187007c2cd96510ad2030c28f800715be1a544cf84aa8187007c2cd9651013a127c0ff409d803e59442cd8315074633740f98ae91b6a4b7416187390b662dc41b480c31901008e00f859b0fc2073c8c24003803e044469d8002803f007c3ca81eb003f008c18a8c3f0f02196c3f0848302724c141ec801f1d4e12dc138809d012a017c1e581fb07f2042434380e11f59008e98482b30246008c3f0831507820eec61f82b715be4af498c8c5f05422f4c80992e503810ace091802307820cbc98c8363056e2b7a091c7e1062a048c61f800a82472f4c027800108e62442011c7e1062a0a5c1598483260a0adc1e083bb187e027456f93190a6a28a40118bd3012a2b94027826102461c9c2a48c4a85670f040de42ad918e23044329285055a36ec8bd951b21750ab6565911485431e34590850a84c30c543e18bd305422b92091cbbf02461f645e98ae5028e26b41308c4e854302540a38bbf2c820f8c091834718d6149a11bc1a92039060634480df07a208dc0c0429f8d12275214ec2bd0856044c1ea87390c622fd2089c23f0856086c14e84e1053e1c9461482492a02088c99b8b5b08ae044c8e3429d847e10ac10d829d053f4244614429d807e502caf98acf0b5a0ae443090471a72440a141c4710a6e118414e90b684cb111406a4219a026590436c8bd2838f558c07c41c580be3be408483f92a2a07ea02bc1c500ae01142368364838b0f146e8814b04ca0c54211849f0506071c0e283f1043203542b6868d27be521414b82b5047605041b242198506127c0a583150432480c0a082ff290a0a5c11dc55f2826168a0e3c111188d07160e38dd1038a08ec0a58265283a0bfca4282b5034a482c2e2832b053d099665e826525c90a7e1e2858b06690a0e04380c084ff1e5c06a427981ce221a041cddd2e660c4c55a4017835a057c243400d801a005c041848684d70b8c0a5424d85d604fa10fc4ff19ad059e34384328013))) (q (ReplayFast.packedGroup 6 0x1ec17c84a50d122f545cd86fb02e601e452b8bac80b701f40a58a5700b501f60a580ef0172052c5c780bd00fa320c04a85c31712073c5c58dfd171902f605c814b017a07cc5ca40bd971e02f407540ef8766016a075c0fb186102e60a5805b970202e40808add01d6007c140842717162dfc5c7805f01de2e541c6805b2cf2025202dc7450f9a1c0c0b983cd1c7a156c653866300b6245c113837b0bf21352075cb8101722b7408080eb171e017c5ca838d162e02542a08b84820336fc56e40b981722e540808003171d040607d80b9028a2e5205cc10101722e3cb3c807c817302545c0810100be2e3c1d489db01720e32080c05f025a2e243e58b81192a1fbcb29809481f72e4c0a580bd817a03ae03e8b94817b36fc060838d017a37441e08dbf0fa6025402f81550b9a2e041e681b71712070c48c92a70aaa57e429280fb0add03766df8a68817b0f0497982311ba236fc3f18095071a001c12f858f00be05541f2847d0c2602f41108000817b08fc19883f3058901f61c68b93029602f4075805f0312097c3e6812f025a070c788957f1236246448e87a111fa255c90b89490d56056405b96f702020374039803300fa2aec407817b24662dfc5c59273279d0566043821307461de2097c15d02f22554039827d099d03ae05e8add00be097c3e6858f003a3cdc48d891d12c2252407583e5000e0b5c30b861500ea01dc4ed812f29461ab43d18683083a488411d9158825f017c096c667170903ae02f8f37122e0efc3e680eb025a1dbc0aa92630b9a1a9c38f8425170104b679b891d129224644ab87cd0d561ab439287a1050a183a075c3bf04be05542e68b810e8a472c5c440bd812a052c0968b930ab6097c3e6805f26ce027c48b8919123e22844ab812f17020ecc2e68b7f0dfa2e24374932101d602f43538767022903ae02f80eb171a3c1c3df82f92d7504be2ad87cd0e8a0ea43ab92531c7a37743bb86e718f104b60ac812d15ba276c5c083a9017104b60968701025d05661d985cd04c1055610e8adc81df0e3412f825704a22e3c1668adc81af178c8ff885f250a218c410885b245a0b6c67f94f329f2552406b4025840205840ac815d035221dc6e88c8307da141c3d68025082203bc1208480804b05740d488771906141c01282b5257a009c1808dd1028202ac0aa827117e10556055802700be097c50f8667176902ae5d48af5181a136c6094025840206a41f687ad0f5221dc0ae8c830a0e00741808dd103ea05840ac842b02820b144e9858b0156519c86f81852abe242c54480ef004a0552055c297004e542c3d785bf15f259ac16380ab219e07e4134827195de302c4f58ba284d3017c10a826195ba2e4c10ec4db16fd07e602f8b95181a03941a241a983ea08040b0815d085605040a58491001606a4162829713a606f42c184f903f106a60a582b50026124454481650016017c0ae8141035207bc8e984f9021208720d4c14b056a004c0ac815d0662002c24881f502c22b7ca1e848b14aa0e7497281a8848f1fac5e1416382c644ec6b88c8a848315ec2b884470a8901260249269257a0cc41f941eda3ee20448db406d848201b4904411d8ba607b2036c0d5023a01b201cc01d22fa3fd48b1803900950906b0d8005256e0ab400241ef80be474c5d081ee83433fd48be8249217900e6463882300720682004cb11001108d658b800314ae2eec02f83ef1826025410bc54117b9083e605825f07dd082687291f7070e46da005c11109fe13cc280859b0412030402f83a30906000c2d8820f06020714333800b17863bbc4c08be0838b017c21f8bcf182608d45f5400b80be15743339027038a002a107c3010795082628084f309fe04442d2859b0906000c2d8830100060f2c8098ffd24820d2c225922f089a16f42da8217040d061e0de8ade822330fc0ec84ff060213cc280818717a6017c08480c117863bbc5fa8bed088208d40884187987e0824279850111e6061c13484ad0a3d061e0c38131054e225a104c301187e140427f8241041e08242858d6f15be558c15380f884830e8c05b84ff09e6140461f81d900be3bbc5fa8bed17862ba422081092cb6044211ec40b126217e430f423b926228c491986e5263508de06f94e0844f494c4ff87570dca21f2040c7cb0cce158c04040b9836e1f2c2ad80b8842b188c0e1420b898a12ec8d541ff800601240c1800303fe017c084809523a61374105822717462fc45e4816b0429089e02f81c31396246c5e18b99107a267210ec21d297e2f22105c2b500064af409241ff80064fbc56f41838006225c14b81bd0306050402481f995be08ea0c1c89703aa06f42158429036a30fc04a8003003a03040d4818315be4ddc0008471028e30a20c1c429000600740c182e9023a17b424b41f3876e127a0f8c56106a10776128824f0871073e78387bf2d7507269ef80d48383000c06a41a7894e1842028c5e900a2015426a401382fa004c07681a6832f1a8407a96d8815b166c236827e814f07e40569563004101a60be819701da151a026cdd300d20a8a023c047014e013203fc07f05a6125a0d7c10f13e5019e0338a80816b02d42c041819fa6402495d938082ab19642f6839682a30efc61f409d803a02742d8406780ce13a20a7cc3f0247011413383bf16fa144c3d68301024609042684123808a) (q (ReplayFast.packedGroup 6 0x21dc641803f0116017c0138121000d022e43b801d1ba2320c0ae805b00860a1c094805f004e0aec1cd8025199e1dc4606403f825602140a5814f007e0a1c43b801d0eb247fc43088ab113a044c5be87ab0f8e099c64183db02c205040ec805b07a20c4c1a083251a02114c41880930a76045402f80070d120dd404586130576451c06b83ad07621d1430f944d09c9022e2d9808b137d04560ae836d0049044e0898115010a05140a5845f024e21dc24a861300b60c4c09f8cb102a20b1c43b84950c26017c013868925924ab44a1922301550546783805f012a009c2998689299a2e8c6058aef180206e4086413f90ee1254309805b06260a1c57c85bf0b6e04fc01a805f012a009c055829f1746302c849810c828b044c097c2bb02530a1c44b4113822a0a1c02182c52a1610bc042814b10ee0a1c02182c5012a08bc02f8297022a04ac0a0805b024e044c0978027073604a2097c2870086052c093812b091650f43f493ab07c1045609782bb0256050402d808506260a1ca908325028a052c0a7887708be035c08a814da5e634ecae740d78086010401f814d0f7e46647fd91972236119406b414d9d16388c07c918a828b052c24a8877024e0db2097c287138e010c16282af068204ac02d80852a420c94145886310c2231444e814b07b621dc0a7801d0bda0e5c09f8115008200dc097938f04ca3a2c6cf413f8fc618f2097c043006e04b41ba851d0e4a09248d2412d808200dc4be896e82570214143833e824f062403d41218736333a08ac05f00860a1c2a8839b2375044e02f8043050e044621c839b15dd0216197808481eb1a54668408581ea02146148cdd044503d6214808502a20a1c02182c5010a33740de814b022203d41d18cdf025503d61dc8c3e819b037c08187d10561021604e808508525404143804306aa17948ff8863118a03d420e80cd000220540d040f59b0220541fa40cd808630a4a8080f5050e0d542f291ff10c6231440b84c1019a256440a820b15a246ca066c4c102de467c25c80cd20ee2b4483c40f58a1a3d345688f5c810b30a45ad82491ad5010e04880850226010c07a830104e621dc1df8483087503d607a80c100e602840428003021f120c77c805f07f207ec0e28109024e199c1d340f58f86021608980850602053c07e8c1d10ba1fe4210842b003a0ae4161808b021d021604282b90226052c21080d505ba03d40ba85ab26ae162c13a824a82270b0c089410f84864b8c73a40ef84ae03ba03cc6fb02da01e2082c2d321a5040602f810907f2094c93d40fb804e333c11b805e81df0f4406f821081d71c7c21240e381be1a241e887cb075203ac0828825104e4ab44508425081e255c176816901c503ae1d480df0d120f443e5807501a6221c453897507ae0bb4071d2470699034e425822d03165cca05ec30100b500a621e8dbf1792017c24f80b9017a4ac447d88b7105a22cc44a8ba302960974605801d06263574114816501a60254afa928b064e16ac0148def1a1e0e5407189e9000d038e00081df0205034e0ae8523157502f66df814b003a05e421b40b9887a36fc5e4849f1816017c14b80b9029606f45d192b111f622cc44a95ff06ae0c4c0b282b905de2aec34995f481730a5c21e8dbf1792097424f8c0b00be00740f288b3112a052c0de82ef05c62e8c95882b5221a0d5c8a890af258208a49e2407d887a101c999844080f700d40a54053880e10f427e8405088101461d789cb181a302c5d18bf10dd23d0a01ac02d1b7e0302016c0c112ba017c00c8035005a303402980510129014e0ae81ae80a3302c17c8bf90df61f2c02d868905f22fe402d83d107662fc40e7957d180100b601a805b00a20de402d805301be097c0e18225042a538464289170c764b8401692ad10f604fc40b8e4680a7043c17c83b308820c3404381cf012a37f4191405186f2284421f80df04be034cb688225042a32141da85d30c764b840388872806b016c34482f900320f4403e87d7006a2ef45ff8a11182610fc37d80df04be070c112821529c2245c164802d06f601441c28171081d00d602d801900fa1f5c34482f907a200d44f28bb307562eec0e180df04be089437d89170c4232141bd876500f500d602d80b901220be401a8095211a1d143eb868900a6097c10783bd1e560452029cabb02ca1f5c344862127fa245c49192ad084a02f406f8225042a0e24204827b0596014a05ec55707dd00d63a287d7012209541d483eb036e0ea42ad825507a2329c9c589171232248c45092a71bba4fe40f48141024200d470e8165081e1024071852e81730244136817910e22aec0a08095054a329c12a819880fb1a2404882f900fa05e455d8095054a2fc46068c0b176e2fe437487cb11bd01f617c8bb7181a10f45d180df0e8a1f2c34483d11816280c5fc8c57022a123448088ad11ce22144a4813f259226245f8829b05320b2c37484a3279e1d3416496c30c2e127446c8a3080f7037c3449367299a0e2448b85d30c2a4ab4450824d2591006603d80190a020be4048854f00fa02d666882c480fb01f443b83a30a020244139800d05ca016c3f7848301ca4c1429d8b17187e025402f801f0c2608d405a87d1058210c44a683a514920e0203ec877003e295c0a6407b803e000c02d83d115ca2c5c241809501ca017c5ef82e717ba) (ReplayFast.packedGroup 6 0xa47e340a7805242ea051c0291ead027e0148f6c813b00a47b5408b80524282044c02921b901fe0148f6680db00a4861406b805240ca034c0291edd019e014903a80c700a481c4037800a00dc8a88fbb10fe0472022c02f08561ce40178089057202440a5823f057a0a7419785ed014e2b7a01cc02921b500be0228063056a052c017800307460f1404d83bb052a0ccc196809500d22d5c03381ff00060004035804725ca53c46b79209098a00e2035c14b00060ad40e440638e72011415a814b052a0ccc1968069035a1052022c045058a052c153802f00060e8c1e2809b0776060c04a818916ae018c033d2b1273e15545d580f716d1018e014805d0c9233745414045858a052c153802f00521ce400183a3078a025400392b11f7e15541ea9327179900f601490bb214a3f1c31d962e805f01140a58063001600bc4ae83a316ae00f4245943d056a0cb414a806905260ccc20e86290472019c2af814b07460f1c04a8f6905a601fc24b83970f8e1b7c24c806b21e24e7c2cc8b991dea2f12035c001028e474a017c045056a052c03194f1065a0a54034800b00a2052c00584fb083a00bc033c3b927ce0352017c3a316ae017c08483c7060e0a9404a837900a600fc958939f0b322f345e78b99178a246c51d809f0dd2405c32e86fd11fa1d0401794f51121018e022814b056a0cb414a806906663634172841480a32b7c028404580520e8c162804500c613fc27c814b037a06940da888f16ae019c06c85431d7a15d43fe84b480cf13fc1d18b5709f200a409d833a80c73634022405d8052586c238841d00d50116162804500da0ee40a581bd105e0754031800b05561334045833b00ce098c10181871e8a0172045c1bd02ba022a036cc3f008a052c00584cd058a0aac44781d5034a0f1c0de822b0bda01b419783a101a2057c045c18700a101b641783c706760e3c02e8329048a106c56f406b8052001435190b080bb00a4083805c80c300a47b687251ee1017601490b92176429485e8fc70002028c206404580520b141ea80452e0a061c5798c13217642f44f8876d041a42da022c02907aa2f3404a805f18260fbc7968bdc808700a48514031a17e00a6045809d050e00a4022833b066e00c40219501185214347a68429041a3e942908579000615ca022c09d050e010c1628031000a00a40228c1d10c6231420e8061029203549a1830101ea0172030c04308ee3d346d4405d9b8a061a022c043085e00c40148043050e01b4a80850d1e9a166c2fe80d508f627a419b820d0162537201dc2590b3100c604e8031083e00ea018c06100620a1c01483372a0201b427087390ee640843b991fb041a104a01dc03b00c200c40148007057644f478991ef235e0c6c880403b8062010c2174031883a10a4036950100860a1c1628031008a19f4244959d024607f43fa8515037a06d405485431e4e13e40c3403180620a1cb0d91ff10ba1fe4a80806100da00a419b803b1852017423180cd097201ac8f0851908a24092066d1f51b220824106857b031202c61e081fe80d7118c77284b90ad603348d8405d80860a1c058902a807700c4143961b23fe21743fc8863102e216c919950100c201b40a0806b03da3fcc8ac805d08b212e401d40cd88a246a2045c06d0052022a058d02d03010186a80805f0cce02c4036802900860a1c19b87731852092468d8d8d00c20c041df83c100b600d404a843f02b6093c06640619b1a11841248029050e0cdc1d1814b01a60aec030841f1fb228cc0e38ba681a7017c39c85b329262f340019608818f0aec44b40b1825e00a41438337083a0a1c02182c52a0202c4036830100be139c00582a70cce00c4ac58863102e216c91980d508d6092423080c71c7201546ac823d1e1601aa063c02920163f9c7f084df0f6102c602f95010cce01b4273814b077e0f0407f80312b16107423080b129ba4092058ce3929ba4012049c1b701a5022e0a18c3e810b223c02d403b8bca00c401d81f680db0a1c014833a80a3157c013803f80be00fc0288b98807f017c0288195179d00a6042806d050e0cfc099803f0576024c0af802906522db4170402980da0a1c042803f0c260c040458093067e057405880430266057c00a81eb0eb20a2c42d805f04ee2be466f80c70d8e3efc27e918b07ba000c0148a7922d5005696782bb0602127c39b96e51bde005436b828f25ca086c66f87e7240e0862049c08b007e0c0405880930829031e66f9677185100561948105002902c6214806c812718d4036408b80da0c9415d803f010a0a1c19f8043085207ac86f862d004203e46148b632bde1284144406d807e0a1c02182c5054e0bdc15482ab111e0c040428c2914c204ac099808b02be16040ae806d259e462c0f5842f0bda30fc103847f038101b61438043058a057418380950266050401f82a7111e06d4042819f091227a40d181b303a202c436b87c703d625740058197099a1d843ca806d00a6017c95881e70aaa44b4abf80c703ad022e1438043058a0a9c447808b050e271c1458863118a010c0058093025a244401281830aea3c1c1ee40938016157c0f5882f00be010c56f90f10e32127c9f180c9122e154c20e809314be035c0188fa681af4e0411991b3073246c2049c02529b9022e39c91d4807f044c02d808500860a1c095815d0296)))) (q (q (ReplayFast.packedGroup 6 0xb84009832f078e0264787400b803a00340078009031209ac15f82c305761d640d6815f02ae004431686270116005400583371a764efc7df8145141e04a466f400b802a00740048189001a0afc15d800f058606b43ac808b00220504b8283a3065e0eec9918fbf00be025408492b109fa1554705800b036e2eaa00ac01d0012062400682bf0576003c16181ad0eb2022c313862d0022055cb8292cf04d61334009832f078e4c8c1d080d907263efc07a84cb14ca0512009c009001e5c14967800d00620f7414880d92aee0b82008c009001e003416181ad02ae0aec15f826b003a109c39b80130746004415b87dd098e14ec53281450041004e21382c3035a055c0af9705057e005419b4011ae0a025400382a5035a0e8c197811b00fa2e8c7058b98801b003c004801104de003400d82bd1b8a004c15e92de802700240088b17060e025400d829500060ad4135800f04de003426c80ed1af6004c15e81ad119204c40a0852b031204ac0a582c707ba00dc6818fbf182608145dd401b80120044137800f0122583c05a401380120e2c008c26b003a01140178011056a00a43ca8009001e0b94009853b0012003c17281410036001c02f8109007e0252014c02f02c6002400782e500220ad413580130282006c04a82a5005200fe95884fd26b201c472d4029801e001a008c0090122003c162801d008a010c05c8761003602540de826b010a00bc172815702be0504008835d085e586c01f80d3014e001401482ad1b3d00fe7df8555007d010e00780090036024416282a5012a06f41358085005e0b940ab815f028200441ae842f000e00fe201805f02124ac427e936926b2245c05b88e108fe32d40f3402f92ba0022010c58517e2382c5e1400f88520024048818900f6048c280801d008a010c15a8021007e14140178293001e02540298047083a3834026930701ea34ec19c861102fe04740798d8b1eba411405280bb011d01364f480af0b0100fe945812a80430024280801d008a010c1498021001f0ad427d818900f6024455d8087019e0c240bb80ad024e003a010c0090a0213ec282805f060e0254152804d00a600fc9588fbf26ce246c48c892311fa255c45c802117322f345e28bcf0dfa124c0b984d303622f1c24c82df1755013600480430122062403d80c080870024280801d008a062403d8091058a02140de81a5008601340ae8364809b002404882c50a02062403d8085008602e400e812300be141408484fb012a014c19f814102be067c24489e90346160439e805d0366074c08a8fbf02d215543f581e713724ce40709313172e2eca021c0090a0213ec282804302ba0cfa021c05f02120c1c04a8053007e4ac47df931d1236246449188fd12ae22e40108b99179a2f145e7849303622f1c7838baa805f03fc991832d1a75008604a939f1b9a370490a400b9c2626e45e4400984d600840058007005e0aec15f826b0042002c0048adf020a2b7c77780f9028900be1358021005e002c003402f84d60084005805b0012061c56f82c5028604140be801323da3bba010c021000e00241358021005e01440ff805702d20352017c14302490086004802f00420afc30981870abe017c93d80432b96107c0b3806c804300240c3805b058a0a5400481870abe016c135805f07f22b7c93d81050042100c9f1891711c232d40fd89a10a9603b40ed402f8012061c02d826b15be107401088968013002401784ff000d00be0048007001201cc09c805b0c6a00bc24f826b09f2030466b802f0ee214ecb1381cb028207ba004c7c31b1a18d409c94f100be09ac02d802f00e6030427b90f10abe4f8c48e9217093e0324004855309f20a4c15a943d0e32107431480db01e2269c281861d125e487c0269105220e1dbc87940f181e2195c9728cad0f6d03c606490f10aa60a4c14a80f1004a04d2078c295067204dc257811d1eba144482280a50216091c1e9836b2339036e2af826b01ee04b406d81cd020602dc09982cf07ba15ec1fb40c1883a0082039c13900b618d4017849f0f8601cc003805f0c6a034c09c80a701421c6410f841d23a6137433380d700ee0782039c63500b609ac0a4943d010a04ec6c681390c6a00bc24f800909f20cfc25e812f004a15ea010c293056a05f40788295020a056415f8a0103b603b40d3802080b705c402d8003047e01cc08780c080b705c411f8adf05720b0c02d804502e25b7411f82b900e60404210817482e310ac6c64121a7560482045c0a1014e022c01489de806f0af401b405b8856086a00ac01500b502b6056805a8027004c02d401985c6006201ac2e3006900b6171802c80f70b8c03d416f85c6073a0b4c19700b5002e005805a805300a414140fd85c603f204cc09900b5003e007805a82cb00a45934159889e016a0aac0291645054601483d48043008402d414b8b56016a0a4c4eb00b505160148e7e82874ad402d413f8356016a09dd48500b504ce2a6805a825f00a425a412d94aa016a095cdef00b504a65b6805a81db03b402d4127a3ca016a091cd0f00b504861718eda823b2d4c02d411b8052046a078c0f100b504564f6805a822700a46db410785c6242a082d56300b503fe755805a81ef0bfc02d40f585e6016a06cc2d300b5035e01490b081a700a485c40d1805242da066c0291ec102c6014903c8153) (q (ReplayFast.packedGroup 5 0xefc3d580ab124a025c1b3400f831203f2002c00b0012302c501803504ae037c0c4805f0d120af41e8800f03b237446068011199e2e8c002807700ea004c5db81af0662045a009c6fd00be1f4412b8745084a110c2878825037e06ec33393f30205004600496530f560efc06f805f0d120a4c4928d010662431405b953701f9003e004805f18161f4401a825701be1a2400e800f01ba32c45d19093176e05ac08684430706032a007c009012a017c605803501be1a241e88c0d001a2e8c74b8bf0801b002402f87d1257a17345fc8079176d002e4ae80092cf20254117809b00be1a2427c802d00b20a940a3800d087a10fc18687d7263a37f448b89190646002c953816f2e660eaa006c0092cf2025404d802d00be003410a834f04f60462006c00901be59e41528059012a08bc02f868907a230345fc87cb02da00347288ba30e06008c09e8c0102de2eda006c009181a02540a3822f00be0ecc2379093176e06743b180e2801700243f483b30e6a03141d540018012000405e818900690006004800d017a10ac0048001029e002c1339653077e00940b087ab0a0e24249078831271e0194278400b801e0b1414b800b00be1a2417d801301a6063c00895cb0879004e0048001001e053c1628297003a004c05380a9083a035c28384c929d6174c0aa9233117a012a009c009012a002c0c78011087a009c1f785cd0e4a0eac4ff843f07821f8c97982310092141a008c00900160bec04a805f0d120e6c06f8809199e221c2e680e7176d003e0048001029e0074002809f083a01fc2fa8061002100060048001077e0cfa000c00900160bec04a8013001e017c00e8001078210642648017028e00545f8401786aa02c4354841d00d617d4a7486ed2466037c45e82b11656040a000c355003a586c04a80130016003c02f868907a2005c0538001083a051c06b83ff0bea015445e88bf2a561fe41cd94e51406054c606401780160bec04a805f003a064c0c780b10d5210740358055002e0e6c7518667087d005e004805f0d120f4421e8c0d1816333c06f871f0b9a04f45db40138012002c00782c500be1a2400e800500d2028c07d86a9031a06442e6801306ca099c1df833500820d6408380cd002e4f8c1cd891707de0eac075843e802f10f45db837d01dd004e002818d00be02540a38013002b0e6c2204013887a424c077400f81a6027c0c98066801b002405e842b058a002c007800c802308ac04f81650055003e00496790fd20482006c0092cf2025404d8059054a051c2bd80628017044402f40098012002c58b826f00060034007826b057e0b0c15d813f035a4b3c00b815f01da) (ReplayFast.packedGroup 4 0x232003c009077e025402f83a30f96001c333808107563254220400780120efc5ee8bd3009e1ba423740058012000443b83bf017a295c001801908560b1414b806f0b62002404a887707460014003859b01a230fc01981f10079001e0ee805f0d12000c0c78007087e2ef406f82791011001e0c9818f03ba017c00383ab01d20b9a003c05f0d12037c040880904f22eb2002c42b012a000c2cd819b013a135c5e940018012007400082bf0576003400580bd00be1a2430980390112001421e843f0eda187a002c009003a000415f82bb001a002c0448039000e02f402f86890c260f448b58c0d000a1d8c1468c0a801b00241e087e3029a32c4061400b88520002002c6350003002400080bd003a00d40c48005087a1ce41f781e30b9a001c08982b5257a0c3437d800b002610fa005c009075600d421e825b00be1f5c344803a800b002402f800b000a02f401a825701be00040038225190a003c05f807108ce37441df80b31a06056a005c009000a302c05e803504ae06240008007199e002c15a800d1ba20044606400d8012017c06f868907a2007404a800d181a004e1e0814c8017044c60540058e7200060048001056a02f40058035031200145348026800b002401a81890016017c06f8257000a089464280b7001e199c03896531ba2))) (q (ReplayFast.packedGroup 2 0x54430982c10072253433380931759001e02f87cb0d12028400382c121161c9438f8667085a2eb2005c05f07de085c5dd4007929a250c425882d1142203404183aa800b00042808005057e031a002c009000221dc1df8095017a1fbc1398a57003e000c0028721003230fc003843f18262fdc5ef8071028e) (q (ReplayFast.packedGroup 1 0xc04a8007087e2ef406f81b718fa02fc5ef40078012000443b83bf012a017c0028cb30a76117c08f80bd07a2295c00f80190906093c072800b000e) (ReplayFast.packedGroup 0 0x900020014659853b10ee02f41df83a314ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37824 : (runProg 6 (evenMask 217) (s37824,get4 s37824 0) p37824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h44 h84 h86 h88 h90 h92 h100 h102 h104 h106 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,Z6990,(R u1 Z3 1)⟩,⟨Z710,(R (R Z4296 u22 22) u86 86),Z710,Z710⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5408 u22 22) u86 86),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2621 113),(R Z6231 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3538,Z7149,(R (R Z167 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4724,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R Z5736 u106 106),Z2029,Z2029⟩,⟨Z2806,(R Z6479 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3722,(R Z7390 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4987,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u100 Z2286 100),Z5968,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3036 63),Z6666,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3884,Z7703,(R u79 Z555 79)⟩,⟨Z1464,(R (R Z5315 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6096,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3212,(R Z6818 u92 92),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,(R Z7029 u44 44),(R u65 Z29 65)⟩,⟨(R u15 Z728 15),Z4352,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5451,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6280,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3589,(R Z7176 u92 92),(R u1 Z213 1)⟩,⟨(R Z938 u20 20),(R (R Z4788 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2096,(R Z5803 u102 102),Z2096,Z2096⟩,⟨(R u127 Z2852 127),Z6526,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3763,Z7462,(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),Z5047,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2326,Z6014,Z2326,Z2326⟩,⟨Z3082,Z6690,Z3082,Z3082⟩⟩,⟨⟨Z602,Z4040,Z7730,Z602⟩,⟨Z1499,(R (R Z5346 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u104 Z2495 104),Z6134,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3238 63),Z6860,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,(R Z7056 u92 92),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),Z4512,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u33 33),Z5604,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2717 49),Z6338,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3635,Z7245,(R Z268 u22 22)⟩,⟨(R u84 Z1012 84),Z4857,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u34 Z2154 34),(R Z5848 u106 106),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6591,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z459,Z3823,(R Z7629 u122 122),Z459⟩,⟨Z1341,(R Z5095 u106 106),Z1341,Z1341⟩,⟨Z2351,Z6038,Z2351,Z2351⟩,⟨(R u63 Z3125 63),(R Z6711 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4120,(R Z7808 u44 44),(R u15 Z634 15)⟩,⟨(R u90 Z1539 90),(R (R Z5365 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2532 113),Z6162,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),Z6898,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R Z7115 u92 92),(R u65 Z116 65)⟩,⟨(R u15 Z768 15),Z4648,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u34 Z1941 34),(R Z5656 u106 106),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2761,Z6442,Z2761,Z2761⟩⟩,⟨⟨(R u15 Z309 15),Z3680,Z7290,(R u15 Z309 15)⟩,⟨Z1075,(R (R Z4940 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2229,Z5922,Z2229,Z2229⟩,⟨Z2966,Z6619,Z2966,Z2966⟩⟩,⟨⟨(R u90 Z502 90),Z3860,(R Z7665 u92 92),(R u90 Z502 90)⟩,⟨(R Z1388 u92 92),(R Z5160 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2367,Z6071,Z2367,Z2367⟩,⟨Z3177,Z6749,Z3177,Z3177⟩⟩,⟨⟨Z689,(R (R Z4262 u22 22) u86 86),Z7840,Z689⟩,⟨(R Z1628 u24 24),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6203,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u127 Z3293 127),Z6962,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,Z7007,(R u1 Z12 1)⟩,⟨Z714,(R (R Z4302 u22 22) u86 86),Z714,Z714⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5412 u22 22) u86 86),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2633 113),(R Z6246 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3543,Z7159,(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4738,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2064 104),Z5747,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z2815 63),(R Z6487 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3738,Z7415,(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5008,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2295,(R Z5982 u92 92),Z2295,Z2295⟩,⟨(R u127 Z3050 127),(R Z6672 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z565,Z3950,Z7710,Z565⟩,⟨Z1471,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6102,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3219,(R (R Z6824 u44 44) u92 92),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3394,(R Z7033 u122 122),(R u65 Z34 65)⟩,⟨(R u15 Z735 15),Z4368,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5463,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u100 Z2687 100),(R Z6290 u122 122),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,Z7199,(R u65 Z227 65)⟩,⟨(R u84 Z949 84),(R (R Z4793 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2121,(R Z5813 u102 102),Z2121,Z2121⟩,⟨Z2870,Z6571,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z423 1),Z3769,(R Z7485 u122 122),(R u1 Z423 1)⟩,⟨(R u90 Z1268 90),(R (R Z5076 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2330,Z6019,Z2330,Z2330⟩,⟨(R Z3092 u44 44),Z6695,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z613,(R (R Z4060 u22 22) u86 86),Z7785,Z613⟩,⟨Z1510,(R (R Z5351 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6140,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z6873 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,(R Z7067 u122 122),(R u65 Z69 65)⟩,⟨(R u79 Z755 79),(R (R Z4596 u102 102) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1917,(R Z5619 u102 102),Z1917,Z1917⟩,⟨(R u113 Z2731 113),(R Z6347 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3642,Z7268,(R Z273 u22 22)⟩,⟨Z1037,(R Z4887 u106 106),Z1037,Z1037⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨(R u49 Z2920 49),(R Z6598 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3829,(R Z7637 u92 92),(R Z480 u26 26)⟩,⟨Z1350,(R Z5120 u106 106),Z1350,Z1350⟩,⟨Z2355,Z6043,Z2355,Z2355⟩,⟨(R u63 Z3137 63),(R Z6719 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4132,Z7812,(R u79 Z647 79)⟩,⟨Z1553,(R (R Z5369 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2536 113),(R Z6168 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),Z6909,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z7120,(R u65 Z127 65)⟩,⟨(R u79 Z788 79),(R Z4664 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1948 u40 40),Z5698,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2774,(R Z6447 u122 122),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z331 79),Z3688,Z7299,(R u79 Z331 79)⟩,⟨(R Z1151 u24 24),(R (R (R Z4945 u22 22) u86 86) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2236,Z5947,Z2236,Z2236⟩,⟨Z2977,Z6624,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z517 15),Z3866,(R Z7676 u92 92),(R u15 Z517 15)⟩,⟨Z1393,Z5166,Z1393,Z1393⟩,⟨Z2377,Z6080,Z2377,Z2377⟩,⟨Z3188,(R Z6759 u44 44),Z3188,Z3188⟩⟩,⟨⟨Z694,(R (R Z4268 u22 22) u86 86),(R (R Z7845 u44 44) u122 122),Z694⟩,⟨(R u88 Z1646 88),(R (R Z5395 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2571 113),Z6212,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3297 127),(R Z6974 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z7013,(R u65 Z21 65)⟩,⟨Z718,(R (R Z4309 u22 22) u86 86),Z718,Z718⟩,⟨(R u100 Z1796 100),(R (R Z5416 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2645,Z6260,Z2645,Z2645⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3561,(R Z7164 u44 44),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4752 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5789 u102 102) u106 106),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6492 u92 92) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3745,(R (R Z7429 u44 44) u92 92),(R u88 Z393 88)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5022 u102 102) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2304,Z5998,Z2304,Z2304⟩,⟨(R u127 Z3061 127),(R Z6680 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z577,Z3992,(R Z7722 u122 122),Z577⟩,⟨Z1481,(R (R Z5324 u22 22) u86 86),Z1481,Z1481⟩,⟨(R (R Z2475 u40 40) u44 44),Z6110,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3226 u122 122),(R (R Z6828 u92 92) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,Z7042,(R u1 Z38 1)⟩,⟨(R u79 Z743 79),Z4440,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5504,Z1871,Z1871⟩,⟨(R u84 Z2691 84),Z6308,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3615,(R Z7229 u92 92),(R u65 Z238 65)⟩,⟨Z961,(R (R Z4797 u22 22) u86 86),Z961,Z961⟩,⟨(R Z2134 u106 106),(R Z5821 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6580,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3794,Z7585,(R u65 Z437 65)⟩,⟨(R u90 Z1322 90),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2342,(R Z6027 u122 122),Z2342,Z2342⟩,⟨Z3114,(R Z6700 u122 122),Z3114,Z3114⟩⟩,⟨⟨(R Z617 u92 92),(R Z4086 u102 102),Z7792,(R Z617 u92 92)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5356 u22 22) u86 86) u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6150 u44 44),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3252 127),(R Z6880 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,(R Z7081 u122 122),(R u1 Z90 1)⟩,⟨(R u15 Z760 15),(R Z4608 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),Z5628,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),Z6416,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3651,(R Z7278 u44 44),(R Z295 u102 102)⟩,⟨Z1063,Z4908,Z1063,Z1063⟩,⟨(R Z2211 u44 44),Z5869,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u49 Z2930 49),Z6608,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3842,(R Z7641 u92 92),(R Z484 u26 26)⟩,⟨Z1361,(R Z5139 u102 102),Z1361,Z1361⟩,⟨Z2359,(R Z6055 u92 92),Z2359,Z2359⟩,⟨(R u127 Z3152 127),Z6727,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4164 u106 106),(R Z7816 u122 122),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6176,Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z6914,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z139,Z3506,Z7125,Z139⟩,⟨(R u79 Z792 79),Z4684,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1999 u40 40),(R Z5717 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2781,(R Z6460 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z343 79),Z3703,(R Z7341 u92 92),(R u79 Z343 79)⟩,⟨(R u88 Z1158 88),(R (R Z4949 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨(R Z2990 u26 26),(R Z6654 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z525 15),Z3875,(R (R Z7680 u44 44) u92 92),(R u15 Z525 15)⟩,⟨Z1413,(R Z5176 u106 106),Z1413,Z1413⟩,⟨(R (R Z2395 u102 102) u106 106),Z6086,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3196,(R Z6763 u122 122),Z3196,Z3196⟩⟩,⟨⟨Z702,(R (R (R Z4278 u22 22) u86 86) u102 102),Z7849,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6218,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3316,(R Z6979 u92 92),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7023,(R u65 Z25 65)⟩,⟨Z722,(R Z4336 u102 102),Z722,Z722⟩,⟨(R u100 Z1800 100),(R Z5436 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2669 u20 20),Z6272,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3579,(R Z7169 u122 122),(R u1 Z201 1)⟩,⟨Z934,Z4764,Z934,Z934⟩,⟨Z2083,(R (R Z5798 u102 102) u106 106),Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R Z6514 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3759,Z7436,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1254,(R Z5038 u106 106),Z1254,Z1254⟩,⟨Z2316,Z6008,Z2316,Z2316⟩,⟨Z3071,(R Z6684 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R Z588 u44 44),(R Z4024 u106 106),(R (R Z7726 u44 44) u122 122),(R Z588 u44 44)⟩,⟨Z1494,(R (R Z5341 u22 22) u86 86),Z1494,Z1494⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6122 u92 92),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),Z6835,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3420,Z7049,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u79 Z747 79),Z4456,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,Z5596,Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z6320,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z249,Z3619,(R Z7235 u92 92),Z249⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4832,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u34 Z2144 34),(R Z5843 u106 106),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6586,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3811,(R Z7611 u122 122),(R u65 Z447 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R Z5085 u22 22) u86 86),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2347,Z6032,Z2347,Z2347⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z6706 u122 122),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4098,(R Z7803 u44 44),(R u15 Z622 15)⟩,⟨(R u90 Z1532 90),(R (R Z5360 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2528 113),Z6155,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),Z6890,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,(R Z7110 u92 92),(R u1 Z102 1)⟩,⟨(R u15 Z764 15),Z4628,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u34 Z1931 34),Z5643,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2750,(R Z6432 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3668,(R Z7284 u44 44),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),Z4919,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2218,Z5882,Z2218,Z2218⟩,⟨(R u113 Z2955 113),Z6615,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3848,(R Z7658 u92 92),(R u90 Z491 90)⟩,⟨Z1381,Z5144,Z1381,Z1381⟩,⟨Z2363,Z6066,Z2363,Z2363⟩,⟨(R u127 Z3163 127),(R Z6736 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,Z4188,(R (R Z7836 u44 44) u122 122),Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6190,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),Z6923,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3522,Z7141,(R Z162 u20 20)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4708,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2006 104),(R Z5724 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6473 u44 44) u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z353,Z3716,Z7366,Z353⟩,⟨(R u88 Z1165 88),Z4955,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u100 Z2276 100),Z5962,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3023 63),Z6660,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z544 79),Z3880,(R (R Z7684 u92 92) u122 122),(R u79 Z544 79)⟩,⟨Z1447,Z5188,Z1447,Z1447⟩,⟨(R (R Z2399 u102 102) u106 106),Z6091,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3201,Z6785,Z3201,Z3201⟩⟩,⟨⟨Z706,(R (R (R Z4285 u22 22) u86 86) u106 106),Z706,Z706⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R Z5404 u22 22) u86 86),(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨(R u49 Z2606 49),Z6226,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3320,Z6986,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R Z6991 u122 122),(R u1 Z4 1)⟩,⟨Z711,(R (R Z4297 u22 22) u86 86),Z711,Z711⟩,⟨Z1765,(R (R Z5409 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2622 113),(R Z6232 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3539,Z7150,(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4728,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5739,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2808 63),(R Z6480 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3733,(R (R Z7391 u44 44) u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4998,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2287,Z5970,Z2287,Z2287⟩,⟨(R u63 Z3037 63),Z6667,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3885,(R Z7707 u44 44),(R u79 Z556 79)⟩,⟨Z1465,(R (R Z5316 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6098 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3213,(R Z6820 u92 92),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,(R (R Z7030 u44 44) u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z730 15),Z4356,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1852 100),(R Z5455 u102 102),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2681 100),Z6282,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R Z7183 u44 44),(R u65 Z221 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2104 u33 33),(R Z5807 u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2855,Z6528,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z3764,(R Z7463 u44 44),(R u1 Z415 1)⟩,⟨(R u90 Z1264 90),Z5052,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2327,Z6015,Z2327,Z2327⟩,⟨Z3084,Z6691,Z3084,Z3084⟩⟩,⟨⟨Z604,Z4048,(R Z7731 u122 122),Z604⟩,⟨Z1500,(R (R Z5348 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u104 Z2497 104),Z6135,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3241 63),Z6861,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3445,Z7057,(R u65 Z63 65)⟩,⟨(R u79 Z752 79),(R Z4518 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1897 u33 33),Z5605,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2718 49),Z6342,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z269,Z3637,(R Z7260 u44 44),Z269⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4869 u102 102) u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2155,(R Z5849 u106 106),Z2155,Z2155⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6594,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z460,Z3826,(R Z7631 u122 122),Z460⟩,⟨Z1343,Z5101,Z1343,Z1343⟩,⟨Z2352,Z6039,Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z6712 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z643,(R (R Z4125 u22 22) u86 86),(R Z7809 u44 44),Z643⟩,⟨Z1542,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2533 113),Z6163,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),Z6899,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R Z7116 u92 92),(R u65 Z117 65)⟩,⟨(R u79 Z785 79),(R Z4652 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u34 Z1942 34),Z5659,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2764,Z6444,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z317 15),Z3682,(R Z7291 u122 122),(R u15 Z317 15)⟩,⟨Z1129,(R (R Z4941 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2230,Z5930,Z2230,Z2230⟩,⟨Z2968,Z6620,Z2968,Z2968⟩⟩,⟨⟨(R Z507 u106 106),Z3861,(R (R Z7666 u92 92) u122 122),(R Z507 u106 106)⟩,⟨(R Z1389 u92 92),(R Z5161 u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2368,Z6072,Z2368,Z2368⟩,⟨Z3182,(R Z6752 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z690,(R (R Z4264 u22 22) u86 86),(R Z7841 u122 122),Z690⟩,⟨Z1629,(R (R Z5392 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2550 49),Z6204,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),(R Z6970 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3335,(R Z7008 u122 122),(R (R u1 Z18 1) u33 33)⟩,⟨Z715,(R (R Z4304 u22 22) u86 86),Z715,Z715⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5413 u22 22) u86 86),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2634 113),(R Z6248 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3553,Z7160,(R u84 Z184 84)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4740,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2065 104),Z5748,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2820 63),(R Z6488 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3739,(R Z7422 u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5010,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2300,Z5986,Z2300,Z2300⟩,⟨(R u127 Z3051 127),(R Z6674 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z567,Z3980,(R Z7718 u44 44),Z567⟩,⟨Z1478,(R (R Z5321 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6104,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3223,(R Z6825 u92 92),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z35,Z3395,Z7034,Z35⟩,⟨(R u15 Z739 15),Z4424,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5482,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u84 Z2688 84),(R Z6292 u122 122),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3602,(R Z7222 u44 44),(R u65 Z232 65)⟩,⟨(R u84 Z950 84),(R (R Z4794 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2130 u106 106),(R Z5814 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6572,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3773,(R Z7570 u92 92),(R u1 Z424 1)⟩,⟨Z1287,(R (R Z5077 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2338,Z6022,Z2338,Z2338⟩,⟨(R Z3094 u44 44),Z6696,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z614 u92 92),Z4064,(R Z7786 u122 122),(R Z614 u92 92)⟩,⟨Z1516,(R (R Z5352 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6146,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z6874 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3456,(R Z7070 u92 92),(R Z87 u98 98)⟩,⟨(R u79 Z757 79),(R Z4600 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),(R Z5620 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6348 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z275,Z3644,Z7269,Z275⟩,⟨Z1038,(R Z4888 u106 106),Z1038,Z1038⟩,⟨Z2203,Z5863,Z2203,Z2203⟩,⟨(R u49 Z2921 49),(R Z6599 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z481,Z3830,(R (R Z7638 u44 44) u92 92),Z481⟩,⟨Z1351,Z5123,Z1351,Z1351⟩,⟨Z2356,Z6050,Z2356,Z2356⟩,⟨(R u63 Z3138 63),Z6720,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4140,Z7813,(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5370 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6170,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),Z6911,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3501,Z7122,(R u65 Z128 65)⟩,⟨(R u79 Z789 79),(R Z4672 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R Z2775 u22 22),(R Z6448 u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3697,(R Z7331 u122 122),(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),(R (R Z4946 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2237,(R Z5951 u122 122),Z2237,Z2237⟩,⟨Z2986,(R Z6626 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z518 15),Z3868,(R (R Z7677 u92 92) u122 122),(R u15 Z518 15)⟩,⟨Z1400,(R Z5173 u106 106),Z1400,Z1400⟩,⟨Z2378,(R Z6082 u44 44),Z2378,Z2378⟩,⟨Z3191,Z6760,Z3191,Z3191⟩⟩,⟨⟨Z695,(R (R Z4270 u22 22) u86 86),(R Z7846 u44 44),Z695⟩,⟨(R u88 Z1647 88),(R (R Z5396 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2574 113),(R Z6214 u44 44),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3298 127),(R Z6976 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,Z7014,(R u65 Z22 65)⟩,⟨Z719,(R (R Z4310 u22 22) u86 86),Z719,Z719⟩,⟨(R u100 Z1797 100),(R (R Z5417 u22 22) u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2647,Z6262,Z2647,Z2647⟩⟩,⟨⟨Z194,Z3572,(R Z7165 u44 44),Z194⟩,⟨(R u90 (R u84 Z904 84) 90),Z4756,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5791 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2837 127),Z6500,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3746,(R Z7430 u92 92),(R u104 Z394 104)⟩,⟨Z1235,(R Z5025 u102 102),Z1235,Z1235⟩,⟨Z2312,Z6000,Z2312,Z2312⟩,⟨(R u127 Z3062 127),(R Z6681 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,Z4000,(R Z7723 u44 44),Z579⟩,⟨Z1482,(R (R Z5325 u22 22) u86 86),Z1482,Z1482⟩,⟨(R (R Z2476 u40 40) u44 44),Z6112,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3227,Z6830,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3413,Z7044,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u79 Z744 79),(R Z4444 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,Z5587,Z1873,Z1873⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6314,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R Z7230 u92 92),(R u65 Z239 65)⟩,⟨Z969,(R (R Z4798 u22 22) u86 86),Z969,Z969⟩,⟨Z2135,Z5824,Z2135,Z2135⟩,⟨Z2886,(R Z6582 u44 44),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z440 65),Z3799,(R Z7587 u122 122),(R u65 Z440 65)⟩,⟨(R u90 Z1331 90),(R (R Z5082 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2343,(R Z6028 u122 122),Z2343,Z2343⟩,⟨(R Z3118 u122 122),Z6702,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z618,(R Z4088 u102 102),(R Z7793 u122 122),Z618⟩,⟨(R u90 Z1527 90),(R (R Z5357 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2525 113),(R Z6151 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),Z6881,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,Z7101,(R u1 Z91 1)⟩,⟨(R u15 Z761 15),(R Z4612 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z5634 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6419,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3661,Z7279,(R (R Z296 u86 86) u102 102)⟩,⟨Z1064,Z4910,Z1064,Z1064⟩,⟨(R Z2212 u44 44),Z5870,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2932 49),(R Z6610 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3843,(R (R Z7642 u92 92) u122 122),(R Z485 u26 26)⟩,⟨Z1363,Z5140,Z1363,Z1363⟩,⟨Z2360,(R Z6056 u92 92),Z2360,Z2360⟩,⟨(R u127 Z3153 127),Z6728,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R Z7817 u122 122),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6182,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z6915,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z141,Z3517,Z7126,Z141⟩,⟨(R u79 Z794 79),Z4692,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2001 u40 40),(R (R Z5718 u102 102) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2790,(R Z6464 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z344 79),Z3704,Z7349,(R u79 Z344 79)⟩,⟨(R u88 Z1159 88),(R (R Z4950 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u100 Z2273 100),Z5958,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z2991 u26 26),(R Z6655 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z3876,(R (R (R Z7681 u44 44) u92 92) u122 122),(R u15 Z531 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5177 u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6087,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3197,(R Z6767 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z703,(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z7850 u122 122),Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6219,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,(R Z6980 u92 92),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R Z7026 u122 122),(R u65 Z26 65)⟩,⟨Z723,Z4340,Z723,Z723⟩,⟨Z1817,Z5439,Z1817,Z1817⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6274 u44 44),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3581,Z7170,(R u1 Z206 1)⟩,⟨Z935,(R (R Z4784 u22 22) u86 86),Z935,Z935⟩,⟨Z2084,(R (R Z5799 u102 102) u106 106),Z2084,Z2084⟩,⟨(R u127 Z2847 127),Z6520,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z3760,(R Z7439 u44 44),Z406⟩,⟨(R Z1257 u26 26),(R Z5040 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2317,(R Z6010 u44 44),Z2317,Z2317⟩,⟨Z3073,(R (R Z6686 u44 44) u122 122),Z3073,Z3073⟩⟩,⟨⟨(R Z590 u44 44),Z4028,Z7727,(R Z590 u44 44)⟩,⟨Z1495,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1495,Z1495⟩,⟨(R u104 Z2491 104),(R Z6124 u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3234 63),Z6836,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,Z7050,(R u1 Z43 1)⟩,⟨(R u79 Z748 79),Z4460,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1892 u33 33),Z5597,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2707 49),Z6328,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z258,Z3620,(R Z7236 u92 92),Z258⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4836,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u34 Z2145 34),(R Z5845 u106 106),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u104 Z2897 104),Z6587,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3813,(R Z7622 u122 122),(R u65 Z449 65)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R Z5086 u22 22) u86 86),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2348,Z6034,Z2348,Z2348⟩,⟨(R Z3122 u92 92),(R Z6707 u122 122),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z630 15),Z4100,Z7804,(R u15 Z630 15)⟩,⟨(R u90 Z1533 90),(R (R Z5361 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2529 113),Z6156,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z6893,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,(R Z7112 u92 92),(R u1 Z103 1)⟩,⟨(R u15 Z765 15),Z4632,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1932,Z5646,Z1932,Z1932⟩,⟨Z2753,Z6436,Z2753,Z2753⟩⟩,⟨⟨Z300,Z3670,(R Z7285 u44 44),Z300⟩,⟨(R Z1071 u86 86),Z4920,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2219,Z5886,Z2219,Z2219⟩,⟨(R u113 Z2956 113),Z6616,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z496,Z3849,(R Z7661 u92 92),Z496⟩,⟨Z1382,Z5146,Z1382,Z1382⟩,⟨Z2364,Z6067,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6737,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z685,(R (R Z4253 u22 22) u86 86),Z7837,Z685⟩,⟨Z1606,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6198,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R Z6927 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3524,(R Z7144 u122 122),(R (R Z164 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4712,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2007 104),(R Z5725 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6474 u44 44) u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z354,Z3718,(R Z7387 u122 122),Z354⟩,⟨Z1167,Z4962,Z1167,Z1167⟩,⟨(R u100 Z2277 100),Z5963,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3024 63),Z6662,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z545 79),Z3881,(R Z7685 u92 92),(R u79 Z545 79)⟩,⟨Z1452,Z5189,Z1452,Z1452⟩,⟨(R (R Z2400 u102 102) u106 106),Z6092,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3202,(R Z6806 u92 92),Z3202,Z3202⟩⟩,⟨⟨Z707,(R (R (R Z4288 u22 22) u86 86) u106 106),Z707,Z707⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R Z5405 u22 22) u86 86),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R u49 Z2607 49),Z6227,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3321,(R Z6987 u44 44),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,Z7005,(R u1 Z5 1)⟩,⟨Z712,(R (R Z4298 u22 22) u86 86),Z712,Z712⟩,⟨Z1783,(R (R Z5410 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z6234,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3540,(R Z7151 u122 122),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4733,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5743,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z2811 63),(R Z6482 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3735,Z7393,(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5003 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u100 Z2288 100),Z5978,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3045 127),Z6668,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3886,Z7708,(R u79 Z557 79)⟩,⟨Z1467,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6099 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3217,(R Z6821 u92 92),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,Z7031,(R u65 Z31 65)⟩,⟨(R u15 Z731 15),Z4357,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1853 100),Z5456,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u84 Z2682 84),Z6286,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3594,(R Z7190 u92 92),(R u65 Z225 65)⟩,⟨(R Z941 u20 20),(R (R Z4791 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2107 u33 33),(R Z5810 u102 102),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2859,(R Z6532 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z420 1),Z3765,Z7465,(R u1 Z420 1)⟩,⟨(R u90 Z1265 90),(R (R Z5073 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2328,Z6016,Z2328,Z2328⟩,⟨Z3086,Z6692,Z3086,Z3086⟩⟩,⟨⟨Z606,(R (R Z4057 u22 22) u86 86),(R Z7732 u122 122),Z606⟩,⟨Z1503,(R (R Z5349 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u104 Z2498 104),Z6136,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3244 63),(R Z6869 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,Z7062,(R u65 Z66 65)⟩,⟨(R u79 Z753 79),(R Z4520 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,Z5607,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6344,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3639,Z7266,(R Z270 u22 22)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4874 u102 102),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u34 Z2156 34),(R Z5850 u106 106),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6595,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z470,Z3827,(R Z7632 u122 122),Z470⟩,⟨Z1345,Z5115,Z1345,Z1345⟩,⟨Z2353,Z6040,Z2353,Z2353⟩,⟨(R u63 Z3128 63),Z6713,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4126 u22 22) u86 86),(R Z7810 u44 44),(R u79 Z645 79)⟩,⟨(R u90 Z1545 90),(R (R Z5367 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2534 113),Z6164,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R Z6900 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R (R Z7117 u92 92) u122 122),(R u65 Z118 65)⟩,⟨(R u79 Z786 79),(R Z4656 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u34 Z1943 34),Z5661,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2765,(R Z6445 u122 122),Z2765,Z2765⟩⟩,⟨⟨(R u15 Z320 15),Z3684,(R Z7292 u122 122),(R u15 Z320 15)⟩,⟨Z1141,(R (R (R Z4943 u22 22) u86 86) u102 102),Z1141,Z1141⟩,⟨Z2231,(R Z5934 u44 44),Z2231,Z2231⟩,⟨Z2971,Z6622,Z2971,Z2971⟩⟩,⟨⟨Z512,Z3863,(R (R Z7673 u44 44) u92 92),Z512⟩,⟨(R Z1390 u92 92),(R Z5163 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2369,Z6078,Z2369,Z2369⟩,⟨Z3185,Z6753,Z3185,Z3185⟩⟩,⟨⟨Z691,(R (R Z4265 u22 22) u86 86),(R Z7842 u122 122),Z691⟩,⟨(R Z1630 u24 24),(R (R Z5393 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6210,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u127 Z3295 127),(R Z6971 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,(R Z7011 u44 44),(R u65 Z19 65)⟩,⟨Z716,(R (R Z4306 u22 22) u86 86),Z716,Z716⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5414 u22 22) u86 86),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2635 113),Z6250,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3559,(R Z7162 u122 122),(R u100 Z185 100)⟩,⟨(R (R Z887 u20 20) u22 22),Z4747,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2066 104),Z5749,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2824 63),(R (R Z6490 u92 92) u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3741,(R Z7423 u92 92),(R u88 Z391 88)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5011,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2302,Z5994,Z2302,Z2302⟩,⟨(R u127 Z3056 127),(R Z6675 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z568,(R (R Z3986 u22 22) u86 86),Z7719,Z568⟩,⟨Z1479,(R (R Z5322 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6106,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3224 u122 122),(R Z6826 u92 92),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3397,(R Z7036 u122 122),(R u1 Z36 1)⟩,⟨(R u15 Z741 15),Z4428,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5483,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z6302 u92 92),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R Z7226 u122 122),(R u65 Z233 65)⟩,⟨(R u84 Z951 84),(R (R Z4795 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2131 u106 106),(R Z5816 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6578,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3774,(R (R Z7573 u44 44) u92 92),(R u1 Z426 1)⟩,⟨(R u90 Z1319 90),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2339,Z6023,Z2339,Z2339⟩,⟨(R Z3096 u44 44),(R Z6698 u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z615 u92 92),Z4072,(R Z7788 u44 44),(R Z615 u92 92)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5354 u22 22) u86 86) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),Z6147,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R (R Z6877 u44 44) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z7071,Z88⟩,⟨Z758,(R Z4604 u102 102),Z758,Z758⟩,⟨(R Z1919 u102 102),(R Z5621 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2733 113),(R Z6404 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z284,Z3645,Z7270,Z284⟩,⟨(R Z1046 u22 22),Z4894,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2204,Z5865,Z2204,Z2204⟩,⟨(R u49 Z2927 49),(R Z6600 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3831,(R Z7639 u92 92),(R Z482 u26 26)⟩,⟨Z1356,Z5125,Z1356,Z1356⟩,⟨Z2357,Z6051,Z2357,Z2357⟩,⟨(R u63 Z3140 63),Z6723,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4156 u102 102),(R Z7814 u122 122),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5371 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6172,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R Z6912 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,(R Z7123 u44 44),(R u65 Z129 65)⟩,⟨(R u79 Z790 79),Z4676,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1989,Z5701,Z1989,Z1989⟩,⟨(R Z2776 u22 22),(R Z6450 u92 92),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3699,(R Z7332 u92 92),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),(R (R Z4947 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2238,Z5954,Z2238,Z2238⟩,⟨(R Z2987 u26 26),(R Z6627 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),Z3873,(R (R Z7678 u44 44) u92 92),(R u15 Z519 15)⟩,⟨Z1401,(R Z5174 u106 106),Z1401,Z1401⟩,⟨Z2384,(R Z6083 u44 44),Z2384,Z2384⟩,⟨Z3194,Z6761,Z3194,Z3194⟩⟩,⟨⟨Z696,(R (R Z4272 u22 22) u86 86),(R (R Z7847 u44 44) u122 122),Z696⟩,⟨(R Z1655 u92 92),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2593 u98 98) u122 122),(R Z6215 u44 44),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,⟨(R u127 Z3299 127),(R (R Z6977 u44 44) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R Z7015 u122 122),(R u65 Z23 65)⟩,⟨Z720,(R (R Z4312 u22 22) u86 86),Z720,Z720⟩,⟨(R u100 Z1798 100),Z5432,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2652,Z6264,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z199 1),Z3575,(R (R Z7166 u44 44) u122 122),(R u1 Z199 1)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4757,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u104 Z2076 104),(R (R Z5796 u102 102) u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2840 127),Z6503,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3756,(R Z7431 u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1247,(R Z5027 u102 102),Z1247,Z1247⟩,⟨Z2314,Z6006,Z2314,Z2314⟩,⟨(R u127 Z3063 127),(R Z6682 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z582,(R Z4016 u102 102),(R Z7724 u44 44),Z582⟩,⟨Z1490,(R (R Z5326 u22 22) u86 86),Z1490,Z1490⟩,⟨(R Z2477 u44 44),Z6120,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3228 u122 122),Z6831,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z7047,(R u1 Z40 1)⟩,⟨(R u79 Z745 79),Z4448,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1874,(R Z5591 u106 106),Z1874,Z1874⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6316,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨Z244,Z3617,(R (R Z7233 u44 44) u92 92),Z244⟩,⟨(R u88 (R u84 Z997 84) 88),Z4827,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u34 Z2141 34),Z5828,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u104 Z2888 104),(R Z6583 u44 44),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3800,(R Z7604 u122 122),(R u65 Z441 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5083 u22 22) u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2344,Z6030,Z2344,Z2344⟩,⟨(R (R Z3119 u92 92) u122 122),Z6703,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u15 Z619 15),Z4092,Z7794,(R u15 Z619 15)⟩,⟨Z1529,(R (R Z5358 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2526 113),(R Z6152 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z6884,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R Z7106 u122 122),(R u1 Z92 1)⟩,⟨(R u15 Z762 15),(R Z4620 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u34 Z1929 34),(R Z5636 u106 106),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2744 113),Z6420,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3663,(R Z7282 u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨Z1065,(R Z4914 u106 106),Z1065,Z1065⟩,⟨(R Z2214 u44 44),Z5871,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2952 113),(R Z6611 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,Z3845,(R (R Z7655 u44 44) u92 92),Z486⟩,⟨Z1364,(R Z5141 u106 106),Z1364,Z1364⟩,⟨Z2361,Z6058,Z2361,Z2361⟩,⟨(R u127 Z3154 127),Z6729,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4172,(R Z7833 u44 44),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6184,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R Z6916 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z146,Z3519,(R Z7127 u122 122),Z146⟩,⟨Z810,Z4696,Z810,Z810⟩,⟨(R Z2002 u40 40),(R Z5721 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2800 u102 102),(R Z6470 u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3706,Z7350,(R u79 Z346 79)⟩,⟨(R u88 Z1161 88),(R (R Z4951 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2274,Z5959,Z2274,Z2274⟩,⟨Z3018,(R Z6656 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),Z3878,(R Z7682 u92 92),(R u79 Z539 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5183,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2397 u106 106),Z6088,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3198,Z6768,Z3198,Z3198⟩⟩,⟨⟨Z704,(R (R Z4282 u22 22) u86 86),(R Z7851 u122 122),Z704⟩,⟨(R u34 Z1729 34),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u49 Z2597 49),Z6220,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,(R (R Z6981 u92 92) u122 122),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R Z7027 u44 44),(R u65 Z27 65)⟩,⟨(R u15 Z726 15),(R Z4344 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5442,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6276 u44 44),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z207 1),Z3585,(R Z7171 u122 122),(R u1 Z207 1)⟩,⟨Z936,(R (R Z4786 u22 22) u86 86),Z936,Z936⟩,⟨Z2086,(R (R Z5800 u102 102) u106 106),Z2086,Z2086⟩,⟨(R u127 Z2849 127),Z6521,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3761,Z7441,(R u1 Z408 1)⟩,⟨(R Z1259 u26 26),(R Z5041 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,(R Z6011 u44 44),Z2318,Z2318⟩,⟨Z3075,(R (R Z6687 u44 44) u122 122),Z3075,Z3075⟩⟩,⟨⟨Z593,Z4032,Z7728,Z593⟩,⟨Z1496,(R (R Z5344 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2492,Z6126,Z2492,Z2492⟩,⟨(R u63 Z3235 63),Z6837,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3434,Z7051,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u79 Z749 79),Z4468,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1893 u33 33),(R Z5599 u102 102),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 Z2712 49),(R Z6330 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z260,Z3632,(R (R Z7237 u92 92) u122 122),Z260⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4852 u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2146,(R Z5846 u106 106),Z2146,Z2146⟩,⟨(R u88 Z2898 88),Z6588,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R Z7625 u44 44),(R u65 Z450 65)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5087 u22 22) u86 86),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2349,Z6035,Z2349,Z2349⟩,⟨(R (R Z3123 u92 92) u122 122),(R Z6708 u122 122),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R u15 Z631 15),Z4108,Z7805,(R u15 Z631 15)⟩,⟨Z1536,(R (R Z5362 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6158,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),Z6895,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R (R Z7113 u44 44) u92 92),(R u1 Z104 1)⟩,⟨(R u15 Z766 15),Z4636,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1933,Z5648,Z1933,Z1933⟩,⟨Z2755,Z6438,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z305 15),Z3672,(R (R Z7286 u44 44) u122 122),(R u15 Z305 15)⟩,⟨(R Z1072 u86 86),(R (R Z4937 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2223,Z5887,Z2223,Z2223⟩,⟨(R u113 Z2958 113),Z6617,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3854,(R (R Z7662 u44 44) u92 92),(R u90 Z497 90)⟩,⟨Z1383,Z5147,Z1383,Z1383⟩,⟨Z2365,Z6068,Z2365,Z2365⟩,⟨(R u127 Z3165 127),Z6742,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z686,(R (R Z4254 u22 22) u86 86),Z7838,Z686⟩,⟨Z1618,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1618,Z1618⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6200,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3291 127),Z6938,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3525,(R Z7147 u44 44),(R (R Z165 u20 20) u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4716,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2009 104),(R Z5733 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6476 u44 44) u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z364,Z3719,(R Z7388 u44 44),Z364⟩,⟨Z1168,Z4965,Z1168,Z1168⟩,⟨Z2278,Z5964,Z2278,Z2278⟩,⟨(R u63 Z3025 63),Z6663,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3882,(R (R Z7687 u92 92) u122 122),(R u79 Z550 79)⟩,⟨Z1455,Z5192,Z1455,Z1455⟩,⟨Z2401,Z6094,Z2401,Z2401⟩,⟨Z3203,Z6807,Z3203,Z3203⟩⟩,⟨⟨Z708,(R (R Z4292 u22 22) u86 86),Z708,Z708⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R Z5406 u22 22) u86 86),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R u49 Z2609 49),Z6228,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3322,Z6988,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,Z7006,(R u1 Z9 1)⟩,⟨Z713,(R (R Z4300 u22 22) u86 86),Z713,Z713⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z5411 u22 22) u86 86),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2632 113),Z6242,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3542,(R Z7158 u44 44),(R u84 Z181 84)⟩,⟨Z864,(R (R Z4735 u22 22) u86 86),Z864,Z864⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5746,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z2814 63),(R Z6486 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3737,(R Z7394 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),(R Z5005 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2291 u106 106),(R Z5981 u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6670 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z562,Z3922,Z7709,Z562⟩,⟨Z1470,(R (R Z5319 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6100 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3218,(R Z6823 u92 92),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3393,Z7032,(R u65 Z32 65)⟩,⟨(R u15 Z732 15),Z4360,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1854 100),(R Z5457 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6288,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,Z7194,(R u65 Z226 65)⟩,⟨(R u84 Z948 84),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2108 u33 33),(R Z5812 u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2860,Z6570,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z421 1),Z3767,(R Z7467 u122 122),(R u1 Z421 1)⟩,⟨(R u90 Z1267 90),(R (R Z5075 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2329,Z6018,Z2329,Z2329⟩,⟨Z3089,Z6694,Z3089,Z3089⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4058 u22 22) u86 86),Z7774,(R Z612 u92 92)⟩,⟨Z1504,(R (R Z5350 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2503,Z6139,Z2503,Z2503⟩,⟨(R u63 Z3247 63),Z6870,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R Z7063 u44 44),(R u65 Z67 65)⟩,⟨(R u79 Z754 79),(R Z4592 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,(R (R Z5618 u102 102) u106 106),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R Z6346 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3641,(R Z7267 u44 44),(R Z272 u22 22)⟩,⟨Z1023,(R Z4885 u106 106),Z1023,Z1023⟩,⟨(R Z2159 u44 44),(R Z5852 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2912,Z6596,Z2912,Z2912⟩⟩,⟨⟨Z472,Z3828,(R Z7635 u92 92),Z472⟩,⟨Z1349,Z5116,Z1349,Z1349⟩,⟨Z2354,Z6042,Z2354,Z2354⟩,⟨(R u63 Z3136 63),Z6714,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4128 u22 22) u86 86),(R (R Z7811 u44 44) u122 122),(R u79 Z646 79)⟩,⟨(R Z1550 u86 86),(R (R Z5368 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2535 113),(R Z6166 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R Z6905 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7119,(R u65 Z126 65)⟩,⟨(R u79 Z787 79),(R Z4660 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1944,(R Z5691 u106 106),Z1944,Z1944⟩,⟨Z2767,(R Z6446 u122 122),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z328 79),Z3686,(R Z7295 u92 92),(R u79 Z328 79)⟩,⟨(R Z1150 u24 24),(R (R Z4944 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2235,(R Z5935 u44 44),Z2235,Z2235⟩,⟨Z2976,Z6623,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z513 15),Z3864,(R Z7674 u92 92),(R u15 Z513 15)⟩,⟨(R Z1392 u92 92),(R Z5164 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2374,Z6079,Z2374,Z2374⟩,⟨Z3186,Z6755,Z3186,Z3186⟩⟩,⟨⟨Z693,(R (R Z4266 u22 22) u86 86),(R Z7844 u44 44),Z693⟩,⟨(R Z1631 u24 24),(R (R Z5394 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2568 113),Z6211,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3296 127),(R Z6973 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,Z7012,(R u65 Z20 65)⟩,⟨Z717,(R (R Z4308 u22 22) u86 86),Z717,Z717⟩,⟨(R Z1791 u33 33),(R (R Z5415 u22 22) u86 86),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2636 113),Z6258,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3560,(R Z7163 u44 44),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z888 u20 20) u26 26),Z4749,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5752,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6491 u92 92) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3742,(R Z7426 u92 92),(R u104 Z392 104)⟩,⟨(R u88 Z1228 88),(R Z5021 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2303,Z5996,Z2303,Z2303⟩,⟨(R u127 Z3057 127),(R Z6678 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z573,(R (R Z3988 u22 22) u86 86),Z7720,Z573⟩,⟨Z1480,(R (R Z5323 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨(R Z3225 u122 122),(R Z6827 u92 92),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,(R Z7041 u92 92),(R u1 Z37 1)⟩,⟨(R u79 Z742 79),(R Z4436 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 (R Z1868 u98 98) 100),Z5486,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u100 Z2690 100),(R Z6304 u92 92),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3614,(R Z7227 u92 92),(R u65 Z237 65)⟩,⟨(R u84 Z952 84),(R (R Z4796 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2133 u106 106),(R Z5819 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6579,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R (R Z7577 u92 92) u122 122),(R u65 Z434 65)⟩,⟨(R u90 Z1320 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2340,(R Z6026 u122 122),Z2340,Z2340⟩,⟨Z3105,(R Z6699 u122 122),Z3105,Z3105⟩⟩,⟨⟨(R Z616 u92 92),Z4080,(R Z7789 u44 44),(R Z616 u92 92)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5355 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),Z6148,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),Z6879,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,Z7074,(R u1 Z89 1)⟩,⟨(R u15 Z759 15),(R Z4606 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R Z5623 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),Z6414,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3649,(R Z7271 u122 122),(R Z294 u86 86)⟩,⟨(R Z1048 u22 22),(R (R Z4905 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2210 u44 44),Z5868,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u49 Z2929 49),Z6607,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3832,(R Z7640 u92 92),(R Z483 u26 26)⟩,⟨Z1357,Z5137,Z1357,Z1357⟩,⟨Z2358,(R Z6054 u92 92),Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R Z6726 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4160,Z7815,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5372 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6174,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),Z6913,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z7124,(R u65 Z130 65)⟩,⟨(R u79 Z791 79),Z4680,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1990,Z5704,Z1990,Z1990⟩,⟨(R Z2778 u22 22),(R Z6458 u92 92),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3701,(R (R Z7338 u44 44) u92 92),(R u79 Z341 79)⟩,⟨(R u88 Z1156 88),(R (R Z4948 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2240,Z5955,Z2240,Z2240⟩,⟨(R Z2989 u26 26),(R Z6628 u122 122),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z524 15),Z3874,(R (R Z7679 u44 44) u92 92),(R u15 Z524 15)⟩,⟨Z1404,(R Z5175 u106 106),Z1404,Z1404⟩,⟨Z2390,(R Z6084 u44 44),Z2390,Z2390⟩,⟨Z3195,Z6762,Z3195,Z3195⟩⟩,⟨⟨Z697,(R (R (R Z4277 u22 22) u86 86) u102 102),(R (R Z7848 u44 44) u122 122),Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6216 u44 44),Z2594,Z2594⟩,⟨(R u127 Z3300 127),(R Z6978 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R Z7022 u44 44),(R u65 Z24 65)⟩,⟨Z721,Z4320,Z721,Z721⟩,⟨(R u100 Z1799 100),Z5435,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2658,Z6270,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z200 1),Z3578,Z7167,(R u1 Z200 1)⟩,⟨Z917,(R Z4761 u106 106),Z917,Z917⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5797 u102 102) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2841 127),Z6510,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3758,(R (R Z7433 u92 92) u122 122),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1248,(R Z5029 u106 106),Z1248,Z1248⟩,⟨Z2315,Z6007,Z2315,Z2315⟩,⟨Z3068,(R Z6683 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R Z587 u44 44),Z4020,(R Z7725 u44 44),(R Z587 u44 44)⟩,⟨Z1491,(R (R Z5340 u22 22) u86 86),Z1491,Z1491⟩,⟨(R Z2478 u40 40),(R Z6121 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3229 u122 122),(R Z6834 u44 44),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R Z7048 u44 44),(R u1 Z41 1)⟩,⟨(R u79 Z746 79),Z4452,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1879,Z5594,Z1879,Z1879⟩,⟨Z2700,Z6319,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3618,(R Z7234 u92 92),Z247⟩,⟨(R u84 Z999 84),(R Z4831 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2142,Z5837,Z2142,Z2142⟩,⟨(R u88 Z2889 88),(R Z6584 u44 44),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3810,Z7609,(R u65 Z446 65)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R Z5084 u22 22) u86 86),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨Z2345,Z6031,Z2345,Z2345⟩,⟨(R (R Z3120 u92 92) u122 122),Z6704,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4096 u106 106),(R Z7796 u122 122),(R u15 Z621 15)⟩,⟨Z1530,(R (R Z5359 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2527 113),Z6154,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R Z6889 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R Z7107 u92 92),(R u1 Z100 1)⟩,⟨(R u15 Z763 15),(R Z4624 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u34 Z1930 34),Z5639,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2745 113),(R Z6430 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3665,(R Z7283 u44 44),(R (R Z298 u86 86) u102 102)⟩,⟨Z1069,Z4917,Z1069,Z1069⟩,⟨Z2217,Z5879,Z2217,Z2217⟩,⟨(R u113 Z2953 113),(R Z6612 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3847,(R Z7656 u92 92),(R u90 Z488 90)⟩,⟨Z1366,Z5143,Z1366,Z1366⟩,⟨Z2362,Z6059,Z2362,Z2362⟩,⟨(R u127 Z3162 127),Z6731,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,Z4176,(R Z7835 u44 44),Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6186 u92 92),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3272 63),(R Z6920 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z152,Z3521,Z7139,Z152⟩,⟨(R u49 (R u1 Z821 1) 49),Z4700,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5723 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2801 u86 86),(R Z6472 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z349,Z3710,(R Z7365 u44 44),Z349⟩,⟨(R u88 Z1162 88),Z4953,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2275,Z5960,Z2275,Z2275⟩,⟨(R u63 Z3019 63),Z6658,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z543 79),Z3879,(R Z7683 u92 92),(R u79 Z543 79)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5186,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2398 u102 102),Z6090,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3200,(R Z6781 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z705,(R (R Z4284 u22 22) u86 86),(R Z7852 u122 122),Z705⟩,⟨(R u34 Z1730 34),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u49 Z2598 49),Z6222,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,Z6984,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R Z7028 u44 44),(R u65 Z28 65)⟩,⟨(R u15 Z727 15),Z4348,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5446,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6278,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3587,(R Z7172 u122 122),(R u1 Z211 1)⟩,⟨Z937,(R (R Z4787 u22 22) u86 86),Z937,Z937⟩,⟨Z2087,(R (R Z5801 u102 102) u106 106),Z2087,Z2087⟩,⟨(R u127 Z2850 127),Z6522,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3762,Z7453,(R u1 Z411 1)⟩,⟨(R Z1260 u26 26),Z5043,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,(R Z6012 u44 44),Z2319,Z2319⟩,⟨Z3080,(R (R Z6688 u44 44) u122 122),Z3080,Z3080⟩⟩,⟨⟨Z595,Z4036,(R Z7729 u122 122),Z595⟩,⟨Z1497,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1497,Z1497⟩,⟨(R u104 Z2494 104),Z6128,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3237 63),(R Z6838 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3436,(R Z7052 u122 122),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u79 Z750 79),Z4500,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1894 u33 33),(R Z5601 u106 106),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2713 49),Z6336,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z262,Z3633,(R Z7243 u44 44),Z262⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4855,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u34 Z2153 34),(R Z5847 u106 106),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u104 Z2899 104),Z6590,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3817,(R (R Z7626 u44 44) u122 122),(R u65 Z452 65)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z5091,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨Z2350,Z6036,Z2350,Z2350⟩,⟨Z3124,(R Z6710 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z632 15),Z4112,(R Z7807 u122 122),(R u15 Z632 15)⟩,⟨(R u90 Z1538 90),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2531 113),Z6160,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),(R Z6896 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z7114 u92 92),(R u65 Z115 65)⟩,⟨(R u15 Z767 15),Z4640,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1934,Z5652,Z1934,Z1934⟩,⟨Z2756,Z6440,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z308 15),Z3675,(R Z7289 u122 122),(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),(R (R Z4939 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2225,Z5891,Z2225,Z2225⟩,⟨(R Z2961 u122 122),Z6618,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u90 Z499 90),Z3858,(R Z7663 u92 92),(R u90 Z499 90)⟩,⟨Z1387,(R (R Z5158 u102 102) u106 106),Z1387,Z1387⟩,⟨Z2366,Z6070,Z2366,Z2366⟩,⟨(R u127 Z3166 127),(R Z6747 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R (R Z4256 u22 22) u86 86),(R Z7839 u122 122),Z688⟩,⟨(R Z1627 u24 24),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2548 49),Z6202,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R Z6959 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3536,Z7148,(R (R Z166 u20 20) u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4720,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2010 104),(R Z5734 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6478 u92 92),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z375 u40 40),Z3721,(R Z7389 u44 44),(R Z375 u40 40)⟩,⟨Z1181,(R Z4982 u102 102),Z1181,Z1181⟩,⟨(R u100 Z2285 100),Z5966,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3031 63),Z6664,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3883,Z7702,(R u79 Z551 79)⟩,⟨Z1456,(R (R Z5314 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6095,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,(R Z6817 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z709,(R (R Z4294 u22 22) u86 86),Z709,Z709⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R Z5407 u22 22) u86 86),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u49 Z2610 49),(R Z6230 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,Z6989,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37824 ok37824)
