import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s18055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9932406804) (lf 90117) (lf 90117)) (lf 32438747488267) (lf 1990887) (lf 981874338628845584)) (node (node (lf 24740957921293) (lf 107763548586026) (lf 24740957921293) (lf 24740957921293)) (lf 135802102669491) (lf 16175177963) (lf 95667175669776)) (node (node (lf 12282159251) (lf 8560280149878373056580) (lf 12282159251) (lf 12282159251)) (lf 1728707) (lf 8389615707) (lf 9298239972726016966702)) (node (lf 1237135) (lf 761939) (lf 3457297) (lf 1004418178778546244))) (node (node (node (lf 1409359877) (lf 7748515297854340235284) (lf 1409359877) (lf 1409359877)) (lf 8633913991695749628042) (lf 7852564517) (lf 837761900606865448)) (node (node (lf 6346382602072256233604) (lf 115461069619256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12953526441) (lf 16175194343) (lf 1135030261869674524)) (node (lf 101165808402568) (lf 860169) (lf 16980599029) (lf 14362869824)) (node (lf 15101075617) (lf 7852499013) (lf 3326251) (lf 801715503818375176))) (node (node (node (lf 10134560903) (lf 12348489764) (lf 10134560903) (lf 10134560903)) (lf 131403384938639) (lf 16577781927) (lf 119857706909748)) (node (node (lf 1224996691971784712) (lf 134153707094086) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 16980123835) (lf 16175177961) (lf 1008901985585709100)) (node (lf 8043618171440365453450) (lf 1613965) (lf 2105591) (lf 1004410478170505224)) (node (lf 96218610196615) (lf 9224371956933029609626) (lf 3244363) (lf 134149546344456))) (node (node (node (lf 2885787659) (lf 1044942872669356068) (lf 2885787659) (lf 2885787659)) (lf 8929061901273685835922) (lf 16040960235) (lf 12886237248)) (node (node (lf 12013756563) (lf 8560172053591711318066) (lf 12013756563) (lf 12013756563)) (lf 516143) (lf 2007157) (lf 1008926174841880620)) (node (lf 10537312397) (lf 8781650092016033906830) (lf 8657969217) (lf 13154902084)) (node (lf 57727112241161) (lf 778331) (lf 3539313) (lf 1062926485121433612)))) (node (node (node (node (lf 1204357) (lf 93468420816916) (lf 1204357) (lf 1204357)) (lf 96218878664843) (lf 1925315) (lf 1134996725959720976)) (node (node (lf 9887652997286160605188) (lf 134151828045866) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 135801968418983) (lf 16175177957) (lf 963883579619262480)) (node (node (lf 14429905047) (lf 9003056051943247773766) (lf 14429905047) (lf 14429905047)) (lf 963883583311200390) (lf 16980599019) (lf 12482723892)) (node (lf 2214830097) (lf 6241804357) (lf 3473693) (lf 5460866824533992112136))) (node (node (node (lf 4630618117) (lf 9002902902068126203924) (lf 4630618117) (lf 4630618117)) (lf 59926403964941) (lf 15638241477) (lf 94568939159596)) (node (node (lf 5301985295) (lf 134152767569976) (lf 5301985295) (lf 5301985295)) (lf 11585104751532957843482) (lf 16040943791) (lf 94569274638376)) (node (lf 3959660571) (lf 14698537163) (lf 17249050869) (lf 15034073166)) (node (lf 417827) (lf 135804116164807) (lf 3162419) (lf 1044909887320260616))) (node (node (node (lf 13355835527) (lf 14093533220) (lf 13355835527) (lf 13355835527)) (lf 1071961176664227982) (lf 132506789404841) (lf 123157517459510)) (node (node (lf 9731956873) (lf 120960372670546) (lf 9731956873) (lf 9731956873)) (lf 12953428125) (lf 7986913395) (lf 11543150636)) (node (lf 10478164982626875818004) (lf 15906414733) (lf 2056439) (lf 12819005460)) (node (lf 127005875364007) (lf 68725718605853) (lf 3391835) (lf 8560090965708674318344))) (node (node (node (lf 10403029131) (lf 1098987168514752548) (lf 10403029131) (lf 10403029131)) (lf 29140480991253) (lf 16040943819) (lf 1753283)) (node (node (lf 1220629) (lf 7748515317645549535288) (lf 1220629) (lf 1220629)) (lf 1564847) (lf 16913441010) (lf 138550008840236)) (node (lf 8117288054694580748428) (lf 16175079631) (lf 17248952545) (lf 14094426194)) (node (lf 57728185999369) (lf 1827031) (lf 3391869) (lf 107761535320076)))) (node (node (node (node (lf 1335431) (lf 108861583835156) (lf 1335431) (lf 1335431)) (lf 129204227498123) (lf 8929278100447367282850) (lf 864780749122306076)) (node (node (lf 11610988683) (lf 111062620389426) (lf 11610988683) (lf 11610988683)) (lf 9076653869361651826838) (lf 15906676909) (lf 1008898685977034780)) (node (node (lf 10805747849) (lf 9003074085033454960744) (lf 10805747849) (lf 10805747849)) (lf 7047012421) (lf 16846250203) (lf 14630469684)) (node (lf 10805813393) (lf 5570600981) (lf 3490079) (lf 8559919828922833928200))) (node (node (node (lf 10000343173) (lf 9003001981259928535060) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 7986798663) (lf 927836092177694764)) (node (node (lf 13892722831) (lf 120959433146436) (lf 13892722831) (lf 13892722831)) (lf 12550758555) (lf 8855513644349823500462) (lf 102265856147496)) (node (lf 10537361547) (lf 8634058124478159274122) (lf 16980549853) (lf 15034171482)) (node (lf 29140078370853) (lf 1108007568553853078) (lf 3375425) (lf 97865662087176))) (node (node (node (lf 1122313) (lf 16375513124) (lf 1122313) (lf 1122313)) (lf 92487031301390908245950482) (lf 1080992019110461608) (lf 927843788759089210)) (node (node (lf 720655664502898824) (lf 127558113624156) (lf 720655664502898824) (lf 720655664502898824)) (lf 105565599924380) (lf 16846332147) (lf 100067101294636)) (node (lf 121506572230805) (lf 12322920488879339913230) (lf 2023663) (lf 1099000914557960212)) (node (lf 8486322021408760414342) (lf 123709890977949) (lf 3342691) (lf 9002893888271801679880))) (node (node (node (lf 13624270987) (lf 97867675353126) (lf 13624270987) (lf 13624270987)) (lf 64325255864357) (lf 9224444023324234301610) (lf 16107462768)) (node (node (lf 10537312403) (lf 8117513249515194957880) (lf 10537312403) (lf 10537312403)) (lf 1441222253865320480) (lf 2023543) (lf 1008911881324724270)) (node (lf 1319067) (lf 1974417) (lf 3227907) (lf 15571083368)) (node (lf 128104447402121) (lf 876645) (lf 3383707) (lf 129751768203276)))) (node (node (node (node (lf 1335443) (lf 129752305074196) (lf 1335443) (lf 1335443)) (lf 6862972516324592599178) (lf 7852630117) (lf 10940022812)) (node (node (lf 11611021453) (lf 134152364916786) (lf 11611021453) (lf 11611021453)) (lf 31339772813353) (lf 7584211023) (lf 8855220867485170778140)) (node (lf 828750302433935496) (lf 7047012361) (lf 68727329366109) (lf 16912449588)) (node (lf 1581217) (lf 761877) (lf 3326245) (lf 7231790284410349322248))) (node (node (node (lf 13221666949) (lf 801731996492808228) (lf 13221666949) (lf 13221666949)) (lf 11142328850567594819598) (lf 15638257831) (lf 1135001675037114412)) (node (node (lf 13892706439) (lf 111063962566726) (lf 13892706439) (lf 13892706439)) (lf 138001260109979) (lf 1657395039200723048) (lf 1135030262674980904)) (node (lf 14698111123) (lf 1663117) (lf 1056879) (lf 138554572243056)) (node (lf 88255274414894044026257412) (lf 138003542139091) (lf 3506497) (lf 111059801817096))) (node (node (node (lf 9731907717) (lf 882806686598234148) (lf 9731907717) (lf 9731907717)) (lf 837769598262853778) (lf 7449976939) (lf 927848738507571264)) (node (node (lf 12013707411) (lf 134155988795496) (lf 12013707411) (lf 12013707411)) (lf 138550948757660) (lf 16577880243) (lf 105564659515436)) (node (lf 10805813397) (lf 16040714439) (lf 9445859000902036996286) (lf 12819152934)) (node (lf 22542605918217) (lf 16980386013) (lf 3408241) (lf 81373255860236))) (node (node (node (lf 7453250302387237781643) (lf 134151559610406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 31339772796967) (lf 68727060930605) (lf 1008900884195016720)) (node (node (lf 1237139) (lf 9002902928456405270596) (lf 1237139) (lf 1237139)) (lf 614467) (lf 16577781943) (lf 1080987067549089838)) (node (lf 1269911) (lf 1089990970954113218) (lf 3293453) (lf 1044940129259290680)) (node (lf 127554691580040) (lf 1990885) (lf 774708755769425936) (lf 8560172032700990390284))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 891794094777729044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 90068884478223274941366282) (lf 1892547) (lf 123156242235408)) (node (node (lf 9887652990688889487364) (lf 108863060230186) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 101717107859607) (lf 16980484331) (lf 9664102416)) (node (node (lf 14429642899) (lf 9003002007648207601732) (lf 14429642899) (lf 14429642899)) (lf 1613893) (lf 8389615675) (lf 138550143057966)) (node (lf 1564823) (lf 680005) (lf 3490065) (lf 1099000917779185732))) (node (node (node (lf 2483101701) (lf 8117450179329202356244) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 6778560549) (lf 864783498371137576)) (node (node (lf 1171471) (lf 120958627840056) (lf 1171471) (lf 1171471)) (lf 105565532897448) (lf 16175194319) (lf 6715389554328785485864)) (node (lf 101165808386184) (lf 1663051) (lf 16980599021) (lf 15033958464)) (node (lf 1335331) (lf 6241689621) (lf 3359023) (lf 828737101985251336))) (node (node (node (lf 11208302727) (lf 13153894436) (lf 11208302727) (lf 11208302727)) (lf 855780147877691534) (lf 15503777959) (lf 15033720884)) (node (node (lf 1224996691971768328) (lf 120959835799626) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 12550774941) (lf 17248952557) (lf 95669054717996)) (node (lf 1286173) (lf 1941725) (lf 2105583) (lf 1004411577682149384)) (node (lf 100616656707719) (lf 1810525) (lf 3359055) (lf 6789203534629336137736))) (node (node (node (lf 5033271307) (lf 1062957271447273508) (lf 5033271307) (lf 5033271307)) (lf 31339638579237) (lf 16846266603) (lf 1135012670153392192)) (node (node (lf 14161240211) (lf 8560181060790966075442) (lf 14161240211) (lf 14161240211)) (lf 1581247) (lf 8389566517) (lf 15033794604)) (node (lf 121506572181645) (lf 1843407) (lf 17249050865) (lf 14966882372)) (node (lf 31338833158153) (lf 778319) (lf 3252619) (lf 93467883945996)))) (node (node (node (node (lf 1335429) (lf 97866467393556) (lf 1335429) (lf 1335429)) (lf 129204361732267) (lf 1925283) (lf 774708756574732316)) (node (node (lf 95117487743115) (lf 8560199070791429079082) (lf 95117487743115) (lf 95117487743115)) (lf 7010591510958326464662) (lf 16980517101) (lf 15033565200)) (node (node (lf 10134659209) (lf 9003002015344788996178) (lf 10134659209) (lf 10134659209)) (lf 1035941177349128326) (lf 16980599003) (lf 12885426228)) (node (lf 4362346525) (lf 7852499027) (lf 3490077) (lf 630578717038575624))) (node (node (node (lf 2483200005) (lf 8117513229723985657876) (lf 2483200005) (lf 2483200005)) (lf 59926403915789) (lf 16443613413) (lf 819749701120606252)) (node (node (lf 9731956875) (lf 108864805060676) (lf 9731956875) (lf 9731956875)) (lf 12550824107) (lf 16040911055) (lf 123156577026088)) (node (lf 6107144219) (lf 13893197963) (lf 17249050861) (lf 138552290541646)) (node (lf 1368227) (lf 1108007568553951430) (lf 3359035) (lf 1098953083654012936))) (node (node (node (lf 11208417415) (lf 14764703780) (lf 11208417415) (lf 11208417415)) (lf 8781505959233624260750) (lf 132506789388457) (lf 1080963977066709046)) (node (node (lf 88520417976457) (lf 127557442535506) (lf 88520417976457) (lf 88520417976457)) (lf 16980123821) (lf 7852679219) (lf 1135001672419278892)) (node (lf 10478164982626875817996) (lf 1062970471896088716) (lf 2056431) (lf 14966489108)) (node (lf 6715398561535624495238) (lf 8389369885) (lf 3490139) (lf 9002812823478508863496))) (node (node (node (lf 11476770955) (lf 1044956066809085988) (lf 11476770955) (lf 11476770955)) (lf 64324987412517) (lf 16040943787) (lf 1135026963804553306)) (node (node (lf 29139004465171) (lf 8117450199120411656248) (lf 29139004465171) (lf 29139004465171)) (lf 1441187619047669792) (lf 16443654372) (lf 819750793317351470)) (node (lf 270351) (lf 15101190289) (lf 17248952513) (lf 14765514844)) (node (lf 10920940896786378440712) (lf 1827023) (lf 3416479) (lf 108861046964236)))) (node (node (node (node (lf 1204363) (lf 111060607123476) (lf 1204363) (lf 1204363)) (lf 102816082649227) (lf 7315726437) (lf 927831143905607708)) (node (node (lf 95117487743109) (lf 115460666966066) (lf 95117487743109) (lf 95117487743109)) (lf 9076653868811560468630) (lf 16980484269) (lf 92369446043676)) (node (lf 12416458901) (lf 4765294601) (lf 16846119099) (lf 1835060)) (node (lf 12953329821) (lf 7852417045) (lf 3178789) (lf 666607514057605128))) (node (node (node (lf 13221568645) (lf 8707908119275567382548) (lf 13221568645) (lf 13221568645)) (lf 129753983303820) (lf 16040927463) (lf 117659288231980)) (node (node (lf 11745222795) (lf 127556503011396) (lf 11745222795) (lf 11745222795)) (lf 16845856939) (lf 1974385) (lf 105564391079976)) (node (lf 12550643867) (lf 1663173) (lf 16980484317) (lf 1135030266030424154)) (node (lf 88255274414894044227608610) (lf 9076798001593970114710) (lf 3408193) (lf 101164197019656))) (node (node (node (lf 2751602697) (lf 882803388063301668) (lf 2751602697) (lf 2751602697)) (lf 102816619585683) (lf 128108541542568) (lf 123157785894970)) (node (node (lf 3422724115) (lf 129757136912476) (lf 3422724115) (lf 3422724115)) (lf 138551351525548) (lf 16443662547) (lf 7084387488397454164012)) (node (lf 10537361549) (lf 13893198023) (lf 2023615) (lf 1564708)) (node (lf 8486322024707295297670) (lf 16980353243) (lf 3244397) (lf 9002902895471056437256))) (node (node (node (lf 11476885643) (lf 101166210285606) (lf 11476885643) (lf 11476885643)) (lf 64325255864341) (lf 1941613) (lf 16912769148)) (node (node (lf 10537312389) (lf 9002956965054864048184) (lf 10537312389) (lf 10537312389)) (lf 17248559289) (lf 16577880279) (lf 105564793733166)) (node (lf 1319063) (lf 16175079569) (lf 3293443) (lf 15839256684)) (node (lf 128105521160329) (lf 106994141370981130044981282) (lf 113260637044803) (lf 134149814779916)))) (node (node (node (node (lf 7158066364012550996100) (lf 134150351650836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8633913991695816810658) (lf 7315693637) (lf 774711505823563816)) (node (node (lf 10537246853) (lf 107764488110136) (lf 10537246853) (lf 10537246853)) (lf 35737953542185) (lf 7584210991) (lf 10469408796)) (node (lf 87970997764232) (lf 860229) (lf 14020102025499227619420) (lf 105565330604086)) (node (lf 1843361) (lf 958533) (lf 3424553) (lf 8559955857719852957704))) (node (node (node (lf 2617319431) (lf 1098969576328445988) (lf 2617319431) (lf 2617319431)) (lf 96218744414351) (lf 16040911047) (lf 11678277678)) (node (node (lf 13892968591) (lf 120959567364166) (lf 13892968591) (lf 13892968591)) (lf 9224227823600260169882) (lf 1657395039200706664) (lf 131952670539816)) (node (lf 12550627467) (lf 13624713357) (lf 1007727) (lf 860264503768612872)) (node (lf 1368103) (lf 138003407855771) (lf 3522881) (lf 120955406614536))) (node (node (node (lf 11342520453) (lf 891813885987192868) (lf 11342520453) (lf 11342520453)) (lf 1089973376620322978) (lf 7315742795) (lf 117660630409280)) (node (node (lf 14161191059) (lf 134156257230956) (lf 14161191059) (lf 14161191059)) (lf 138551351410844) (lf 16846315731) (lf 963883581498310700)) (node (lf 121506840682645) (lf 13893165199) (lf 2105473) (lf 12819185706)) (node (lf 57727112241189) (lf 15101304989) (lf 3457393) (lf 8559955859918876213260))) (node (node (node (lf 1155085) (lf 9002812839971183280166) (lf 1155085) (lf 1155085)) (lf 65424633159703) (lf 13429734148749317144620) (lf 94567664025616)) (node (node (lf 1237127) (lf 8560199085085080240196) (lf 1237127) (lf 1237127)) (lf 1614019) (lf 16577650871) (lf 15033810990)) (node (lf 1269903) (lf 981902380672499858) (lf 3326221) (lf 1098983324787834936)) (node (lf 1044936279962468488) (lf 1876163) (lf 89619861766160) (lf 8560199054298754662412))))) (node (node (node (node (node (lf 1106053) (lf 1044916484390027284) (lf 1106053) (lf 1106053)) (lf 90068884532266470469812234) (lf 1892515) (lf 10939924496)) (node (node (lf 9887652997286160605194) (lf 127554758180906) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 135802102669479) (lf 15906726061) (lf 963875883037753360)) (node (node (lf 12282159239) (lf 8707908145663846449220) (lf 12282159239) (lf 12282159239)) (lf 125357547602052) (lf 8255135803) (lf 864791188308672564)) (node (lf 1564815) (lf 958547) (lf 3522833) (lf 1004418178912763974))) (node (node (node (lf 1409392645) (lf 8560172037099036901396) (lf 1409392645) (lf 1409392645)) (lf 24741897609229) (lf 15906709733) (lf 1080956280485314600)) (node (node (lf 3154255887) (lf 127555697705016) (lf 3154255887) (lf 3154255887)) (lf 1531963) (lf 16175194287) (lf 963864889531924520)) (node (lf 1269787) (lf 12175328513094792527882) (lf 16980599005) (lf 131954281152576)) (node (lf 303139) (lf 7852498965) (lf 3408175) (lf 882780298319003656))) (node (node (node (lf 13355786375) (lf 13288128548) (lf 13355786375) (lf 13355786375)) (lf 1071961176664260774) (lf 1908841) (lf 138549404860468)) (node (node (lf 79724190736521) (lf 127556905664586) (lf 79724190736521) (lf 79724190736521)) (lf 16980074669) (lf 17248952553) (lf 864785690750517292)) (node (lf 51129237020685) (lf 1810573) (lf 2105567) (lf 860280996711710732)) (node (lf 127005875314855) (lf 8389369947) (lf 3408207) (lf 7231925392399170682888))) (node (node (node (lf 5033517067) (lf 1098986069003108388) (lf 5033517067) (lf 5033517067)) (lf 31339638579221) (lf 15906726091) (lf 981897979403911246)) (node (node (lf 14161436819) (lf 9002902918560800620594) (lf 14161436819) (lf 14161436819)) (lf 1564859) (lf 138554908754148) (lf 1135030262943416364)) (node (lf 14832345237) (lf 1974479) (lf 17249050849) (lf 13289119814)) (node (lf 57728185999397) (lf 1843423) (lf 3449251) (lf 97865930522636)))) (node (node (node (node (lf 1138823) (lf 101165002326036) (lf 1138823) (lf 1138823)) (lf 102815948431499) (lf 1990851) (lf 89620667072540)) (node (node (lf 9731940491) (lf 101167015591986) (lf 9731940491) (lf 9731940491)) (lf 9076653869361651925158) (lf 16175177901) (lf 131951059927056)) (node (node (lf 12416376981) (lf 8707908158857985982556) (lf 12416376981) (lf 12416376981)) (lf 1035945575395639430) (lf 16980598971) (lf 13825065012)) (node (lf 4362346513) (lf 6241804309) (lf 3522845) (lf 76974940848136))) (node (node (node (lf 4630814725) (lf 9002956945263654748180) (lf 4630814725) (lf 4630814725)) (lf 11611234445) (lf 15906676933) (lf 837764099630121004)) (node (node (lf 9731956871) (lf 111063828348996) (lf 9731956871) (lf 9731956871)) (lf 12550824091) (lf 16040911023) (lf 11274715176)) (node (lf 6107389979) (lf 15772377291) (lf 17249050845) (lf 1835222)) (node (lf 1400995) (lf 999917328870719638) (lf 3391803) (lf 91268592222216))) (node (node (node (lf 13355901063) (lf 15570108452) (lf 13355901063) (lf 13355901063)) (lf 32439284441139) (lf 131957033582820) (lf 12215148598)) (node (node (lf 9731940489) (lf 129756465823826) (lf 9731940489) (lf 9731940489)) (lf 16980123805) (lf 7986896979) (lf 7084369473998944649260)) (node (lf 86322065875085) (lf 1695823) (lf 2056415) (lf 1004410478975811604)) (node (lf 8486322024707362447522) (lf 15101305051) (lf 3318163) (lf 9002839845076273135624))) (node (node (node (lf 13624254603) (lf 1062977062656868388) (lf 13624254603) (lf 13624254603)) (lf 64324987412501) (lf 16846250155) (lf 1835171)) (node (node (lf 29139004465157) (lf 9002893914660080746552) (lf 29139004465157) (lf 29139004465157)) (lf 1441222253865320504) (lf 138554908754148) (lf 11677368366)) (node (lf 221199) (lf 1974497) (lf 17248821441) (lf 14967079004)) (node (lf 101716168335497) (lf 17248821409) (lf 3539325) (lf 120955675049996)))) (node (node (node (node (lf 1335435) (lf 120956211920916) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 7047258181) (lf 981874339434151964)) (node (node (lf 9731940485) (lf 120958225186866) (lf 9731940485) (lf 9731940485)) (lf 1515577) (lf 9298240007368016167084) (lf 94568469331996)) (node (lf 12416360585) (lf 860231) (lf 9298289549712696230074) (lf 138553498501172)) (node (lf 15100813469) (lf 761925) (lf 3227941) (lf 81372987424776))) (node (node (node (lf 10000375941) (lf 9003056024455457079316) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 16577798375) (lf 981879287706239020)) (node (node (lf 13892706443) (lf 129755526299716) (lf 13892706443) (lf 13892706443)) (lf 16845856923) (lf 1657386792662171752) (lf 113260972589096)) (node (lf 14698127515) (lf 1810635) (lf 9445872513900345131228) (lf 16107962480)) (node (lf 88255274378863047984037892) (lf 104576584825608357357961242) (lf 3440961) (lf 107761266884616))) (node (node (node (lf 9731907719) (lf 891810587452260388) (lf 9731907719) (lf 9731907719)) (lf 133603213631667) (lf 131957033582760) (lf 12483584058)) (node (node (lf 10134659219) (lf 134155183489116) (lf 10134659219) (lf 10134659219)) (lf 138551351525532) (lf 16443662515) (lf 963875884916801580)) (node (lf 14832345243) (lf 16040714443) (lf 1958111) (lf 105015708942372)) (node (lf 1384489) (lf 14832853149) (lf 3342701) (lf 9003056017858387312648))) (node (node (node (lf 13624369291) (lf 120957419880486) (lf 13624369291) (lf 13624369291)) (lf 64324987297813) (lf 68727060930667) (lf 92368640737296)) (node (node (lf 85771907383428) (lf 8707854095871248138296) (lf 85771907383428) (lf 85771907383428)) (lf 1153027620231119008) (lf 16577880247) (lf 8855364992568851546158)) (node (lf 1319055) (lf 131956429406352) (lf 3178765) (lf 16376127604)) (node (lf 101166412513416) (lf 1892581) (lf 15033720899) (lf 8560090967907697573900)))) (node (node (node (node (lf 1089541) (lf 7305712375291212873748) (lf 1089541) (lf 1089541)) (lf 8633859947400709554314) (lf 7315693605) (lf 92369915904040)) (node (node (lf 11610988677) (lf 108863999754296) (lf 11610988677) (lf 11610988677)) (lf 12953526455) (lf 7449731119) (lf 105563585773596)) (node (lf 101165808402580) (lf 565257) (lf 14020102025499227553884) (lf 15033876534)) (node (lf 12953329809) (lf 565269) (lf 3162411) (lf 9002677715489687502856))) (node (node (node (lf 2617434119) (lf 11408850980) (lf 2617434119) (lf 2617434119)) (lf 131403384971431) (lf 16040911015) (lf 105564055535668)) (node (node (lf 7600842263877932630150) (lf 127556637229126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12953542829) (lf 16175194349) (lf 138549740404776)) (node (lf 14698111115) (lf 1810629) (lf 115457138689183988937637950) (lf 12818907144)) (node (lf 30239724216359) (lf 8191345281055680184474) (lf 3547567) (lf 127552476479496))) (node (node (node (lf 11342585993) (lf 1062950674377408548) (lf 11342585993) (lf 11342585993)) (lf 1089971177395601554) (lf 7315742763) (lf 981890282822516800)) (node (node (lf 12013723795) (lf 7231952437086679138354) (lf 12013723795) (lf 12013723795)) (lf 532543) (lf 16846315699) (lf 1008919577772015660)) (node (lf 10805813389) (lf 16040714383) (lf 8658067569) (lf 12819251250)) (node (lf 31338833174537) (lf 139103322218653) (lf 3482023) (lf 9395535884))) (node (node (node (lf 15944059559947) (lf 9002839861568947552294) (lf 15944059559947) (lf 15944059559947)) (lf 101717107957927) (lf 13429788191944845590572) (lf 1008901983706660880)) (node (node (lf 1499287) (lf 8117513256112264724548) (lf 1499287) (lf 1499287)) (lf 1630403) (lf 1112522164304265398) (lf 1135030263077634094)) (node (lf 1564827) (lf 1089988771729391762) (lf 3375377) (lf 891820491177246788)) (node (lf 127555698237576) (lf 1876131) (lf 864780748316999696) (lf 8707908114877520871436))))) (node (node (node (node (node (lf 1138821) (lf 91269397528596) (lf 1138821) (lf 1138821)) (lf 102816082665643) (lf 1990891) (lf 13087408144)) (node (node (lf 9887652997285959254020) (lf 129753781469226) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 100617327796375) (lf 139104396091621) (lf 105562780467216)) (node (node (lf 14429642887) (lf 9003056050843736145988) (lf 14429642887) (lf 14429642887)) (lf 1035945575865442498) (lf 16980599027) (lf 1080963973643681844)) (node (lf 8191210140627507527822) (lf 679957) (lf 3391773) (lf 1099000918718709842))) (node (node (node (lf 2483134469) (lf 9002893894868871446548) (lf 2483134469) (lf 2483134469)) (lf 59926403964965) (lf 16443580645) (lf 11275624488)) (node (node (lf 5301739535) (lf 129754720993336) (lf 5301739535) (lf 5301739535)) (lf 11585104751532957909018) (lf 16040943823) (lf 1008900885805629480)) (node (lf 1946378259) (lf 12175328519691862294538) (lf 141304224719085) (lf 138551351017536)) (node (lf 352291) (lf 7852302357) (lf 3506479) (lf 891787497707962376))) (node (node (node (lf 11208351879) (lf 13556596772) (lf 11208351879) (lf 11208351879)) (lf 1071961176664260750) (lf 7584161833) (lf 864791194952532022)) (node (node (lf 9731956877) (lf 134153975529546) (lf 9731956877) (lf 9731956877)) (lf 16980074653) (lf 1153054011731837160) (lf 123156845461548)) (node (lf 10477894764999764770828) (lf 1941645) (lf 2105535) (lf 12818939916)) (node (lf 100617059360903) (lf 6241869853) (lf 3490127) (lf 7305712368694143107080))) (node (node (node (lf 9597722763) (lf 1044943972181000228) (lf 9597722763) (lf 9597722763)) (lf 64325255864371) (lf 15906726059) (lf 1135020366734786638)) (node (node (lf 7748434236364146507923) (lf 9003056040948131495986) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564855) (lf 138554908754148) (lf 131952938975276)) (node (lf 14832345229) (lf 1695889) (lf 17249050817) (lf 13557555274)) (node (lf 57727112224777) (lf 1827035) (lf 3187075) (lf 101164465455116)))) (node (node (node (node (lf 1204359) (lf 107762072190996) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 1990819) (lf 837759151358033948)) (node (node (lf 10537246859) (lf 107764085456946) (lf 10537246859) (lf 10537246859)) (lf 9076653869361651925142) (lf 16980484325) (lf 138548129792016)) (node (node (lf 12416376969) (lf 9003056064037875679324) (lf 12416376969) (lf 12416376969)) (lf 581701) (lf 16846315739) (lf 123159932780596)) (node (lf 1319069) (lf 7852417093) (lf 3473695) (lf 7231754255613330292744))) (node (node (node (lf 9463472261) (lf 8560280123490093989908) (lf 9463472261) (lf 9463472261)) (lf 15906218155) (lf 16443547845) (lf 864785697394393132)) (node (node (lf 11745239183) (lf 115461874925636) (lf 11745239183) (lf 11745239183)) (lf 16845856947) (lf 16040714415) (lf 100066832859176)) (node (lf 10537361555) (lf 14698504331) (lf 16980549869) (lf 138553499238524)) (node (lf 1466531) (lf 1108007568553951382) (lf 3350935) (lf 93467615510536))) (node (node (node (lf 13356032135) (lf 15838576676) (lf 13356032135) (lf 13356032135)) (lf 32439150206995) (lf 1080992019110461608) (lf 864793393975787578)) (node (node (lf 10805715081) (lf 134154512400466) (lf 10805715081) (lf 10805715081)) (lf 16979959965) (lf 16577896691) (lf 1008906383632285740)) (node (lf 10537361557) (lf 12322920488879339945998) (lf 2056383) (lf 1004418175557320724)) (node (lf 8486285992611741450374) (lf 139103322218715) (lf 3514795) (lf 8560172030501967134728))) (node (node (node (lf 11476787339) (lf 1099005860212703268) (lf 11476787339) (lf 11476787339)) (lf 31339638464533) (lf 15772246187) (lf 138553498820732)) (node (node (lf 3557007381) (lf 8707773031077955321912) (lf 3557007381) (lf 3557007381)) (lf 11806492703664705568800) (lf 16913440996) (lf 102266258800686)) (node (lf 86441664369572614215221262) (lf 1843345) (lf 1157563658807279808) (lf 15570821224)) (node (lf 128105521160359) (lf 1153045214564941984) (lf 3359103) (lf 127552744914956)))) (node (node (node (node (lf 1597579) (lf 127553281785876) (lf 1597579) (lf 1597579)) (lf 129205167022219) (lf 7047258149) (lf 123156242333724)) (node (node (lf 10537279629) (lf 127555295051826) (lf 10537279629) (lf 10537279629)) (lf 35737953558581) (lf 1957999) (lf 1008901984511967260)) (node (lf 12416458889) (lf 581641) (lf 2072701) (lf 16107044916)) (node (lf 1319057) (lf 958557) (lf 3309861) (lf 6567707497755597504520))) (node (node (node (lf 13221601413) (lf 11140382756) (lf 13221601413) (lf 13221601413)) (lf 11142328850567594852366) (lf 15638257863) (lf 123156846370860)) (node (node (lf 11745222791) (lf 134153572876356) (lf 11745222791) (lf 11745222791)) (lf 138001260109995) (lf 1657395039200723052) (lf 15033761832)) (node (lf 12550627475) (lf 1941707) (lf 1056891) (lf 16913268860)) (node (lf 88255274414891845003001860) (lf 104576584825608357357895706) (lf 3473729) (lf 108860778528776))) (node (node (node (lf 11342520455) (lf 1044932977064558628) (lf 11342520455) (lf 11342520455)) (lf 133602945163411) (lf 131957033566376) (lf 927847087293972544)) (node (node (lf 10403094675) (lf 129757942218856) (lf 10403094675) (lf 10403094675)) (lf 1135012671697289372) (lf 16577880275) (lf 1008911881190506540)) (node (lf 88521223348365) (lf 13893197967) (lf 1958079) (lf 127556167467044)) (node (lf 31338833174565) (lf 139103053766813) (lf 3375473) (lf 666609713080860684))) (node (node (node (lf 13624500363) (lf 127554489745446) (lf 13624500363) (lf 13624500363)) (lf 1499191) (lf 68727060930661) (lf 7084324422609508073488)) (node (node (lf 1237015) (lf 9003002001051137835064) (lf 1237015) (lf 1237015)) (lf 581699) (lf 16577781975) (lf 113261375242286)) (node (lf 1564833) (lf 133605361377491) (lf 3244301) (lf 860288695843356722)) (node (lf 127555698237606) (lf 1925349) (lf 734172510832263184) (lf 8707691942095406694412)))) (node (node (node (node (lf 872488965) (lf 8560090972305744085012) (lf 872488965) (lf 872488965)) (lf 8633913990596238000266) (lf 7852564549) (lf 819747502097350696)) (node (node (lf 11611119757) (lf 111063023042616) (lf 11611119757) (lf 11611119757)) (lf 12416639145) (lf 16175194347) (lf 1008926173768138780)) (node (lf 101165137297544) (lf 7046995977) (lf 139105067245805) (lf 113262583201856)) (node (lf 15100813457) (lf 958485) (lf 3309867) (lf 9127100424))) (node (node (node (lf 9597689991) (lf 11945787428) (lf 9597689991) (lf 9597689991)) (lf 131403384971407) (lf 16577781959) (lf 113260637044788)) (node (node (lf 1224996691971784716) (lf 129755660517446) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 12953542813) (lf 16175194345) (lf 7084333445201925619756)) (node (lf 14698373275) (lf 1941701) (lf 2105595) (lf 882810539452432392)) (node (lf 100617059377319) (lf 9224371956933029675162) (lf 3162443) (lf 129751499767816))) (node (node (node (lf 756683911430455428) (lf 891820483057057828) (lf 756683911430455428) (lf 756683911430455428)) (lf 1089973376418857106) (lf 7181262891) (lf 123158188548160)) (node (node (lf 14161207443) (lf 7305793456577180106802) (lf 14161207443) (lf 14161207443)) (lf 516155) (lf 16309182643) (lf 14362705964)) (node (lf 14832378013) (lf 131405532717255) (lf 8658067521) (lf 12819300408)) (node (lf 57728185999399) (lf 16980353181) (lf 3506545) (lf 1044912086343516172))) (node (node (node (lf 15944059559941) (lf 101166478721066) (lf 15944059559941) (lf 15944059559941)) (lf 101717107957911) (lf 139104396091627) (lf 8855220860888101011472)) (node (node (lf 1761431) (lf 9002956971651933814852) (lf 1761431) (lf 1761431)) (lf 1663171) (lf 2056315) (lf 131953073193006)) (node (lf 1826971) (lf 1089990970752647314) (lf 3408145) (lf 1004411581708681284)) (node (lf 32438747504683) (lf 1925351) (lf 927831143100301328) (lf 9003056020057410568204))))))
set_option maxRecDepth 524288 in
private def p18055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a1b5c36b110f063c1ed83ee86d71a6c38c88870e160b6c16a855f03160daa376c0c1014e0d8c386436b8e260bc42db85c90b72160c4ac836b0d060dce19280c10dda028c0538207048e12bc386436b8d5a0dcc1b587170e1a262e22384990971221e443893a930f12941234983895e091a4b1c49d0471221e4438712919f26bc467488792b21e7c08a88871001256635680530d060dcc190831d109a210c21484568b0b03042c284b8876b14041da45d98bb214722d0c181024107860f0884c85eb0b8c17a43f38b420fca4a3c19312cd010601f8041030d24ee0cc8966926f02fc25b85858b0a178220fc843083e2142443c4e9137917c625282448bdf039426f825e8bd7001400780f48bd30ba44d945e7806a251a1aac2ff06a9095e17382568bc70b9c4c545dd85d2260a2edc1ab136917462ae85e68b9f0b844c345a9845616a21f0c3e112c517360bb89368b9700ac49d40cb805e032a2dec02f12b108de17082368407069c1014325831a221a11cc2e104710bbe17c8324836f06940db41b3834a06ca16ec2dd05dd0bb616e82ec85d70b7417543b787c20eda1a7c3e3069d16ee2de85ba8b0b16f42c2416f8b9e05ba2c5c5cf0b15171e2e785c68b5f173c2e545838b9e160a2ccc5af0b3115ee2d7857a8007173400145798b9a15e22e4c5dd0bb5170e2f585e88b8317ac2e445ad8bd616b229ec5f10a7916ae2f885c28b2317c42d5458f8bc617022bbc5e30aed14f62f7853c87e717441f9416f8b2205ba2b9c58f02dd000e2b980028ae315c400142df86a60cc2153c2df054d0aa616f82a8876b0f841da435187c60d42193c2f9064d1e261ce8788860b0bec18242f583420bd24cac1ab132925fe1f4897e933706b44cd49978602265a4bdc45f12f506e620e81b892a301144a8493d835e24f249ac2e9126927062148920848b0ba4122424b85d2092a1b0c3eb06c108660d68218843b06b410e421b835a086a198c2ff066113be0d784ee851b0b9c146429185ce0a42149c2e705250aee17282ba83a306ac0e841cd835607320e9c1ab03a5087e0d6821e84b306bc12c425d835e09721bdc30106f5072e0d581ca861b0bf418643b387d20eca1d8c3e907610ebe1f483ae85170b9c145428f85ce0a3a130c1af04c1096e0d7825a84bf06bc12f4221835a0882185c2fd06150c1e17e830686130bf4184437f86020dfa1d5c3e907550eb61f483ac87df0f941f743bf87ce0efa1dec3e707790f061f383c086f30c041bc4985835a261249cc3e91271256e0d7895a92870b9c4a14931835624c24dfc047039d26f61cf88509377053c0c345e58802139a2cdc5e50b3526e60238186936f129426349b5808e26c40e749b38ab209040c349b1816e02cc00d49af870a0e7c1cd882086fb0c041be49ad825205224d5c39311f926a621284528b1b16f42c6430580660c124d3c43908a52696250849f0821268e17380fd0515268621c844e933f20c44818391121526762a085490a690df626f837c919f22dc40d8391119d0df6072837c93370bfc2378410933305c40bc81188b4316bc2d0499781b60dfa4cac04303a10de61f383e906f10946220843d0ab106a60d482509327063c08c49918602036c1be498f86020df24c6c1970241262e07e829093130bf421b830a924f06ac21c81cc8b47249c2d14987814a08e24c2c46f00ee087a124c2e90491260e1228981895a12a42084205834e018410242f58ada0bd21aac355066125fe07f83ae92fb05c40bc811a92f7069c032820492f305c40bc812092ef10ac29784e692eb14c4274451587fe100428a471b88861c6a4b9c0ef029125c624d82e1014a08da2ecc5e90bd617622f3c49b08f212da2d4c41d08ba069c03081b9040616742c941238bce16a208fc11f02e6048a12bc01b0202095c147496f87d224744b6c01b025e061a4b5c5b112d317c42d145878bd6161a284c0ff0241141e28485070821073e0d581ce8e3706ac38d496785c60bd24b2c427089d258e09583b692c3126c25c495f806a035400d495d81fa066414e812092b7137c072825c833b02bc0ce80d092b3033402f49578a1a15624aac5630a69254e2e9859492a30fec1fa830a83730694013822b0371253e22d847a929b1174114847a9297066408e4949831e04724a3c0a1029a055c0c349458562061a2e9c5e30ba5032e0ae80cb0141250e27d8109051d250603489408b7f16fc2f385929283019c49fc1110216061a49ec4dd0a26097a49dc42104ea06e249cc4fb02120eba49bc17502e609242a88290926b1294124493380d60282498c43903de0a0c02581d0925f044c496c10d030d24ae22d847c81ab035c06a8186848f0ba4123492987d612bc1b04917835e245a493c5f10bad24962f385be8b3b179c2ce492381fe061a121c2e90485248617d8304923f036c07a45818bba160248ec103020e006a080c1050202006a48dc0fb01f2006a443c0a501811c6e02781d085e30b7417844ef81b20972274c4ef07f213a2357c71b052e0a6c357471b8e360a6435947e38fc608ac443483d8fba213c114883c923308ac3f9491781b2135412e4915831e03f4090491387420e2447941b5834a06d23ebc0470096061a3c5c03501e91e261c183951055007e3c58789003e008c3eb47898f161e4c01387888f170084012802b0f15) (ReplayFast.packedGroup 6 0xcec5348a708e771d643a9802d003a0b9c174873b0086074c1fa89210ec11cee3a98023004e00b43be873f0e751df64bd876e8e7f1d6453283410e7d15d62ba892505dd1cfe39f83190ef929c63ac822314c21d843b9875b069208943a3497b85ce1d64174892703e21cf4538875914ca25ec3b04a718eb20b9c174843903a600144e04a6f830605dc0904a59884e14c452c497b86261d9222fc4c108990fce22f83f312f5298617282e705d2086c530821894630b94173826181b209822d1ca310b46173a536c40709cd29ae17382e30545020e030808294d3153c172855705ce0ba41118a6907fe11c40e9800d043129a617282e90446089c10d875a94cf11bc03b822082df0f8c054816e94cb0b9c1748a638886013c0e94a6187fe283e00681d2810f018c507808694b7018c52d4a5f808a0c32032c06508be0c9a52ec063010d296e2cb8579010d296626984e494af00e44e04a4585ca0ba45224a5585ca0ba43644a5389aa096a528c57b010d293e03080868aef15dc2ca4a4d80721a0a525c52f09d1292626989ae948f14cc16a4a4580d60862521c4370619290628b8a3f82860b5251ec039124128ee2178304947310a41824a3789a6265a51ac2e705d228ce02181ca9463126c25b4a2f8ac2276e0c689da945b06b40d582448e27137438949eb803626c44f54a2b833603fc1f7854107610d3e054834e945303fc08d4a278a8215442634a25827e144c1df4a23815602b400d4a21826204bc2c0c0590b01271e4e382dc854f04a428182a6943f13e41494a1d917a0c4c4594a1b83c6213250cc7b3114a079c4204a17893212da2c4c5c90b11257e03581ad12bd28563f7822b1099284e3f3822b10812466428891911b5284607180df030d283e1e48326941b0b940998186865b04d419683c0941708943a94a098262276605a89d893a707fc4e94a0788ce08724b9c4d509d51c660c689710ac225a42d882dc8a0b04ac1e389728553141415444578a7a1c6222ac45507ea115a502c3310695071e05b81c7049115ce2b980be940700bc05049fd93fa04e412c4a018856139a4f8c4af13e127f64ad89fd04b527fe13587c093fb13741df49fb851613d412f49f981b209624fbc109076127d607f83b093e726c412443bd86020bfc1de49f181760922154c1ff12e227c4154432f865e04f41e049378aba062423c8081126d27c62d685a493df00d405049eb8412091a4efc1bf048a090c2a881810521260e221804f0619049e05d898281d703ac09349b58062010400d49af884e13aa491c3f7080e13aa2e2c12f0262006a2c0c055003515ce2c085728b8317042e247198bae12da2c2c44700a616122bdc57b0ba91c5e2798558869f12741a7471389b21562388c921069508de24e8236829704a40a5470b8abe0bc2376c0a5017d1b26233821a8d0710bc490453b87d2248a0dcc1b90e251476178851d0b8616ca0dcc36d03710dce07980f1003506e6389871706e606e4166836f0e161a0c2b0818d0dd906e638981b906de1a0a0dcc713037214ec0c689dd0e1514ee38b87190aba0dcc38983db0d92088c23c89af0e160b4c4e781330b6616dc2e185c9096e26d429d8711078a14724d7c9df0e251b261b987130e2e1c642ae86c905921c2c376c9cf0b6e17242dc85c70b061bb234dc08113dd0dce4d783728953090c12484a9043d0dce1b989eb0e2d0dce341871306e61a6c385437386e61c4c2b285ed037127be05281ff017e25c44b4857c93db060408c49eb86da1c4a4e8c19b07dd1c3605483508d371a6c4e885b70b9216e42e385830ac2062c376c70d0dd90dce1b9871293d315ac2f6c1990bd9049e093814893cf01744f2c19701a1278e07e828e86e70dcc1b6871686e706e41b989dd05b50dce38c855d0d36277c38582d503160dbc34189d10b7216dc2c185c70b920dcc386c3630e1a12644f0c0a706a20c6425c49df837227762b681a10bd9276e17889c7017d275624d89d493af081c12349d593a216ec25b45ed8542259a2c6c58d0bd9274e0968505055127361108232939705d40c0811a910f010c0e741b983721c4a356c439039d14de4e382f083730db40dc8712896b04d41e0445989320d3a1dbc053018106e60dc855b0d5a15b4385836f06c61a0c386818d00a6272a1b5c12b079214041db41b98d5a221c4e687130e2e1ab4443869b0a6e1c2c4e885b70b9216e42c185610316145c1b5836f0d06111c02984b9096a030c22c841d045606e4384c95308f914de34d86ad0e2e221c1b582cb05821b24384871302520dbc341844713ae014c2be858313a616442ef85370552089c25a488793aa221c38949b58e32157436482d308f2144c25b83c1093226d24ecc32b00f105b628185d1093607fc2eb89690b2205b411b49d593aa1c4a4ebc36f0d06062402986ec93ab1a6c38b87190aba1ab41b78683088e014c4e9c18906c61bb438685830932177c25c4329865214e609f8513078112ee2a883b0896b12ec29c84b493a3062c4e7c56105e12736166870b0e260dbc1b683630d061c5c3868053031a15844e5c0a705e2272606089c78b0616e21b5c36b0e25271608f80fd0545270e2138452937b172425c49b586521c321b5c19b06d617861ec83ee8b7716ec2f049b3832a0fba4d7c36f0e2505b60b682a886d70dac38949598082)) (q (ReplayFast.packedGroup 6 0x10f40e7441f883e108421188b69643089c4044b15916e0e7c40741e183c21ef458a879e83c32c840f088369643079c0ec8876963f1ef40f2879e962b079c0ed87ac8f5f1efc3cf82270f5d287650e87bd0f6e0c443da4a1d943a0c6418f88aa913b246c090470984561c2226fc4df16290c4e44d889d06261eca58ecb1d117a0c3c4594b1d862a0c6c4554b1b96361ef418e88b296332c644264b1b86420c6c3da4b19910a089c46b48239102089c421437b94220dea091c82b071e208a069c0d3024512de2b084b6962f16ec4e74083844a020a588c05b03f915560bc818100f2246a25ac5570aaa11ac1108b1100de061a1e8c3d109692c3e0fe81f700ae074a4dcc5570aaa2c3c4dc81d2962b03941bf420d841a01e2589c56105b92c460398b0c961f012c5794b0d88d60882585c42709552c2621484aa960f10ec183419f833e0fba044c17301112c061fa8b00960b070c12b4b03835a08ca580c3f709612bce2ab854b0aaa150c5794aff85760b5257ec06900ce061a254c037014108fe2ab8555047a08fc25449458aae1554575858d12892bee00280f495f30384156825895ef01241854abd93d62af257ac073030d2bce12881d295e3097c1494aef881e0dfa576c1ad035e1974565864e95d711ac10d4abb88762aea574c01106152b9e02e80fd053e2632572c1ab03e90a361ef848b15490416147828d020a073a0a4c3cb02912b8e230849495c306ac0d7828c895710cc226447b895611ea4b6c91b12d92b7e1d783ab020e0c2a56ec30105fa0eaa56dc1af0602137c2084ad9835a06ac55a4ac7826a05a2437c0bd030d1636037821c8293146c2c6814890af138c0dc43d787ae12d240fc013001e02f2402c109052516fe3e48803063216fa3e4c81f100a1f2443745bf8b7e2b1a3e4c26d04ea215a3d4c7a904d61f22561c19b103b0d0c1f74805903e2012401c81d100512a625481868f3b0424148479382ce2a922bbc0e11585020e01385770105000601380010aef15dc0da45bf8f261e7413487ca864f16fc193402b805606d256bc30b016e090a56ac04b03a12b4e10982d2900721a4401826d10a92b060348ac095a317bc1494acf826204ec16c4acd87a614d2565c13f05752b2602781ce958f1e4c3d544a982f612a41214ac5827e04d416c4ac3855a097a41ac825105220d253dc00514f520e613688389583054c0504abf83e6115242fc2a108a91e9642f87a5061e1e9a42fc317063a217a55ec10f07612aee1ac804f061512a6158807309512ae6158821e81130604068408580260282000c0890002021255bc04513112ad605782428dd3138c3744ab382e205ec06849eb808a0c2a234c35911f10fce14f84ee8323064406841b3883a06ca17cc2f907e5103651689ea86ab11a41aa4257881a095a417c18d105d048e13581228b47126c2d14ab1942a235a4eac56113a9278607089e08e77009c39d479785ca1e5a385c41b125505be170816e80c308a403043d58ad6259a0e1c105038506de01681b6865b0f5419645cb83161c2a22ec19b0a1106960d285ca840706bc0d682d305b604cc15d406180c211741014aaf81aa03d24fbc4fb13ed2ab621984350ab1286e0358067048d0efe09a83be8807100c1fd844c8a1f143c50d4aab809a0c22554c17902e605a250dc13506ee0f541df496b87aa0dfa47cc43b0615239e02481868387070c14848e5943207a60f48a1a905f0bac4b585ce90530e841d3882e903b207413582691051207640e827511c9207e47c88e704ea207a47cc26b04d220d246fc8f904d6237a3bcc08703b6075c3bc4a93810e076439e49e182fe05f42b6c71304bd129e24c80a70b7216dc2c185c70b922784060447b894e10421a8c0a709320d420d0c1a10ada0fba177c2ef08b60d34549847a954f01ac10f4aa58a86152c29a4aa3870e0e7c1ce878314e21e02550c16100d608b44f7474b947a1d2a54fc0d901e92a760f68994953705843c54a9984ba0aea54bc01301e92a5620b81b4952712cc1ba437987d20f9c1bc4a9180122482547ca690f012a36216892095170aac5424a8987121d8a543c46709292a1626a8a8381b2097a4bdc4d512f50de61bd8379150300241fc892094ff01dc237833094fb135412f4a7b801a028253cc2ab05a529de15582d0846f02a411b4a7589160dd2539c48b098d26f616e89bd0b6d29a61f483e714d129c6269837894d3036c1bd49b3808a0c221eec56507ba26ca28ec55f0a0214724abc1ab03ed1e5e2b189568f271e5c135826d0f251e5e3cb82750f41299620081d0946b08741ff81ce92f70aac12f42ef80c6116c177495388ba08a4102478f84fa0742265c27d04b906de01380230f1d06a608d81f30239048e21084cb036e06a4091859288fb117423e477d81b61e2a3b2c45d08f5117e212845e8eb30b941738a528e8b0b9417389f88e7f021c0dd81f48e7708ac0da41b383660cee4a9847a810f1d141a080870efa1d4c3ac81d503ce1d92043c77d06761cec3a98417036a164c2cb8595124a15e42e9873f06761d1439d87530efa105c3a38333067a1d9c3b5892b08b6021a39fc773067e1d1219dc74506061d4c3ac897b06761cfa4bdc759044629843a982250eb51d9651a873c8e8b1d843be875914ca0c443b2473f8eb2088c53087530e8a089c538433b8692) (ReplayFast.packedGroup 6 0x134426785588407143415d41b7831a0eda0cac0a912c504c6212844c818306344e380c08187126c0528584802f00dc4e0400187b606540618001036e28ac17d817d02620d8c29b801708ba053c101453f91aa0e5445b445d85fa011402d896e802f06541ed81b707de15040d083e5000203fc5068a2b06de005c56882a308ba04740798b3a88171f8c3f881e503be20da0dbc3dd036d0cc621f8558865f2ab422642ff8a2228720dbc32f07b6030c0db800106620bfc1dec13305a50cc619780c30002005c0ca83db06da0f941de8133141a05a407e80fb021a03cc198840b1636107e303845488170fd40e981f50807115458d43bd865e06dc169432f87b606820dbc2c907b606541b180c300020dbc00b836d07ca0cbc1f782030a8e06dc08689ba836f065410180f3122a048407d8aab036e0cc649083f508522c3c0e981e1037213a4357896d11510cbe1ed80c300020bfc09882c3002e0cbc0a784e916550cbe0198921085a0fdc4e642ff832a0f940b4893f0a8e0fba101c97d02d100061b1817b05f60004101800d06110bee06183db032a05a400b832e84070f6c061800100de0dbc0d0836d14560f740db833f0466114436f41b789d21a3c0dc84e311820c3c45b400186de005c05e804907b628ac0618203059e088c17d819503420604051836d028600fc1f781210ab6000419f8232800313a414a8a1d164e115439081d5083e1e941768001036e06d42dc818d0b2e160c2bc80c1149e0c5c441420387b6068410183dd05a5080e17d819507b6030c0bd816906da0b0c15f82c705fe0ef42018331144a144c10182bb06e60df40248a2a88070db41ed80c3058e0b0c17f82fb032a05ec0b480f301e206141f28403124210a41fa83fd085a2bdc4da837308a228ac02381e103f21a92201c36d07b60654061817b02d20b0c16382ff077a03c40c283e506962cfc24a845f15ee0ff44da8a1c877b03cc078818502f606541f283ff07ee102c4da83730092113456e42fb832a0f6c061817b02d203cc00b82fb0586163450383f708de1c4217dc2190442299c11783f70e21071e4c18249095e2c1a00bc19507b6100c0d68a6d01e603c443680c306da0f940d083ef07ba15042a183630a7e071c4bc871f05f6005c1de471f824203ec0d6889d081a2b4a0e3c249021a1c7c57481c703820a8a29fc1ad02f602cc4d882fb077b0bfc1de853e8807065453680f301e20f6c1b683ef0a8628b412389b105fa100a574c0f301e20ba44d8818702620dca56ec921143929b60ca83db018605a44be886d85d206541f2886d021629b409880b3030d29b60ca83db10da0d8c1f785430a8203cc078836d140a2b744d9840388060bec58e4a05945a006c4d88043049121b61ed819510da0fba4b6c1b909c61af2436c0c3032a0f6c0b4817b06de04c409a81331552150c1248247008604741b181ed00be00cc29f8985043e119c1a5453f845e14fa125c1ab04950046005801100bd1cae0c6886c8a7f082c502432f832a0f6c1b7836307de151c29f85410a7627d44bf8af70092100405e832f132d1c7e56e86688db70634178468f8d1e1c9c395873907f706342b083fa881315740c683fb894e0bc217fc2ff05f610241fd849506951b5620084ea8d13109c2268401135d1a162158a6d092919661b1871e8c0f07d41e8c439089905ae200844c81870f4404783db06da06541f281a107de0f742a383630682030c17e85370c0e0fd4200816b008a0dcc272859a82d70bf4047809b0a6e246c5a0816b00920dca303c2fd011e026c29b891b13d62bdc0b54537880a2ba2061c54113ea14fc061809f0cd2080c047809b1236058408d416b811e2c5408d40c38a8227d42a3853f0ab6025c0478b43013e025c03d86d500ae014404f8097011e026c03d80c302d6080c48d860713b61c820b5c153030d030e0b580c30d121a14346868f08f2126443640c382d6029c32c85370185196632c865712d91b5636a867b014e1b6a36ac6d513b619ea5a1c54300ae060405e8a2d168607cc58e4b43823a0dcc2018b1c87a30f6c1b6819507ca0fbc2a0853f0a8e0d8c1a0833907a2115458e809701362cec5a0814d168625fc29d8997168b100457b4b43811e2aac184804916292d065148aab02352cae59588b111aa0e9c40a4b3f87ea0ffc24a47e3914a1f8c4204b3d8746205a59dc04500bd2ce6458831f0f752cde45888c90722205259ac54b0a7e131a568c10913ee24e42888ad0966703f414945a7846e0d3c2e385a6966311242258506962b027c04b85e6959307bc22a45b585fa16d243bc23d16450c4646888bb062222c241ec7ef044a221220ac42308291c3624e870c8e77107439d43d78a160f5a3cec4fb0f3914462218ac8865b144419647f190ee075c42647e383b621ca2dac43b0821114641e89cf0fc608943f84433886610a4228459b962a0e6c1ce881a83d707ac2cd85b4965f011447c4b2d821e061a1afc43b06be27aa591c04316452cae595881b0742203a595c3a5074622da594c0af01a12c4e21e81cc896f12dc5894b278f1a0c743f449cf907a089c3f1498d81122632488c089023521b625b89ce8b77229444d831f0f6512de2dd84b6870f0e1c1cc890a90570e7c1cb838510551eb60f187ac8837105c4884415883610544364b25882e107421189049647))) (q (q (ReplayFast.packedGroup 6 0x2c318863905820fec317400b80ca000c01d8189049602945b180810dda28bc2bf8587001619ac2828644801700540a1800b014206bc0d682c10406049424e863c8077050c1258015035a002c30482c5058202842fc85fd139e2752001c0030bf6000c28b81430496019424d80a5126e18a415e836b0c7d000e032855d16c60a94125849b000600ec0528189126e03b40958501029100ee2ae824b0c0217e428083c908f217642e8400380ca15745b182a50496126c1708223057a2d8400185ff0c0217f41f180a9025614041e4851d05e20f8423b85b90b6216bc2e389690a7a0ed43868237086200ea001cb6300060f2432e83fb0cc9000e2ae8b63054a000c32e84ff0256052201dc4cd034d000e12580a50aba126c0d1872b145e1b6c23a807d00fe16e42d8858b0b06171c4b480eb064a25c411c803b040a167c00182f706a217ca076c62d16c618d2032c0650cd902fe12586570cc60b1c167864f0c5e07fc2d38237064616941eb85ad13a61972032c36d0ce100f6094818907c6092c05282e1034602fc2b9857d0afe25a42c885ab0b0e08dc0ca82a7069e052c0a38201007a093c1e480ed0ae2163c03244c98aca0f644e8449d8fba2db43f2436b849612741f1860d0312191417082db05aa18f411182a516c6157c2e586410b7216c42d98501079214742d785c712d214f42e1851b08320dac3868237086213240d34a2184e206e2301c0010c0505b60b68652940b20ec08d48e7809a239a4edc08113b527ce47e816880ef01dc237821c937f02e400d42bb8576061c11d89be8c67140c319443b875627dc279825c866310ec19842fd85fa2d2a4f0c2fd169926e617e89f281c70bf4071426d85fa09b2390c2fd0e4104e617e8138936b0bf450245c585fa17124d8c2fd1661269617e8ae8913b0bf444e455585fa155223dc2fd08f5160617e858093030bf4510440d85fa10324afc2fd14450dce17e8372923b0bf44af491b85fa260247ec2fd1369176e17e85da90f70bf44d245dd85fa1772283c2fd0a0d040617e810090770bf448d483985fa247200dc2fd0035104617e84108f9306ac0f0840b0f92045441c47c9835607842058115100d1d5e0748b69035e1d5c3e481db0437086c41f48399002076c40b4757835e06ac3ab883b04d221ea3abc1af035609d441c41df810e1d5c0ef875482ff05f40bf48e5872e23f2334c49b0cd10dde20083768187063406141b7814e06da21ec05111c908fe11f843c85f3103c17c4257881e095a016c02d16ad251654987528f5b0f944f0446b85fa08d412589b0887b11ac4a242f989ea2c120d3c1a705f1095e27a8256870f0e7c1c342a9887a26e20eec7ad106e21040ee879e825b04b415440198032002c07a44ff89fe14042818aec956b00a4527463b83562b4c0f04633825205221e6c07b16d5092e31d81ab035a2ad431d824b079a0dd40d581ad0be1092e05d84af04950f3631d8a2d035606b412181750a860fbc31d8a2d035627c42a88345081e006420281ad06860f342288b0306fe2b7c3194b6d84d2051a5b5c47316052da620783fd09d52d8e09f8b6296cf10e40f88994937b12644de4aef894a2bba5b2c03300bd23f61cd838511f91cce1cb8395070223fa1e3c3c707961cca5b1c1af035a144c15d4b61831606242fe49bd8ac226f2439c36106e91eb643987ac96bf21fc4208227114d2d7643f8841044a1f9a5adc5410bc52d261c0882091e72d241cd838311e52d660bc811c8183157c06046698ac212e217ec2fd0cd105fe0bf85588677008c20e833b03692d5e21181b496ab01ec4e7c473139d0bf607f82fc86030a140e842fd85fa0c041d645c18ace24ea22cc0a7093224da1f0c4590b820f82271c0ff0759052607784e3029124a605d8928941b063c5064b53833215ac14e8966958f063c5634ac586ca1a3a28ac45d06fd0ad656282b50a292d46533834a969f0a4421f84fb14bd083609d820c88c70d9c4d9446188c2118c2ac486f95fa21ba5a6c491090a10425a5c9810822119c1234b2589a60dfa431c06f00e211c220acb25082a218c2098860969323a41c288ec968f17bc4a14b438916158c4db4b4181fa2b52402c4fb10092c9e44c826910352c8e1a9868e962b10041fc844c960f07444938047048d13b621784ec948f0594523471787d21c5a388c40107f2114a136c0310e21086e13688508433086410d8013160d17961fa85e495eb08640378af490e7075c0ec87b28f5b1eb4439469b83121a6a583c3ff080e097c0824aef8aa22c8c1484add880a0ff422640e381c62bbc2e24ad3880a0ff4227424b835a092a536c9f70a221e724f0c2e90ad212942ac49cd883a0cec39d49c7845e29524ddc0fd05ce156414982b913c125be2bd8a4e92db0fa41f5813c92970a844a549638336047248ac56b098d04f621b8306827304f409c488381fe21b60c7811a900707c422a47f1884e11323f1c43714bd1f5e269897e827304e400d437786ee13cc56f4721886a13cc208471f806e2482388c0db0035030e2b080c28d1f013c34746a58fae074a347c443061514de3e483151005136e27b83b08167129449a80b30489135e1ff83f708a51346389825a899f0c3c3db445d89b6135c2ac43b389e6156426d83b2816702cc10f43db931210dc57b804f12690ede21c81d085f7) (ReplayFast.packedGroup 6 0x109c10784e68b5b10e41024131884a04c459f852b0a46093a2d5c43709b5169e23887208b4715242d144f189e20baa2d2c56314e5168e23884f48a27144c565459f8ac6131a2c8c48f090613d22c7c20f1401162e4a189828b0f05dc0c280d08b0b0fd4102457f968e24e22bec351061915ce10784eb07ea13f22b8c379039515b62a482af052514960a582048a0b1494282455989ea04aa2a7c549055e0a3a2a6c2e9048a091c02385268a8b011c0e8416d801a05b229ec3430341149e0a581d08017256c005451d8746048a28dc123074e267a0b6c00502d913de38b84f708211456203821e8a0f06544c745058a5a04aa281c331061513d627c84f50821092e11a824b05d2084c158883b025104e609c83c08a030a840fe44ff85620b42278c2b102511396291852b0255134603780bc899b01a4050430188820c0225bc1bb010e069c1448323082105b600789b4809701ac4f7806b02da055c02581a2893b063c29d449981b20eea23cc527041d11de08b810f046d0196037806488eb045c087812888e71714094443181b2006a10dc4310435118623087e108261f7a230c417083a1ff222ec3150fd5115e283853484e709bc1398850889f20ec4a4443b856208ca219c54f078110c613a8b2687f7284c45343e7844611441f3898487d708ac22d89cc864f116c193407580ea01c40ff43e9926a10cc12443e7944a29fa1ddc1a704b90b761dd817e83d707ac16e43e586da11521f1c2e30ad607a21f0c13b026e006a071c13501c503160c78055130204a405580c506e605a21ecc17513d90f3e17380fd02510f3605a80ab06e90f0e0cb80af02510dde183837714fd0ed62148452876708ec0944389855617ba1bdc5650bc10de602580470251048e0918379105a0e84410437987120e2c4134123824620c21b5c0730251029e05384990b0905ae0b584e485771abc0dc40a5814a0aea1a8c0a511cd0cc6052833080cb0294032434f814a27ca197c0a509a10c96052886e8647029423042fb814a145217bc0a514190bae0528af485c302944dd42a7814a0dea13dc0a507650946052856c849f02941974239814a269211bc0a515f908a6052845c841f029417d4205814a1a92101c0a512b108060528aae83ff029449f41e9814a2ab20efc0a50f2d069e05287128347029448e4195814a28420c3c0a511f90106052804082df02942f4416d814a179a0a5c0a504a105260528940828f0294497412d814a24b206ac0a501a904ae0528558825302940c3410383d22c7a077c18f1552047205fc0a511ce0c2a052c0ef061e02943b8831b01dd029605283eb156e03bc1818103070602fa092c04303e21ab2077c0ef0ec503de2008124817f29c43c240a5814a1db407b80bf067a1d0205fc303061e02fa092c3f9089d040e55181030f061d441c18a690f0d040e551839b070a2a3c3a640f7814a1db418b833d017d03be052833d0ed902fe05f877112da1d0c18e877e817f0c6c05f40ed806203d2075c233041e0b5205fc31507d20fac3bf832113661d02054c11503f1029605280bf085e02a41c6874a817f2a24054c0a514e202a41ca878081530294538842f073228f43a740a58a8a15341e180a50a6a03b405f8a6901d60e9405440eb8ea20e8c07540ed87160e24075c33f0f0502fe3c383a1067e1e02054c75107160e843a783790e99029605483c5014902a61f283e70e6102961f283e90e5d0206006805e80ff1de40ef406580e6045c596403b8a2227da005c43b02060eb2001c00306c6190c0058365000500462858acc801718140d781ab001619344d1829f0c4e2b4c3ab87c88017002c5b4824b002206f4032803b0542189a032c011035e0192005c277001501ee3ee87e504d61fca005cb690022002c20283fd089a092c0528235035607e45878051052a19840c689c905d5019613c889904e220fa005c24b014a01ec0de86470c960634032849b00161c6425b8a2f045218aa03dc24b014a188c312818d00ca126c0058719096e28bc114861a802306bc0d5801080cb0a6c14b861e807706bc00cc8a9108209ac44640158f3e27fc3d8401190e220dc13588788007092c032849b002a029400880030032197c337872b145e11cc23c807b160618da001c0110006019400c824b0cde185c16482bf02da18da00cc00300021862008c24b002a01940018019059a0b2c16086170c16183c09680110c2900661258015014a0194001849b035a00643098657059e1cac5178b550c61006600a8065000600641fd86108033145c03283fb017d005600186030bed000e001860480230f3c0d04003802a000c008814305b1005603280030022005400c803b0c6e00f61ec81a08077092c34d86548033092c317869b0c9d005612580a50ac2276c1fd86308023004416580650006050c0d781ab0016193c31e801901de202c1268647100a196a005c24b014a126c00540118312019400180150022199c328863f0aba18ca008c67307c60624125849b05c206bc0d5855d002200ec094850313ba17d4321803d00f62c0c23985a3142e115c2ef84f102de03dc13d82930c9101f640d880b04d6200201dc9dd0ca50046259803b0c42004431d403b8aba062431981b8802b000c51f400b8e560f34517400380ca000c01d800b057a0b1433183fb0ccd002e03280030076)) (q (ReplayFast.packedGroup 6 0x11ac1214757847a10321dcc22907711d4619b89288e9f260c49c8a628e9b07e414f8a628bbb049c34785dd168a090a1c0c381115d136e0dd81cb010e136c2f544f788d6091a15cc97f0aa613da13fc95f13c905fe13f8281057205fc094474b8a22072c589804706c116ce2d9812a8e8702d44df474196660a8a399c11b02b7056c0a881288b67052c25843b9932e0ee42d98732857304a415c865c8e6708a44c846a18e661a821dfc93d077d1cc649c82a289ef03fc1d7854109ed1a8647289030706242a34fc6a1078a1a7a397c33710e513de2a4855109ed1cae2a485510aa613da070c0e104b9183e30786a88bbf0fd41ff84011506177a38ec3d505a501c603883728a1f16d415d43e587aa0aea0fdca270bc507260e481fb07aa143c24683e48d230f2c348450f839207ec02543e5944e0f92196c32d0a1e104214bc2970371081e10385f08e330d6c05f465b8cb6270a367c5eb1311072626081f503910d461a88129017e02d400d42978e460a5c38e44f589ea178a315c83b13250dae037836a810b002404242998d520a640dc44f18b1a13c204dc09b011e20ea2d5c23713dd147e06c825088ff26c44aa44798fde0c7c3c6446d948a11b4553433188f2147c198847e8ad3143416841c983922cd451385ab0376021c4bc85690392040c35b45698ad2066c3d6866c8b57072451383d507cb178c15d85bb03930db40e4420b8b561044390862a83930f541f286ed0872047c5a08121031e17ac0e886ad0096168453781c908521b3a0e4c987041612944eb83d506e2000c0e485df034e158c16a47178852269a0e4c371000607244c3471390a6099c432470d8e1a09c413387a08e1b1f2c13187aa8ddb077435b46e191ba216413588ec8db7129431f43e583721adc14d87228097012c1f281030d511b4622386e68d9f1ecc18e889a8d370cf40d0404b80961a6c357c33f16351a6e02581a389821152025c04b05ea25e42d0819b079e1a6c025819b024203ec2d0811f14de068c3d783e506422c621f2c3e5009519b60a586168b6b1a3c336427b81fe13dc13d85510fae16d216cc0390401092e12582d88d4b0d0458d4673886e0d82338c4510d4d012e02586b68b4305d42d041e3886e15f2025c103023e11540ee8439134e2d044d48429024205d40c7819900961a9437181dd07f619cc338894303c6260c3d246a588aa047c0ee8439168204840ba818f009606644d486e30d370aec1fd404b86e229ec02589870d5919ce32982d083c7078c11587be8ce31e340f187dc85330a64368466f841e13aa148c4f5052119b63ce8307155610fc148466b88722c1a333c4291341041608289268ccb18dc18e87bf0f3e08ac3c646638a72137a26dc14f06f10eae49c871b07560eb42208ad4820f29b40e58511039a041c26d466184ce20fa32ec38d04bd19163c48b3707322d22156c4070c89057e13f82ad025105560af81550251196e29081e88c4f05740a981288b4709cc0dc451b8aa2168a1c6c0dd0c4d048e28d8123074a0e3230fc65b04650b7616e861e8bfb204432e88c081c3038406e85fd04b509ce1398841101a09d4454465385561142321c8350ca6190a32fc841101a09a4446464d84461932139c273100209c440d465d84ea211210dc21b1099076e0ed88788cb7081c16a4657908e224413588c68cab18b412f44bb84ea06e210dc81704ea236203ec21b00f909ee25d827a8ca720d441483a3121d156617385588ca3263c46741c984160722327c4f9110d11a602284688c9b01dc228464b915220341d3889a8c9310b4182453f8a7e0e6c1cb88b08c8f21d446881db109519161fc84948c87241c1d28900839307242084641902e2134134889686ef10041bb404b94c2012a243c0fd15e10bf624382fc8473063c11c463f945a26e230cc5611315177624385dc83af075c3af44dd89ba1862243cad9000511fe243847f06e2000c208414b8376052a31ec22b139918ee27d8ad08c73250c0e48ada8c6f210c45a822b0fd118d6400881904561f62318c80f108609a4447462f916e210c13a880e8103001c0404101851e2b8408045e18bc206ac14545af8b5e114a28ec2330c5a08821c6c38d0a3a23fa316c2ab046518ae11483ae8c530b14110462781c204a20ebc08703ae1d4a312c01302762a62311cb0d001a2bca310c7bb10ea0764425451b933e146c4d581228c3f065417d40cf819e032409444f789ee04aa10dc0e904350f0e5a0819706f20f0c0e7461b894a2c4a307c60f0db11866157825a8c2f0de40e746159002076c40346138d9e06f43604611841e26ba170c3cf09ea0b82307c29b0371169e2a485a68c1b04dc2c0460b837607340a5c087029518265558511143e0c1a01dc03b100918161e286e0886705f421946018c022342301c3210f6d040e0818a188c031eec18c88ba84f709ec26d84108bff210c45b826b111d17f61728128844b1fa44218225110117ee01a82008bf320ec00d80d5023911b6236812a8bef1d1c3b9822b0ea517d641188b4844f1d6c3b982270ea517ce21a84fc8bd3088c52a875b14161d1a2f3c31d062e237a2f0c4f5051d0f560cc83d48bbf13d44f145d9830224c412445d180e62ae22e3c00105b5170e4aa82da8327064c1ea45b3875204aa2d8c5ad03e916be4d38a1e849f109c290824e89cf) (q (ReplayFast.packedGroup 6 0x115a13fcaa704fd0a2e0dd80870a42248c2d9427f8ba205a2062c02714b60312011c02700461e32113ca4f0af611f210fc56b136d071e1d883ad0a8215241e082fa835b00c408e41a9931e1a820cfc00106e905fe216842b0efd03860bf80e0833b07f4025419792b628944fe419593e20f6a0c8c1bb13e1055627485210ae504fe12c825b0026145209dcb170cd104de44d88a3074222a2096c4bf0c2103be006800700bf015402f40e38ba2043408983b309e1037e0b0803500d608b4050c055014103460958281065d033e4c7899101be0472066c05712f103261b6872c818b009c0da40b1835a20ec10f821d08d60bda056c4af045e02b45758a07067e0b1c003801301ea08bc056852f0a662caa056c365150d02ae004800f00bd025e01f80bc8117225c3d881e7107d0226288860880ff22dc3e0831f11b101763d483150c0501561b8808b00aa02b402e808901560454068807f09d20f7435b408980ba015417282e7015a27e417180ab022a0aec3bb877b037209ac3aa405d8116025c02e8088815b01540c1819702360174535811c8157022c04b80898b0e0156045809700a901660a7812c80ab0dc402a845500ba01540458371032202ac056805915ba0dca02cc05d0112065c0d480558116025c058808b019201540a781fe80ab02c402a808b060a0cf41fe8aa901890156045805501de25d42cd40558162043c08a805900aa022c06480cf02aa260407183fd060a1912058c0cd0162022c3a680f101e62da413f40b181161d3407880f3026e022c0c8827f0162101457b4137826e022c3a680f101e609fc0d581af03c2183430e413781161d3407880f30f8d03de155838c819b025c04540938516193c4f1408d883a1c2439d408b832e0dc404582e70306021c04681370276017406680f70bd2024c08e875f03ae28c435182790eb9024e049813b8116023417285570a8e154c2c3846d068e0dbc11386e2826f02340458371026e0174066876f0bd21b4209bc08b0e7a0c843b74099810e06ec0fc408d86e20264046805d08a9034636a89648133022c046805d013201fc1b786b681330234049c05d14d6022a046c08b0132161a045c371011a017422a808d019201640458197012603f4100811c812702340648059032e0804045808d032e047402e85a30daa13a44ba8ad50a52067c20586b6811b022c068804b032e04840498ae50119034604c8093931a022e0cb808b012628e42148341147a2442049c08b032e024c0648115021e0c14094836707f20ff4217895102761974057c5370371024e045819701260d043a68039026e03441a080af0fa504de045809306820d9c1b7874d032e28f41fa8a4d00720b6454f86c715ee1832049c08b032e024c0bd82d912f9024e04581c70126272c51e836f07ea0f0c3d2409381322792045c1c706e21154049810f019e022c14e811515f21e0c0dc408b838e022c049810f019e0154168813b027e04dc58e8405081e0dfc398830c818f2624267409386e2071c201408b838e0dc422a808b06e21e040668b030192065c0878129022a08cc0398581032a024c3ea88ce8127022c1b88781019a2c0c0648197021e04a411980730b0206540e3873108c62c72045c197033a031c04580930bf62814514897d080a15f4267419d833a0dc40e38454833b0dbc0cb8b2906e21e040e382330b0a0a740ce87a583c21ada2c2c2a30b0a1cb23a6c1971221161649c83890075071e2c283410b0a065c06385fb00ba046c51480fb038e133a2c2c74d032e01745948ae715661f4452b858514791d361b3805d032e279c59480ad0e9a133a2f3c7a50bce1e9a2c2c58503f11f5616584e88fa72a34490845107ee16322d8c5b103f91ba61a28b2a8d97215c37486ca8e9b26243a645738ae604aa2b4c5690a691b561fa86d4812b133c5218b1a811b023404a883a8f4f1e943b6830f0f4d071e52181c70e991b4636886a88f8f07e40d5827e8f531ef418b88bc8f4f1f1c3d3460d8c1a1ea418b87d28f531ea43ea47d390ce242413588e28c1b0c54190860d0f8f1f1c13587d2833b0b8c559819d0ae1183619083150f4d04ee09d860c8fa3272c1a089e681cf060407387428f9717a417546138c261a9a3d6c83d1099002e4fb800a8f0f1e543d687c08b8b000c00d85c501410eee3c383ba8d7323b413588dc8d231a4435c47c9867e1c5624687808e1f08ec26843c58e2a0f1438745c58b8a039a3d5c08f141117de02387aa8bd317a42fb4431835e10c22b9c5410ae5029617280a48b4f15442d3424f8a52093a25bc1af096d18e631c879c8f770be40e289e085fb2cfc15682fc8f6f244c47647b59236091a395c5410e550e361c682588cc7198c2f747ad84ea1e7a3a5c04316c915de38d89290e95034e2bb81688043008406947ab8476072a3abc1c10ead1e860e0840c8f2f09ac44b478f881a074a265c4cb08021e3a3c4c159029e0102157c281055e04aa3c3c2e504b11e0624984e90f021e1608a859a8f0718c418d864088f311e43f447798bba298a267c779063a133a3c0cb1b084a113420089770eff0d0c29f47798f6a0c5c4554609900a1822170c2e10545177609385dc838f071c05b80bb06111dc659c88d08bbb177434783f515ad1db63e8826b0f890766428887903b21f02390c72113e905ae212816a8ec7) (ReplayFast.packedGroup 6 0x4b22a2c1f500950e1e1c3882b103514ee2b289d088ef1a540c581890ced00a6014847687c700a41f14475805211d2293c0290b651496014857280eb00a403a451f80521e220aec02902b90dae014836a82ab00a40aa41c78052071a1e0c02907810e36014838c81a300a4068415f8052057a096c02902590166014805885b300a416c40f7805203da283c0290e65141601485b0855f00a415745038052185a1dcc0290771056e014815a89e300a428f420b8052082a276c0290c21038e01480e286a300a41a8432f80520cba273c0290cd909ee014827a89cb00a432e41e38052078a271c0290a0d12860148626893b00a42724499805217e223ec0290a09093e014824e88e700a42be44698052163a211c0290b5904c60148130881700a428143e1805214921e5c0290a4d0f260148570878f00a424e437980520de205fc029017d01960148064869f00a41a7432580520c92191c02906450bae01482ea854f00a415342518052094211bc029046d08a60148228841f00a4107420580520812101c029040508060148200874f00a429d41ff805207fa0f4c02903d1069e01481a6830f00a40c34041805201020a3c029028d035601480d4825700a40954129805204a21d1c0290ac6142c0f44391808a16f212bc25708210ba61e3869e85cf00a41b5822085cb001c54b42e380622a7a0edc0070026076a13cc02906d617e20f0c029031e11ca0edc7a10c7d072e1e781ca830b06140f0839f10a2076c46c42278066100a0f0c185073225d4323418583c2102c08a8615102d060e05e82a282ef00a4278411980ae0462074c027083a089a04cc05700b60f82014c0290e921d4c04c87750eb21d7413481b8805300a404c877480532934014409980520e5c19e876a80531d8418d8028810f1c54119408380aa0dd2030c05700b6006a014c0290ede1d243b083a707461dd41c88a590ed500a63b0818302ee0ba404c874700521d4c2f48185084606d42cb857900c21dcc1e4875b01062ad40c4876f05d205dc0c180610ee60f243ad80990e8e1d843a98423030a00a42f481b50b2e15e455a814309821d143ae82e505c60b4416a8279010e1e04297813680c31d843a98423030a02643a380290bd206d42ca85d301d20b9417482e300c21d6c5338767018a29043854061884600a40da85970b2a174c2bc85930b3a020c0308ab484f30b941718a4680c306244a6806112a62ad423e83cb0aba26b42c48960810f021c13c826305ce0ba417186eb0e0a04ec383410588720412202c4d509d90f8e26284bf09cd0f761a5836514fd0f5601983dc85bb003c004805e82fb05f416e408d883a02321dbc099076d052604c8148877708f43114331808e1c3a0e5c1d1080206ac1fa87b503950cbe217866e85bb05c416e42c1880a177a071c563066102f605e80c881c30db435b40bd96a627a42a380bd122a186c513856b136e038416482bf15d6038c234888312fe036c54d845103c21aa2071c0bd0a8e289c4fa40e18a8e02f448a81990946128451383d5157a27d451485eb11f102f60dc84bf017a0b045a980e113f20f5417182cb022a0b344f484d701c602cc1978a490aa6093600a831d0bfd06f60de824d10e1038e071866a865f27a438884bf017a0b045a980e106e20f5417182cb076e0434166854703320bac228832f0be6138c37183690d9d0cbe16582e30a0a068437140e1817a27a42b582e30cb602f42b582c116a60b8c25f832f00f902f6171856b097e139c5a989e9017a10a422983e309ba01f452b80bd833227a42a382e3097e02f41ea8115021a2d4c07083f506da0eec164805902ca058407980f10a8a0d2c36d864d0dc50eee2b5836505c6126427385eb1312179a070c4d705c615ac25f83710006082c06440bd85c615ac25f89e916a60f540cc83710aae0cbc26e83bb01c2069c1558625001e15341b280bc8aaf0b8c2b584bf09ce01f22a9c039123d151e25e82e30ad61304245858f07aa0cfc3c28b1a896f0cfc58e443f8c0e07f21e4c467045e271c27843af875e0eb421f830a864f18a4119408d80c61cec193845b045603141e4808c846b08d43a7443382da017a1f7c26311310e860fb814b161d0e463a483910ed10e3e0bd817502d10e2e4a184b70f390e0625586730899075e0eb87b711ed075e0eb88f1071e23aa0ebc913071623a20b1c395070102660eb83410ec202643ba838f0ed2058c3be41d786821d8404c877507421daa0c2c945022a075a04cc09907de06143af43ef81320b9c17182ba830b0b9c48b80870376154c17187408133154c04c8a490d1225fc0644099830a045404c4185810e06ec0fb873f068a05dc2a383ef00aa0ce42198185146e0dd455b84e3019106162ab81850aa610cc1b08a3712fe1f8a301c84b0fda08ac46945fb8c0a1b922e8c1c509e916ce01f81fe8b57109459f844c8b0f2c2c21384d310f516161ce83951029160602a8003013515ee0318a508ae701540018187113901be02a85a100de025a29bc7cd04d61f0a070c1a701c114560ba846d83020472231c42f0e3d10b60f78666885711544d381c8881f14bc342440380aa2cea1fec0430b790f76021805e87870154078808482bb057438c8626878300bc56080810196080a1dbc161022604342d543b381560eea1c6c379076d0bee1ff83f71246))))) (q (q (q (ReplayFast.packedGroup 6 0x1354072837f0a720d7c275842f035e161c58d40b189aa02c421785290a4206bc43d809b04b613e414481af10f603442638453147207d2058c0b100121a0a058c10909aa10bc0d780f908f602c207cc4d504ba0aac21781af01f1042626a825d055610bc0d7887b01f3026c199851a816313241ba4059804e016416280b10a520d9426a8a7b0a4226bc275842f08162c72058c02700b20b1404285310f16118c058832909be1912058c97308c6009c02c82c5010a135412e8a7b055614a4058827d05120a2c4ef85bd009502c616280850f16135412e82ab0a6202c404d84fb131e1912058c0850f162c043b18243005e272a02cc531150a0d042f78644806f052c0e74027806e009c02c84d5058e17bc1ef84eb085e191202cc059059e009c16380f900b200dc05882cf004e00040b384630212161431841098d8e16142fa40f992462a9a02cc027006e01640c780f9025204bc2988135164a191451d897c81f305ec2988168806f0b3c01b80e701e603c40c7802702c215f407c82c7016200dc167802700aa0b3400085290a42026c0a78517092e08fc3b1829308a2183c35381090d8a1afc36981bd0d99042633c8613105e1b0207cc0f3004e058416382cf006e039c078818f016200042a085490aa213b40a7812908d6139c17581850ce1039e086810b009502c62978026806f009c2978036813714a42a6406d82c2114202cc531155100de058806d0aa20b1c0138059053e294c01b815302c21484294818f00aa000c07c80e7021212b408c81f9013605ba08cca3b0231039e14f84af055207e402d80e708e903e6058806d00b20a7c01b8153031e03e425782a903f20d7423a40f9804e134c058806d00b200dc0a98161031e01540018109095a246c217811910da220c07c898e823327ac58e4109853e0aa40fc8057021e0c92058c06d004e2c2c25f806d804e14a4276818f006e054c01382cf00b214a41078521025601b409482c702c2015405889cb031e08dc14f8a5302c2016c02b85c514760ea458e40b1804e14a414f815480db0a7c08780ff0be613f422081f880b300dc0a98161004e1484294818f00aa000c02c812b08da12841e783a7016201ac0368a1b08e20e8421a835081631484294812b041e20ec01785f303f9016601b815302c2009c0c7805500b2060408c80b106ba0c92058c4a504822c2c0fb40598bce00de1ef811b031e009c02a800301e203cc01b829f022a248c36a8059029e11ac0588205001a07e42138a490572293404a40b18162009c01b89230daa03cc078818f00b211ac02a80030e8612c42a1811506e6011c09681f8816300dc01381150a5213b41978b1a80eb063c1b580b0806f053c013852901e20f7c0c78055000600dc2a884ed00ea07f201bc14f004e148429480f307be15f4078818f00aa000c4f1812b006e01d651d834f00ea0d2a01bc1fd0a0a109c2528b151235009e16783df0b62067c10a8159029e0154013857b154a267401b81c304fe14140fa81fd08720a3405a87ab06d60cac1b0810906190a36013857b006e08544ce81c300aa000c1b9427f80060dcc05a81fe84af10c4080421580aa00dc2bd80270006067c16386c90a56053c0ac8523042a07dc0fe83e106f2052c01880e90646123c3d58256842b085409841c382b2053c28f81c30a09067e02a819f042b009c02a80030ac608541468a72842b130423f40378af6009c1ef82c7059e00dc25282150bd203c407986db09ee11ac0e089850ae217e426081fc842b0b3c2c8803780aa00042d980550006009c2bd83df058e0d240c7898507ae17e413f8407042a00dc1bf8009089d00de02a80270af60f7c1638349130a17e42f4818f04fe0fdc10a8123000600dc182862a8bf305840a780f101e611ac0ff834b14ae07f21a4c57b004e0d240a780f101e611ac0ff813103f90d261ef857b004e0d242f4c18f02d22aa40bd856513310d261a48b2a8af717a42bd802707be046e554818f023605a40bd85648bd30d042bd81671655179e02a8003013612822c8c48b004e0154001859102ce11fa2c8c5630f26131a2bdc57b02b20b1c1678161000203c4079810d00b211ac17584510dc515ee2c8823883c303cc0f040278b62009c2bd859180aa000c00080f101e61d0c53a457b8b6208e416785b10096147c2b8451782de139a11cc15900b103a602a80030b21009e16785b102c2009c163815901d2114402c80f101e6043423587ca81d30b3c05bc0010dc5009e2d88161059e0b3428b8143058e02dc30788411152229c3f38027084203a443f8985113e08662bd892a816f16c40b2899d029e05641638161059e015400182cd08a20fec15d80fd079e086405b82388bbf01f413e82728b67049c1ba41d186f207422d8c1b9058e16c42f7807c8b630f7c1c34309875e0c221a8c427041e10420aec15302b9055e2c58778809b01340078035029a055c1a845ad87fa06122c7c42712e505ae297816a8b130f1c07987428afb2a1454f82c709d115ce21384c503d2114a283c9c510d9082602a800308d60824283457180aa000c079810b03c1159602a800300b6015c0f04507907604a20a8c0ff00aa000c0c7886d0a0e03c4079815100921d0c1a883af0802265a0d6c0ff031e07840d685088aaf11140c243cb86f20f2a2a6c5210255093e12785478a52) (ReplayFast.packedGroup 6 0x19d425386b482c706440f5414d80d612a2047c2d3004e0b4201dc09f011e113c0c7814d07861492004c16311920e0c4584007858200d4004800705f60c1c0ea87110caa11540c1800501e6044c05e803b13ee032201dc2331486262401d8805127213ec25180bb0c3e0a0c2b1817c860f0bec01c8007006200142678989060e27c40f7845506d21ada183c00505f600d401c8031058208cc0038113021a133c4c4828905ce10ec1ad814685f700e40188b1a85830c1c00340638daa08fc58d40078062018c0ca81fd0d12001c03fc0190371001e018806303ea00d400e8009000e18b412c8655037e0c22031c03100c60b04081406380720b0400e8031006a00242dd806305f6195426a8a2100fd0bee16080310072287417d858b13450bee01882c1007216ec15d82cb05ea13a400c86aa8583001401c803108aa0b040e4401d806200e400e82fb003a10940188195083d007601c8031003a018e421879f063e213200ec48d003a00e4018822303fa040c01a85bb08f2287419b805506160dd41a6830d0286018c45687b9063e2312186c031007228740fe81030b760c2c1a1877109261a42185c2f506c6143a00cc019049219844284283850608ec0944309880e1472183c0390e290bee212842a85bf02f442f42d782f6061c28a42cd8ad20b6a065c00d000a032c02a8ac1008103ae1348794808b0114075419f81fe067c1d842c78016101213cc43708bd042621b81a680df2cac4cb86a0804b010c18283f5004a0cf4019834107f6042c088806f04661b8c36f83630d1e28aa037c1ab06d609e40bd823b00de0d8c084872c8583048435642b796ce047a146c09113b100863d9888d108200844544173926210e45a081f102e61ecc18e8a57113505ce49882af101a05cc4508393115105ce0b980ff03020a3427142b5830205cc274802705b10abe21382a98872069a146c3f9051a01341e842918a6e1e8a146c439168105660a7815902510a261ff83f7034d0a1e0f481a68503157c39c427f8b3200aa130c35b061109460af84e4849309c41f74221877223ca10cc42503f9069e229804d0899069628583dc82db130409081a5034e12940b6840d005e01343888655017a28e408a85d9054616bc213859a834f01341b880aa834b048402684a5022a0dc400184c509ae06940d380b3087206e41a885de834f04840d281150372013426b84c5094a069c1f182af00f9069e262804d094a0dc400181df04420a0403e41a5809a060c090c4c5009a12940d28121006210ca090c04d034a069c2d0893508722d04090818f03361304252804b13ae02f438882d50022265c1d5872c834f109c526842a834b069413f81a7023e01341b887110156145449a8b67128619420d3c04d094a109c4d385150491069602684a5034e069410c804b0b42047c4eb826084330134252837107650696252804d06e2069421980fd015600c408e81750b9a261c144812b056e09420d2c04d094a0dc400184d7034a09240e4818108520a420d2c4a5050e0a24095854f09e2047a0a2c96f0ec900960128a3b115100962708341067e0fec1998341067e22a440682190fee23bc012833d11ea051452e85790b2e069442e4219867a22a420c8341101a1f9c451889f004a051428c821885170f540c2427f9472047a13dc0550005094e22b85630899090e21b823e8483015400183f507fe174211fc7f1009a270a110c3510ae610e428680b2842f295c0e4421589ba2be41e541cd839a0f2415a860a842307340c241c58f3a07141c5420f82e22d62105c37d0f3a256a0e3ca0700e6119c2c681f708ea07e20e1c2bf058106f602681f8835f06644b3856709d209ca0cfc055000603fc284897f023a0114040826c82771b5c09d86c0832b01340fe41798b0a0e64407416f88ba1fba075c03f06c102fe12784e8809b112c026836d017e063c3968a57060a28a205fc0bf0ac61304225804d06da0dc400184bf0e5a0cf407f82fb041502fe22589e9009a11241b8800302de0d0426284bf06ca02fc183820b098203ac16d416f809a112c182804d14ae013419e816f02e625f4225804d019227d42a88921066600240e3416f86da28a4396404d86da1cb42258371000601340ad89b10ac6166c491827a82b713a42cd415185aa18b416d404d809a032207cc11104f1013622480f902b6112c260837100060d9455b830b000a003c4908afb065a0544026834a817f05e40b98365017d056e07f80f9089613041b8800307620eb42a485510b4e1cac2798a3d02de218c0358211042e0d2c4cb815b07a627a416b416f89820ec422583ad147a036c2798371000603e42d3844902de0cb44b58aa107b905be1b88003075a112c51e816f01b62bea0b7c26d099d03e619c80f90982067c0ca864d02de112c224899b06a60dda0cfc44b06e2000c0cf846f0e41067e260819788a205be11986e282ab1ee422d878d0c7a1e7a0a9c1a70ca9048e1a28122826b17ac0e9412d92720e244a1411983360f3a084c379107210c400d81291286036c10280bb075d03e652b81f1018b2b14267406380c6031452e83f10ae903960358a0281a3004c1298220801714c4294852f09aa06bc068825d032e004c27582fb085e015402c834b05be0d54005815481a314c429480d113a21cb2068c4fb013627dc49c85ef0a62)) (q (ReplayFast.packedGroup 6 0x43c08b8176816701340c18071098212fc2b186df13ee13ec0ef812b08fa18ec28583dd0bb901c625f856308520a1c2a4809b0ac610a4143850d0a92013438b8a39051212fc076807107d202cc165874109e2272a038c04d01da13042b18429050e14342a4871705121c44013818300e20b2c119874101a2121a038c33d098212fc05e807081db1324026871714721bb2073c36b046502ee04d82d4808b1f24022802701760a84011818f01d9033e0878564808b01142468045091602ec15082da8173008c2a94045817602e4067805506ea07b44f881f30f920cfc1a381c703e6011437140b9819e015419b833f06ea1abc212838104f2039c0c080b907620252067c33f01760a8426487810b8d02ee06784c90175033e3e480bb000214f416d40bb8f9203fc067805506ea0cdc2bb8285021202ec257817f093a0bf2084c0ff067e068c2888b1c81ff068c03640cf817a12340678115022e122c07682da81eb10a408440ed868e0d0c1de8168819f0cfc07f40778bd6080407a80db04c101163d6831b0449007605e801d0926103c299833f0a7d007600e87c9003a015429e815905420a741ba83370aee01b200ec5c100ee0d940cc89670a8200740b280ed00ee033c0bf8ae3092a11940228367150e049c156845f12ae14f402d81790232126452f8acf074d05e628a80b504ae2c3a00ec0ed0a7a00740258055017a066400180ab0102259c2a08543033e05e416b872e803b03b403b853d091a0d9c0cc89670a82150c0cf81790e5e05ec2d08515003a080a0bcca5f12f211ca0b5c5110e36260c31c8938823311ec39740ed81da100415e85e50b462a0c03f40ed817a2cfa03bc0550a7a01da067c22f066e059408c8343019e255c11882c909262c442aa894b09d203b406d86a0823305942488304819f059451c8491091a2c5413c8add023212141a181990e42033c3504165843217b42b5843e82b313042d5414f8b0a05e44584145801613a20a1c02302350466026816a821b008c07640fb87b6133a014c029140503e6011886c81c7038c2344093812628ca079c031021603e2078c41d0835039e21a845e8183036401180f4814725e42d0811880eb0004391407185a207ac16d406d830a00f2011c02300e21234036407181e203cc000805505060304036c071004601b404f80a301e203cc0c78233029e01d429240c180da0304000805501ce03ec11e872e81f701b4051818f029e0de40e540e780da028c0c7814f079e136a038c02301e601c40738a8d0f01039e011806d01e203cc02a823900061d0c19880e680e301b405180f101e601c449083f50bb608e2038c10d004601b404f8165031e0154001848d069603ec1bc8071028d03ee0bd815880db008c07d848d004601b407340fb80da008c0738055031e028c079814f040603c40008a8d050604a41e380fb0129039e0b0823280db03c4079800100aa01b436d89f106e901b60b28161004608bc03680f31382061405180010d6d01b60368b5080eb08241b580fd079101b61618023814603c4079818f00aa000c07380750046009c0a1813305ee1d0c15f814500da0dac198818703ba00f20a2c4e90d96183c454414380ea028c07380f101e6063c0a7812908d60bac03680f10146039c01180f3031e053c094846b004e0b4c0e181450002050c27486cb0c2621f20a2c9fb0bc5050e07880f30146039c0c7814f025211ac011802705a6070c4a38b5b0531008e0b2802280ef02f41ba402380ea028c07380f101e600040c7802300ee11ac11c407780ee01b43714077857e0baa011c0230146015400180f101e6039c0c78001029e0a040944023804e13a42598055000603c407980a301ce063c000814f02521d0c08a8075004601b419886b703b20e5c310402381e203cc05180e7031e00040a7812908d6009c08a80750286058416986cb11aa214446d87f30bf610740118539028a01dc4444075804e065c03a811502fe0cfc07f849480eb028c07880f301ce063c0a7812900aa000c3a1800106ea028c07880f301ce063c0a7812908d6009c38e807509b6153c26184e680eb01d405180f1004e1c740c9819702c2059400080550006078410583bf040a0aec24484f4840b228c5ae85fa83c313a4289801913460f1415d88a28387053c051818f09b6070c28141978002028c07880f301ce063c0a7812900aa000c3a1848106e901d605180e701e203cc233807481ff130458d40a380aa000c07880f3014608e43a18161022a090400081f906621abc0cb40a3814627a412080f101e600040c7814f0a4a07f41e681fe819b081406681d28183260c07f80c08147028c12081fc818303c407980550006013c347874303c1028e0008055004e015c001857101e203cc3a180a30b6a27dc39640a38146014414b87230e6e0304345428380060a063a183748483053c0c78055000603c40798001009a0dd43a181290b1203ec0ff89c1012907ae4ce81de83231584140418b853e09020bec2490d71024e07e809281c301541e0403d8d6e00f40008692807b1adc01e836d0d7500f635b80e1007a1af40be86a906de0d8c33a84590d6905f60be86bd0d6e038402a8001017a19d434986bb031215740dc8633057a1ac20bec2cb01c31acc35b80010d26062c07086bb0ac20bc435980e10d76158435b836f06c6) (q (ReplayFast.packedGroup 6 0x7625b80b500f2038c036801d0ade01140fb80e3157605fc17e816a80db02d403c80e300da05fc17e406d896e14440364079816a038c098804501d207dc08680e30106040c3a88483091e02d4291852b0742052c0f581c106ba0cdc1a380ad02f605c403c805b05f105ee4b3808f01320f3a081c0e30106011407481f70906123c01380b513060804081849c821b01140fe80e8820701140fb84430382013c4c185430206250c12a893b05a103a6071808308aa00f40c2810d01d20cfc58e8359093905ae02281f7038a298a0b2c007018102d605a80e302ca115403680e3021a020a0b2c491008a05940fb8279051208143964165816a038c0228493003a15bc0b282250ea205ac2a584ab074105ae0718493003a15bc05a8165008a1d4410e817b02ea1684211830516390596242868f1306013c2218203020608a40ed4103895e2bca07fc103007902d60c580b509220114242833f03e205ac58e40b58316038c02281f71622020c1a18337068e124c00e816501fe02d410682d4838b01140fb81c51305062e071845f03161152112c0e30105087e071821e801f096412d800f14c90886087811700ca0b9c04b82b108e9015601184310036035c57f400380aa000a0b2c27b02c9087602a872e80c309ec030402980aa00a20a6c0550299086602a881e81cb0154072420b80aa11da04cc27b0131082602a83b6812f015404b413984f604e2102c27b0e41080e13d82b8840309ec39541fb80aa1342042c055010907c613d84f483d709ec2ac41e384f612620f0c27b089d077602a84cc83b709ec4f041d784f609b20e5c05513dd071e13d883a803709ec00d41c380aa19ea0e0c27b082106b602a867c8203015434540b380aa1a02055c0550d19016602a867e806f0154343400d808a060c5138292800b0d14071800512aa00fc59a4005807e06b400283fd06da061435b40058ac614840028427050d001629080e306e2016405581c1035a158c23181c9006e182c002800d144e0402055c0ab0682070a055c0b3004e06b40718371015600a41fe80bd058a29f45138740838706b40e080b306ca0dc402c8183011228720e0c56301c602fc4db41ad809a038c2cf804d06ca0d0458e868f165e06f2058c0e306e20544058895482db038c513410d866e15da06dc0db021903ce026816c8007000c0794073908a0c54426406980d201cc11941a786ca1a3c0d2416d86ca07dc3478b1c80830dc4011818f06da000c1078515008206b43964081810205b41f281a6810300ec04081f68357038c55840118ac600420d4c7db045620ca0b6c03b0102038c0fd403b8102088c1b8800302da00bc0d481ab007624ca0d5c0e316320c6c2fa41a9868205b6040816d01c60dc459a874b04460cf407f89e901c628ec2e1416d8102038c558831b0c6d02060d4828906e20134040822302d906a6026822301c1069e11181a7005e0dc4001803b01ca038c5af41a781c60fea0d2c04d03ed05b6071845102da08720d1c1210249067e0118ac681c70cfc07184c11639038e0718ac5033d038e0718045091a012a071c4c3097a100c01880e3008a168a0cfc045098207da0cbc1f700d9064e12c8a8104b5061e01c80c081e310840784179831e0f1c0f1417787ba08ca0b9c05505dd059602287ba80f30f3403c41598ac21b6209bc447007904d601c857c824710a415440a9815207da08cc61f05b50426003843081ff008c2f440c7854e0e1a062c27309de0062059c58f017a013415180fd084e16ba04ecb21100101c63cc82690f89008621c81a7004207bc0384021885206ac0598071004206fc0e080c5013a024400d82b701b60d140eb40c580e200840f880b308521094119823d062604dc325852d0441008603881f103aa02cc162842507f20fdc21c80c7101a031419380ff002609dc12f8020818b08b403881f1016610a421283f907ee0c4c0628156818f02cc0b982c5084a0fe421c82cf1506031c4ce828f0269031e03882c507f22a0c21c83f7084a10a405981f1068a03fc4a18983062502ce214842507f20fdc06380b300e207c40df8327002619544a18983099d02ce16580b3057503fe507832681670b2c21280c704660b141dd8b67035602cc2d0811f0382076c003849903360a5a063c0c700e206fc214842507f20fdc1a280c5133a278a063c2c507f2096c03f40c5858a097c2f78a830026048c19340b3807e2b2409281ab087202cc06284cf13060b142bf40c594c6133a059c429067a094a038c455007f01340388341007e0ff4062403f816601c41a0802706e200fc07f8a7b06ca031a07fc04d097e01c41168245058a02cc0c1863b007e0d041b2813d099d00fe1448027098212fc1b880030ac6013404080ab0b7a00a40178117017a00fc10182c505c205042138010816701c41a08027097e0dc42b1804d0166072404080ab0b7a03fc1d1843503d2077c0a085270a42166a07fc371009a0d141c880ab06821c44260823f133a27d40d440b380e20d04090804d07fa144426740718512130402680b3024201c421c88870d5a012c006832680e301c405981210a8e0a24260804d06e207240408327017a0874228860f113603b61cd88a88167151c03884c10ac602cc11980ed034a14d2076c04d030612fc23e84fb019102ce0388289098202cc332845102da) (ReplayFast.packedGroup 6 0x1aa2006c06f001a004458d400d817a001400680b5067a02c2006c003030603f400640118006060c077803b05ba043c05e83650052025c00680bd022e038c128815f08ea135416a8011028100a600280e300ad00161a0800300520e44002802b07c62c72015c341068a14fa014c6a506820d9407d802906ca0ce435283450682000c0c184cf027a02243318938805300ac1a08029017e1ba2014c00300520d0417f81c88057000c0258029004617ac01a80c105ca02f40028003045a01542a480b5020a085a014c0bd000a000c2528a1b005200d4011878b0bd6071c0e580d7045a0b542f8824700aa05d405a854f071900a61ec8987045a00141ec80bd05a60b6c2c082f6800700a4076804d005207dc0018341000a02d40ca836d005e010c0d38345067204e41748310805301bc0018041005227a4015404180060d04040402b83da000c002810f022e01bc11b809905aa0d9410380968007000c0158080807701bc020402b807600aa02bcb430c3d00ee00180af012100ae0798003800601345a1821f06da038c01581f700ae010401d861f0dc5015e0ca802b809a018402b8061005502be02680031686087c071806f0c3d018602680031686087c071806f0c3e0182015c02b03aa12cc05784130666031c18c8154818f1fac422822b0e7616542e9894f066622e2057c02b01c6033c3df40038056038c00180af0f7e031c067c319117d02be067802b015e000c0ea84b301a2034c18c88b907d62112069c7b907d61e7a068c003018d033e001802b0f1a0c643f580c7958a06f2057c333000602060268b1a80af2b140fc40038006020402b809193d2013403780ce8103000c02b806193d2038c03782db0ac628ec19e82cc80af000c1b6802d81021b8a001c09100ae038c119802d06ca07ec0018a3b0b4500b604880e3005a08cc02680c70b4a01bc0878117022a0dac0a882d500c20ac423a8a3b04320d6c057409181c600b4119804d018e1694079806f021e045c1b582d500c20ac423a8365043100b604880e30466127c251804d02da015c01689e303f6147415580d100d229f40ff85a28123038c11984a30a86013405a83a1005b043c02b8117096a07ec15881288057034c02680e311ae00ac07680910966075407f845b005a06cc111804d01c603e40728b1881f300ac0ca40918966075407f845b005a03e40d9402d809a12cc0ea802b01fe0fac22d841d114a09bc13182710202253c19d85d50b3200b404887ff0fb61fd409a87f8812309c4137804d0122206c3cd8a3b10490246131804d0122092452688e081230584002802b13d20b6c0d280910212010c0ca410189660754026802b01fe2294138826304de0fac0718b19020206a43ff8a8b0fe9040606f881681ff03fc015804d03ee0ccc5918b1c81ff0134462402b80560d04071804d0966075406980ff02020fac46b41018056013419988c481ff00ac02680ff06661fea07fc0d3009a03fc3c880e30ffa0754259845b15620cea07fc0d3009a038c23087fd005607542598ab106661fec4a781150baa09fc3ed40d3809a2132015c04d01fe00ac104834501a6190a015c0ff009a075407184b304460ce420a8101120a23ec430845b129e0cec2ea87cf0b3204540158824820303fc1a2804d01c604041ca890c8203038c026841501fe0ce411184b302021d944a7822d1115040602680ff068a075411185d50b3200b41ca886a81ff038c07f8101096601340ea88d7118a116c31e884c820301343f740ff809a0cd445988d101fe045459e40ff809a287459181bc81f301340d5409980ea11d404c82d481db01040ca40e9817e03b4070c025113503760ea8a39051500963d98025147207dc01e8a39004a0612069c0bd09d201342d2802701ba28ec06940dd83f22aec02e40d3809a033e16d85a509462cbc58e404983020122066c02303c1031e0718914816b038c59a40a3809a0ed2012c33f004901260248260813f1c34148407580ea01bc22a802300ea07cc4be89cb02f2133c19e809e80eb028c03a8023067a0d0408d40a380ea01bc0008b1d01062c6c1ad80ce80eb009c03a409f81ea01bc58480010046020c1a08333071e0d8203ac03d00de0a54000807503220bb42db85c90e6a040409b80c30c32014c0c686fb02c61ca2037c06f0046009c19e815a80df02d416784e90146000405a80c7053e01bc011809f071e2aa42b2818f02d204bc12c819f059e06f456285bf078a1802063c0b5013e01bc01180bd000200741518507018e1504119819f000200741ee82dd07aa0c141fc8486818f067c011838f031e02f4151806f0002007405180b5136e18ec16784e9018d02d603780bd011d02b62c080f88147013403780bd011e027c0c18023031e2aa40cf804d0002007438880d30b5e10a40bb406f8046063c099802702d20b0c2c0806f009a038407c406f804602f4169818f026605a419c85390682160458e815d08021794037407f8046047a03cc0e30261016e525805b008a01fa036c1fd01fd016e036807904ba1004022845f032e0074036807904ba1004022845f04b2066c05181fd019a018402d821309ee150c40e40a3932a25e40e8407981b203740228963003901b600e8ac3008a0fb4051800101fa0b8c08e401d816a038c03c8b3f08be12dc00e80b501c601e459f835b15ed)))) (q (q (ReplayFast.packedGroup 6 0xc40dc829b04e625ec32f403780b6003c0ea8057003a000c01b8233000a02d40578059110a22943f7829b0b52030c0e1402b816a0612007c049006e00ac02680570372045c08781d510ee010c1808115001e01d4031400f808a003a031c04500fa02ec04d843b05661794052402b80860754026806500ae28d4015823b09fe11d2026c11503aa015c06e8037010e00ac024804d05b614c40a7404d822a045c02681b8809306e408a8185017e012202bc1b90362075403185570086026402f800700ae06ba031c1b903aa0b7401f81850086017c01881af0996190202cc1d50131015e08b8115053a0b2c0dc8a9d0bca013201bc1d5016a16b201ac49b0bae25a42e781c2805f00bc01e803713ba00d43794037806e00d437882bd00ad00d637d84c9011202cc38184090069015e00186c3005e00f437785ed0ab606e44ee82c900ae1bf40d68697031218ca02bc567005e17b401e402f83aa00ba01bc0030d8100be01e8057005e00fc21e402f807a00bc01b82cb053a01640dc8199007e061426d804c80af015c01b4059817e17941084057805e0b2c37d8057007a00fc04484470f79015e01782f5022a1a6c0ad403780061b0a017c0b3005e00f400e8561031a029c37d803586c61bda017c01d007a016404084c900da000403f85cb0b72160c0db83630125005e00b803f005e132419e83410342050c16d402f802e000c3714017817e10a451c80ab0146295c2148017037201f4548825e802f011452b81b900fa005c316402d81e206d2015c003016d0076391801d00021a7200ec091006e1324393855d007a0624053865880371b840be871280271324274400380060d041118003068e0014015802f019600b4009801b00d617d400e839d0139004e00980cd010900b60018223005600bc00e810f022e08dc05081670682053a015c003068200ac001834700ad00ae015801d0446000c056814d0b3500ae00180ad04460534031401d8446000c10480df004600d40ee81cb00ce07fc0ce80790a8a048c02b400380b600ac48c8003073618da001c02b08a2000c111801d033200b401282a1053a0bcc0dc803d030a01342fb81cd004600e4125402d803a28e44ae8199005611440dc82df0b4203dc00c401d80561144001822303720b6c53c802300f9000e00e81b9000600ac016807c803b000c00e80c70c6e00ac48c8005037202e4016807b045601ba001c01d018e18dc015822300aa28e421480030095031e00e802b07362462016c01d08a2009c111865314ee0a7409f401d803a14cc29d402b80b600ac02084e90c6a14c41cc86028057088c02d83fb018e00ac01180c905b614c429d80cf085e0ad4491802c819f088c02d8451018e032401184ff05b614c4067834b07ce0d5c12781ff0339033e06d8a49033903262e084e8818f016c1fd8635023e033c06480050446023c32980c704ca06e2067c63514720e7431b40c9841e14540cc83a7000a0fec50a80c9007a07940c2898300e503260fb898302de08ac03940c7907e08ac3f2400b84ca09bc005883e817b0b6c022820908a2082c0578445052a02f436b80c7137a1b72063c127027602ba05ec11306f502d60ea803e8163293401c89c100a9000e001843e815f000c37340ab8006107a051c0031629026600186d0812f000c401409380061bd2048c0030e49022600186fe8107000c055405980060162040c0030df101fe001869880db000c3804041949a02fc020406191b2018405c83851195018646c839f102d004613a801080ab0d04012c33d00c201b40288025144201b406e8649000a01843f988d5011a0152030c85100c201be1c2884880c302e4428839f1001015e3d7831d0be900a6317802900920c743c3404980062afc13940298c5e0c6c10d401180522364008831b116d00a600888b704e600fc0f9831d0f8100460248273008a00a40018851147210b41a0833d0666076400887f2809309cc46c807d00ae1f0418a85fd044e0a7c08b810f12b62be4024812880af0c8446c40558666231a007c62d001d01362ef807d05460bcc10a4041822a2c6a01fc00308a9003e13e800e8077000c0414011918e003604688d4800b213c00280110f7e003446d81151442229a006c03b001a22d201dc0110f7e00141c180db119900b62f082968057194c542400d949a0016006800500521efc19088d6805300a419e88d28053206405f83a511b5004618e8321062e22d446b80f5117d0016002800d916a0e7440c40059032213c51d84bb11b5000e008800d005202fc03780bd0006060c142802b094a00140ef8021011d00ae0068003005204942888123099d00a6006800306ca1a3c58e83d500b9001600280e30231004605e836d00060044016804a80230034002800301c6004401d82dd0086068c01481cf0126100432a401180fe047c0088029001a000c08380c8802300340018439024217ac0e7400d80060034008836d0dd90046001803d030a004400180bd05ba003400280e300560aec07e85e313462bbc2a081528057014400680e8802300341b6802d0006012c006c011001a00fc05e807505b5004605e800d0006060c03a80fd007e0b542b6803f0512000c0c1800501c60d9426284bf03d204ac05184fb0c3e08cc09e8221099d003600180bd001a01bc168800501c605b40c287410ca6) (ReplayFast.packedGroup 5 0x2e00580bf001606e400b802880230c3c018400b806a00440058a3b006a0c6c00f400b806a002c008c3210025002e0dc8029068201f400e81b9002a09cc008800b09d100be019802e800b001403940398bba00ba01ac005109900c6002885a805b08ec017401f800a210a00ac0051001004e002879e80230014420400f800a2152006c005108900264348005801a001400781b90022002400c8243099d003e0048b1b001b00140588012800b004c00281b9008200340088009002a079c01f800e802700340dc8031017e004400480130116079c075400d807a0016004800503fa005c0fa82af03720044004809f063a006a002c00d000a01040dc801100120932002c0050372004e008807d017e1902006c0050372005c0068041001f0044007400d802e00140dc80110c81001600481b900220014006804100260c6c3b64013808206e4008831f0bfd003600281b9001a0c6c016400d80220c7c3184005868206e400f826b0026010402281d50022001403d8333067a003432b401f802602e4020801e80670114119823b0eae044c06a401f802222641c2889280270d040ea81b900620024001801f152a164c2ca89250ba600cc13480450006105c00287d90666004c0b988128067004419e880b07322252018c01100f900b6008800900e1004601882c70022000c0188017005a059404c8060805b004401681b880230044018801700121402008c031058e00c40c381b9002200b6018801700121e1c10d81e700790046018802d058e0d04008402d8062005c00481fd03f209f457c803901b200cc01a40118062005c00481fd037207e413e804503aa000c00f802d0b2616740088031002e00240fe81f904fa011431681928023023c02182a5000a004440489530fb1010e155813e806711ac0a340318062008c018803309de13644ad800912fe17ac04a403589de100457c81d3008e051a019c031004600cc018800912ba00d453b80bd163500d60b28030806700cc018800902ca012a019c009053e07d40df802f000600c400481fd03ea11140dd80c1000e25740578159093600d425c400f8f2e2362004c009001e00cc18181b900a2293408a824901c100ce01980c0806f045402a400f801228ec0048341001e002200ec6490c5a0a7c12d83f90609003e32481b9001e001400887d906660cf400e808d1029002601b8009022a06e403e80bf0f0500de0048115006306e40a28028801300dc01881b90032036c4ba8008806f00dc018c04300620302021c1450b4500de0dc865f04c609bc405402b8292039a00ec81311860e94463400f83aa00ac01b8043001e015c00e82dd00be)) (q (ReplayFast.packedGroup 3 0x3458e803700b9003600284c90076009c0058007022a044c58d835b05b1001e00381f6800b00540068005002e025c00f831d0025002618780110012099c007400d802a003400e8017061e007a00ec0a9001500562748014800f002c00e800703fa2c6c05c8235007208b4017401d80b6013c003811502160444015843103ae078c0ab823500590066005800703ea042c011811100ed005600a800b003204540f78013064200d200cc1b900b6110c3478983009e001c00c80d9021201a455d878f025a0a3200ac00b003a005400f401d801606e418d831d006a004c051811502162d3c0624015802e0d040fc81150049) (q (ReplayFast.packedGroup 2 0x1e0018006800b001416d400b800a1b2a004c0050131001e3718005800a00fc01a803d026e020c0298013000a00fc01a803d0636037400f4005800e02fc00380170016001408a80a303720fcc1264005800a06e4005800701460b145418021002e006c00c8008800f002c0068041149a001c58e400d8016) (ReplayFast.packedGroup 1 0x40028003007e0024274800b11b1000600389dd0001001626480068003001c26480010009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18055 : (runProg 6 (evenMask 217) (s18055,get4 s18055 0) p18055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h44 h76 h82 h88 h90 h94 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u44 (R u42 (R u36 Z2244 36) 42) 44)
  have u48 := (R u44 (R u42 (R u36 Z2253 36) 42) 44)
  have u60 := (R u44 (R u42 (R u36 Z2256 36) 42) 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1037,(R u113 Z2531 113),Z4030⟩,⟨⟨Z261,(R (R Z7401 u24 24) u88 88),Z261,Z261⟩,Z1371,(R u102 Z2782 102),(R (R Z4811 u60 60) u124 124)⟩,⟨⟨(R u79 Z550 79),Z7763,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u113 (R u65 Z1705 65) 113),(R u63 Z3127 63),Z5507⟩,⟨(R u79 Z751 79),(R u44 (R u42 Z2137 42) 44),Z3395,Z6548⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7131,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1075,(R u49 Z2550 49),Z4206⟩,⟨⟨Z294,(R (R Z7506 u24 24) u88 88),Z294,Z294⟩,(R u76 Z1437 76),(R u127 Z2837 127),(R Z5189 u48 48)⟩,⟨(R (R u76 Z616 76) u108 108),(R u44 (R u36 Z1838 36) 44),(R u94 Z3210 94),(R (R (R Z5741 u43 43) u60 60) u124 124)⟩,⟨(R u79 Z794 79),(R u42 Z2153 42),Z3525,(R Z6751 u82 82)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1174,(R u113 Z2635 113),(R Z4402 u90 90)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z7538 u24 24) u88 88),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u94 Z1530 94),(R u104 Z2897 104),(R Z5323 u48 48)⟩,⟨Z669,(R u104 (R u102 Z1963 102) 104),(R u127 Z3249 127),Z5992⟩,⟨Z949,Z2345,Z3665,(R (R Z6805 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7254 u82 82),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1287,(R u113 Z2727 113),(R (R Z4546 u60 60) u124 124)⟩,⟨⟨(R u65 Z449 65),Z7594,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u63 (R u15 Z1573 15) 63),Z2965,(R Z5408 u48 48)⟩,⟨(R u94 Z714 94),Z2029,(R u63 Z3273 63),(R (R Z6362 u24 24) u88 88)⟩,⟨Z980,(R u63 (R u15 Z2417 15) 63),Z3832,(R Z6915 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7068 u24 24) u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1052,(R u113 Z2535 113),Z4046⟩,⟨⟨(R Z273 u38 38),(R (R Z7410 u24 24) u88 88),(R Z273 u38 38),(R Z273 u38 38)⟩,Z1382,(R u102 Z2791 102),(R Z4877 u43 43)⟩,⟨⟨(R u79 Z557 79),Z7795,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1813 u100 100),(R u127 Z3152 127),(R (R (R Z5530 u60 60) u90 90) u124 124)⟩,⟨(R u15 Z760 15),(R u42 Z2141 42),Z3455,Z6713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7144,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1086,(R u113 Z2570 113),(R Z4258 u90 90)⟩,⟨⟨(R u15 Z320 15),(R (R Z7511 u24 24) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1471 u30 30),(R u127 Z2847 127),(R (R Z5206 u60 60) u124 124)⟩,⟨(R u15 Z621 15),(R u102 Z1899 102),(R u94 Z3216 94),(R (R (R Z5833 u48 48) u60 60) u124 124)⟩,⟨(R u49 (R u1 Z831 1) 49),Z2229,Z3553,(R Z6761 u82 82)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1180 u88 88),Z2680,(R Z4454 u48 48)⟩,⟨⟨(R u104 Z386 104),(R (R Z7553 u24 24) u88 88),(R u104 Z386 104),(R u104 Z386 104)⟩,(R u94 Z1540 94),(R u49 Z2914 49),(R (R (R Z5338 u60 60) u90 90) u124 124)⟩,⟨(R Z694 u30 30),(R u102 Z1969 102),(R u127 Z3253 127),(R (R Z6114 u24 24) u88 88)⟩,⟨Z961,Z2358,Z3735,Z6815⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7264 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1296,(R u113 Z2738 113),(R (R (R Z4688 u43 43) u60 60) u124 124)⟩,⟨⟨Z459,Z7646,Z459,Z459⟩,(R u127 (R u79 Z1599 79) 127),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z5417 u60 60) u124 124)⟩,⟨Z719,(R u104 Z2064 104),(R u127 Z3298 127),(R (R Z6378 u24 24) u88 88)⟩,⟨Z990,(R u127 (R u79 Z2446 79) 127),Z3874,(R (R Z6949 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7086 u24 24) u88 88),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1059,(R u113 Z2540 113),Z4146⟩,⟨⟨(R u102 Z283 102),(R (R Z7493 u24 24) u88 88),(R u102 Z283 102),(R u102 Z283 102)⟩,Z1392,(R u102 Z2798 102),(R Z5069 u48 48)⟩,⟨⟨(R u76 Z602 76),Z7852,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u36 Z1821 36),(R u127 Z3164 127),(R (R (R Z5579 u60 60) u90 90) u124 124)⟩,⟨(R u79 Z786 79),(R u42 Z2145 42),Z3465,Z6728⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7169,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 Z1122 94),(R u49 Z2608 49),Z4282⟩,⟨⟨(R u79 Z335 79),(R (R Z7527 u24 24) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u94 Z1481 94),Z2855,(R (R Z5256 u60 60) u124 124)⟩,⟨(R u79 Z646 79),Z1923,(R u94 Z3222 94),(R (R (R Z5864 u48 48) u60 60) u124 124)⟩,⟨Z875,(R Z2240 u108 108),Z3614,(R (R Z6793 u24 24) u88 88)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7214 u24 24) u82 82) u88 88),Z141,Z141⟩,Z1259,(R Z2696 u100 100),Z4482⟩,⟨⟨(R Z400 u88 88),(R (R Z7561 u24 24) u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u94 (R Z1547 u90 90) 94),(R u113 Z2943 113),(R (R Z5350 u60 60) u124 124)⟩,⟨Z704,(R Z2002 u40 40),(R u127 Z3257 127),Z6168⟩,⟨Z967,Z2378,Z3774,Z6847⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7307 u24 24) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1303,Z2750,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u76 Z486 76),Z7674,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1630 u24 24) u30 30),Z3018,(R Z5460 u48 48)⟩,⟨(R u79 Z742 79),(R u104 (R u102 Z2072 102) 104),Z3321,(R (R Z6392 u24 24) u88 88)⟩,⟨Z1006,(R u49 Z2510 49),Z3881,(R (R Z6957 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7093 u24 24) u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1070,(R u49 Z2546 49),(R (R Z4182 u60 60) u124 124)⟩,⟨⟨(R u102 Z289 102),(R (R Z7500 u24 24) u88 88),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1396,(R u63 Z2814 63),Z5099⟩,⟨(R u76 Z612 76),(R u36 Z1828 36),Z3194,(R (R (R Z5586 u60 60) u90 90) u124 124)⟩,⟨(R u79 (R u76 Z790 76) 79),(R u44 (R u42 Z2149 42) 44),Z3496,Z6738⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7175 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1154 u24 24),(R u113 Z2624 113),Z4310⟩,⟨⟨(R u79 Z344 79),(R (R Z7531 u24 24) u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1492,(R (R Z2884 u24 24) u40 40),(R Z5309 u48 48)⟩,⟨(R u79 Z657 79),(R u104 (R u102 Z1954 102) 104),(R u63 Z3234 63),(R (R Z5872 u60 60) u124 124)⟩,⟨Z889,Z2327,Z3618,(R (R Z6798 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z7228 u82 82),(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1282 u90 90),(R u49 Z2701 49),Z4524⟩,⟨⟨(R u65 Z440 65),(R (R Z7565 u24 24) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 (R Z1551 u90 90) 94),(R u113 Z2953 113),(R (R Z5371 u60 60) u124 124)⟩,⟨(R u94 Z709 94),(R u104 Z2009 104),(R u127 Z3263 127),(R (R Z6238 u24 24) u88 88)⟩,⟨Z973,(R u102 Z2388 102),Z3827,(R (R Z6887 u24 24) u88 88)⟩⟩,⟨⟨⟨Z244,(R (R Z7319 u24 24) u88 88),Z244,Z244⟩,Z1343,Z2768,(R Z4795 u48 48)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z7740,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3062 127),(R Z5503 u48 48)⟩,⟨(R u79 Z747 79),(R Z2130 u106 106),Z3378,Z6482⟩,⟨(R (R Z1019 u82 82) u88 88),(R u113 Z2527 113),Z3986,Z6998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7044 u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1046,(R u113 Z2532 113),(R Z4034 u48 48)⟩,⟨⟨(R Z270 u38 38),(R (R Z7402 u24 24) u88 88),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1375,(R u102 Z2787 102),(R (R (R Z4824 u60 60) u90 90) u124 124)⟩,⟨⟨(R u79 Z551 79),Z7765,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1712,(R u63 Z3128 63),(R (R Z5508 u60 60) u124 124)⟩,⟨(R u79 Z752 79),(R u44 (R u42 Z2138 42) 44),Z3397,Z6568⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7133,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u49 Z2551 49),Z4210⟩,⟨⟨Z300,(R (R Z7508 u24 24) u88 88),Z300,Z300⟩,(R (R Z1442 u90 90) u124 124),(R u127 Z2840 127),Z5195⟩,⟨(R (R u76 Z617 76) u108 108),Z1871,(R u94 Z3212 94),(R (R (R Z5748 u48 48) u60 60) u124 124)⟩,⟨Z811,(R u42 Z2154 42),Z3536,(R Z6752 u82 82)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u88 88),(R u113 Z2636 113),(R (R Z4406 u48 48) u90 90)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z7542 u24 24) u88 88),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R u94 Z1534 94),(R u104 Z2899 104),(R (R Z5325 u60 60) u124 124)⟩,⟨Z671,(R u104 (R u102 Z1964 102) 104),(R u127 Z3250 127),Z5996⟩,⟨Z951,Z2348,Z3680,Z6806⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7255 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1290,(R u113 Z2731 113),Z4550⟩,⟨⟨(R u65 Z450 65),Z7602,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u127 (R u79 Z1589 79) 127),(R u42 Z2984 42),(R (R (R Z5413 u48 48) u60 60) u124 124)⟩,⟨Z715,(R u104 (R u102 Z2058 102) 104),(R u127 Z3292 127),(R (R Z6364 u24 24) u88 88)⟩,⟨Z984,(R u63 (R u15 Z2421 15) 63),Z3854,(R (R Z6932 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7082 u24 24) u88 88),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1053,(R u113 Z2536 113),Z4126⟩,⟨⟨Z276,Z7465,Z276,Z276⟩,Z1388,(R u102 Z2793 102),(R (R (R Z4899 u48 48) u60 60) u124 124)⟩,⟨⟨(R u76 Z593 76),Z7839,(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1814 u100 100),(R u127 Z3153 127),(R (R (R Z5540 u60 60) u90 90) u124 124)⟩,⟨(R u15 Z761 15),(R u42 Z2142 42),Z3456,(R Z6714 u82 82)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7159,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1095,(R u113 Z2572 113),Z4262⟩,⟨⟨(R u79 Z328 79),(R (R Z7522 u24 24) u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u94 Z1478 94),(R u127 Z2849 127),(R (R Z5231 u48 48) u90 90)⟩,⟨(R u15 Z622 15),(R u102 Z1901 102),(R u94 Z3218 94),(R (R Z5837 u60 60) u124 124)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z2236 u108 108),Z3589,(R Z6763 u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1181,Z2686,Z4458⟩,⟨⟨Z390,(R (R Z7554 u24 24) u88 88),Z390,Z390⟩,(R u94 Z1541 94),(R u49 Z2921 49),(R Z5339 u90 90)⟩,⟨(R Z695 u30 30),(R u102 Z1975 102),(R u127 Z3254 127),(R (R Z6116 u24 24) u88 88)⟩,⟨Z964,(R u42 Z2367 42),Z3739,Z6817⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7287 u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1297,(R u113 Z2739 113),Z4706⟩,⟨⟨Z465,Z7648,Z465,Z465⟩,(R (R Z1627 u24 24) u30 30),(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z5418 u90 90)⟩,⟨(R u15 Z728 15),(R u104 Z2065 104),(R u127 Z3299 127),(R (R Z6386 u24 24) u88 88)⟩,⟨(R Z995 u24 24),(R u127 (R u79 Z2447 79) 127),Z3875,(R (R Z6950 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7087 u24 24) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1063,(R u49 Z2542 49),Z4158⟩,⟨⟨Z285,(R (R Z7495 u24 24) u88 88),Z285,Z285⟩,Z1393,(R u102 Z2799 102),(R (R Z5071 u60 60) u124 124)⟩,⟨(R u76 Z603 76),(R u36 Z1822 36),(R u127 Z3166 127),(R (R (R (R Z5582 u48 48) u60 60) u90 90) u124 124)⟩,⟨(R u79 Z787 79),(R u42 Z2146 42),Z3488,(R Z6731 u82 82)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7170,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1125 u82 82) u88 88),(R u113 Z2621 113),(R Z4290 u43 43)⟩,⟨⟨(R u79 Z340 79),(R (R Z7528 u24 24) u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u94 Z1482 94),Z2859,(R (R Z5266 u60 60) u124 124)⟩,⟨(R u79 Z647 79),(R u104 (R u102 Z1951 102) 104),(R u94 Z3223 94),(R Z5865 u48 48)⟩,⟨Z886,Z2241,Z3615,(R (R Z6794 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z7217 u82 82),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1273,(R (R Z2697 u100 100) u124 124),(R Z4498 u48 48)⟩,⟨⟨(R u1 Z414 1),(R (R Z7562 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u94 (R Z1548 u90 90) 94),(R u113 Z2946 113),Z5352⟩,⟨(R u94 Z705 94),(R u104 Z2004 104),(R u127 Z3259 127),(R (R (R Z6178 u24 24) u82 82) u88 88)⟩,⟨Z969,(R u102 Z2382 102),Z3813,Z6855⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7308 u24 24) u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1304,Z2753,(R (R Z4730 u60 60) u124 124)⟩,⟨⟨(R u76 Z496 76),Z7677,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u94 Z1645 94),(R u127 Z3056 127),(R (R Z5462 u60 60) u124 124)⟩,⟨(R u79 Z743 79),(R u104 Z2076 104),Z3325,(R (R Z6394 u24 24) u88 88)⟩,⟨Z1016,(R u49 Z2524 49),Z3943,(R (R Z6958 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7094 u24 24) u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1071,(R u49 Z2547 49),Z4190⟩,⟨⟨(R u102 Z291 102),(R (R Z7502 u24 24) u88 88),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1405,(R u63 Z2815 63),(R (R (R Z5113 u60 60) u90 90) u124 124)⟩,⟨(R (R u76 Z613 76) u108 108),(R u44 (R u36 Z1832 36) 44),(R Z3200 u30 30),(R (R Z5606 u60 60) u124 124)⟩,⟨(R u79 (R u76 Z791 76) 79),(R u44 (R u42 Z2150 42) 44),Z3510,Z6745⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7187 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1167,(R u113 Z2632 113),(R (R Z4362 u60 60) u124 124)⟩,⟨⟨(R u79 Z346 79),(R (R Z7535 u24 24) u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1499,(R (R Z2885 u24 24) u40 40),(R (R Z5310 u60 60) u124 124)⟩,⟨(R u79 Z658 79),(R u102 Z1957 102),(R u63 Z3238 63),Z5954⟩,⟨Z917,Z2340,Z3619,(R (R Z6802 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z7229 u82 82),(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1283 u90 90),(R u49 Z2706 49),(R Z4530 u43 43)⟩,⟨⟨(R u65 Z441 65),(R (R Z7566 u24 24) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u94 (R Z1552 u90 90) 94),(R u113 Z2955 113),(R Z5391 u43 43)⟩,⟨Z710,(R u104 Z2010 104),Z3264,(R (R Z6294 u24 24) u88 88)⟩,⟨Z974,(R u102 Z2389 102),Z3829,Z6898⟩⟩,⟨⟨⟨Z247,Z7331,Z247,Z247⟩,Z1361,(R Z2776 u38 38),(R (R Z4797 u60 60) u124 124)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z7745,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3063 127),(R (R (R Z5504 u48 48) u60 60) u124 124)⟩,⟨(R u79 Z748 79),(R Z2131 u106 106),Z3380,Z6490⟩,⟨(R Z1021 u88 88),(R u113 Z2528 113),(R Z3994 u90 90),Z7013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7050 u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1048,(R u113 Z2533 113),(R (R Z4042 u60 60) u124 124)⟩,⟨⟨(R Z271 u38 38),(R (R Z7408 u24 24) u88 88),(R Z271 u38 38),(R Z271 u38 38)⟩,Z1376,(R u102 Z2789 102),(R Z4853 u43 43)⟩,⟨⟨(R u79 Z555 79),Z7766,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1762 u100 100) u106 106),(R u63 Z3140 63),(R Z5510 u90 90)⟩,⟨(R u79 Z754 79),(R u44 (R u42 Z2139 42) 44),Z3399,Z6580⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7134,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1082,(R u113 Z2568 113),Z4242⟩,⟨⟨(R u15 Z308 15),(R (R Z7509 u24 24) u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1447,(R u127 Z2841 127),(R Z5202 u43 43)⟩,⟨Z618,(R Z1894 u38 38),(R u94 Z3213 94),(R (R Z5750 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u42 Z2155 42),Z3538,(R Z6754 u82 82)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1177 u88 88),Z2647,(R Z4418 u90 90)⟩,⟨⟨Z380,(R (R Z7543 u24 24) u88 88),Z380,Z380⟩,(R u94 Z1535 94),(R u104 Z2902 104),(R Z5329 u90 90)⟩,⟨Z689,(R u104 (R u102 Z1965 102) 104),(R u127 Z3251 127),Z6042⟩,⟨Z952,(R u42 Z2354 42),Z3682,Z6808⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7256 u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1291,(R u113 Z2732 113),Z4630⟩,⟨⟨(R u65 Z452 65),Z7604,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u127 (R u79 Z1595 79) 127),(R (R Z3012 u106 106) u124 124),(R Z5414 u48 48)⟩,⟨(R u94 Z716 94),(R u104 (R u102 Z2059 102) 104),(R u127 Z3293 127),(R (R Z6366 u24 24) u88 88)⟩,⟨Z985,(R u127 (R u79 Z2437 79) 127),Z3861,(R (R Z6946 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7083 u24 24) u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1057,(R u113 Z2537 113),(R Z4134 u90 90)⟩,⟨⟨(R u102 Z277 102),(R (R Z7489 u24 24) u88 88),(R u102 Z277 102),(R u102 Z277 102)⟩,Z1389,(R u102 Z2795 102),(R (R Z4901 u60 60) u124 124)⟩,⟨⟨(R u76 Z594 76),Z7849,(R u76 Z594 76),(R u76 Z594 76)⟩,(R Z1815 u100 100),(R u127 Z3154 127),(R (R (R Z5564 u60 60) u90 90) u124 124)⟩,⟨(R u15 Z766 15),(R u42 Z2143 42),Z3458,(R (R Z6717 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7162,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 Z1110 94),(R u113 Z2573 113),Z4266⟩,⟨⟨(R u79 Z331 79),(R (R Z7523 u24 24) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u94 Z1479 94),(R u127 Z2850 127),(R (R (R Z5233 u60 60) u90 90) u124 124)⟩,⟨(R u15 Z634 15),(R u102 Z1905 102),(R u94 Z3219 94),(R (R (R (R Z5858 u43 43) u48 48) u60 60) u124 124)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z2237 u108 108),Z3591,(R (R Z6765 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1236,(R (R Z2694 u100 100) u124 124),(R (R Z4462 u60 60) u124 124)⟩,⟨⟨(R u104 Z392 104),(R (R Z7555 u24 24) u88 88),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u94 Z1542 94),(R u49 Z2926 49),Z5341⟩,⟨Z702,Z1977,(R u127 Z3255 127),Z6132⟩,⟨Z965,(R u102 Z2376 102),Z3756,Z6828⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7290 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1298,(R u113 Z2744 113),(R (R (R Z4714 u48 48) u60 60) u124 124)⟩,⟨⟨Z476,Z7651,Z476,Z476⟩,(R (R Z1628 u24 24) u30 30),(R (R Z3016 u90 90) u106 106),(R (R (R Z5429 u60 60) u90 90) u124 124)⟩,⟨(R u15 Z732 15),(R u104 (R u102 Z2070 102) 104),(R u127 Z3300 127),(R (R Z6388 u24 24) u88 88)⟩,⟨Z1004,(R u104 Z2500 104),Z3879,(R (R Z6955 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7091 u24 24) u88 88),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,(R u49 Z2544 49),Z4170⟩,⟨⟨(R u102 Z286 102),(R (R Z7497 u24 24) u88 88),(R u102 Z286 102),(R u102 Z286 102)⟩,Z1394,Z2801,(R (R Z5086 u60 60) u124 124)⟩,⟨(R u76 Z605 76),(R u44 (R u36 Z1826 36) 44),Z3175,(R (R Z5583 u48 48) u90 90)⟩,⟨(R u79 Z788 79),(R u44 (R u42 Z2147 42) 44),Z3491,(R (R Z6734 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7171,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1129,(R u113 Z2622 113),Z4294⟩,⟨⟨(R u79 Z341 79),(R (R Z7529 u24 24) u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u94 Z1483 94),(R (R Z2882 u24 24) u40 40),(R (R Z5290 u60 60) u124 124)⟩,⟨(R u79 Z648 79),(R u104 (R u102 Z1952 102) 104),Z3224,(R (R (R Z5869 u48 48) u60 60) u124 124)⟩,⟨Z887,Z2318,Z3616,(R (R Z6796 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z7218 u82 82),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1274,(R (R Z2698 u100 100) u124 124),(R (R Z4506 u60 60) u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z7563 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 (R Z1549 u90 90) 94),(R u113 Z2947 113),(R Z5367 u43 43)⟩,⟨(R u94 Z707 94),(R u104 Z2006 104),(R u127 Z3260 127),(R Z6186 u82 82)⟩,⟨Z970,(R u102 Z2383 102),Z3817,Z6882⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7316 u24 24) u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1308,Z2755,(R (R Z4782 u60 60) u124 124)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z7683,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R Z1657 u88 88),(R u127 Z3057 127),Z5485⟩,⟨(R u79 Z744 79),(R u104 (R Z2081 u100 100) 104),Z3372,(R (R Z6398 u24 24) u88 88)⟩,⟨(R (R Z1017 u82 82) u88 88),(R u113 Z2525 113),(R Z3959 u48 48),Z6968⟩⟩⟩,⟨⟨⟨⟨Z35,Z7098,Z35,Z35⟩,Z1072,(R u49 Z2548 49),(R Z4198 u90 90)⟩,⟨⟨(R u102 Z292 102),(R (R Z7503 u24 24) u88 88),(R u102 Z292 102),(R u102 Z292 102)⟩,(R u76 Z1426 76),(R u63 Z2826 63),(R (R Z5146 u60 60) u124 124)⟩,⟨(R (R u76 Z614 76) u108 108),(R u44 (R u36 Z1833 36) 44),(R Z3201 u30 30),(R (R (R Z5648 u48 48) u60 60) u124 124)⟩,⟨(R u79 Z792 79),(R u44 (R u42 Z2151 42) 44),Z3517,Z6747⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1168,(R u113 Z2633 113),(R Z4378 u90 90)⟩,⟨⟨Z349,(R (R Z7536 u24 24) u88 88),Z349,Z349⟩,(R u94 Z1528 94),(R u104 Z2888 104),(R (R Z5312 u60 60) u124 124)⟩,⟨(R u79 Z659 79),(R u104 (R u102 Z1961 102) 104),(R u63 Z3247 63),(R (R Z5974 u24 24) u88 88)⟩,⟨Z922,Z2343,Z3620,(R (R Z6803 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z7236 u82 82),(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1285 u90 90),(R u49 Z2707 49),Z4534⟩,⟨⟨(R u65 Z446 65),Z7568,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u63 (R u15 Z1563 15) 63),(R u113 Z2956 113),(R Z5393 u48 48)⟩,⟨(R u94 Z711 94),(R u104 Z2013 104),(R u63 Z3266 63),(R (R Z6350 u24 24) u88 88)⟩,⟨Z978,Z2390,Z3830,(R (R (R Z6903 u24 24) u82 82) u88 88)⟩⟩,⟨⟨⟨Z249,Z7342,Z249,Z249⟩,Z1369,(R Z2778 u38 38),(R Z4809 u48 48)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z7755,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u113 (R u65 Z1701 65) 113),(R Z3068 u124 124),(R Z5505 u48 48)⟩,⟨(R u79 Z749 79),(R Z2133 u106 106),Z3392,Z6534⟩,⟨(R (R Z1022 u82 82) u88 88),(R u113 Z2529 113),Z4006,Z7034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7054 u24 24) u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1051,(R u113 Z2534 113),(R (R Z4044 u60 60) u124 124)⟩,⟨⟨(R Z272 u38 38),(R (R Z7409 u24 24) u88 88),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1381,Z2790,(R (R Z4857 u60 60) u124 124)⟩,⟨⟨(R u79 Z556 79),Z7767,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1812 u100 100),(R u127 Z3151 127),(R Z5518 u90 90)⟩,⟨(R u79 Z757 79),(R u44 (R u42 Z2140 42) 44),Z3452,Z6672⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7136,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1083,(R u113 Z2569 113),(R (R Z4246 u60 60) u124 124)⟩,⟨⟨(R u15 Z309 15),(R (R Z7510 u24 24) u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1470 u30 30),(R u127 Z2846 127),(R Z5204 u48 48)⟩,⟨(R u15 Z619 15),(R Z1896 u38 38),Z3214,(R (R Z5752 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u42 Z2156 42),Z3542,(R Z6755 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1179 u88 88),(R u36 Z2666 36),Z4426⟩,⟨⟨(R u104 Z383 104),(R (R Z7545 u24 24) u88 88),(R u104 Z383 104),(R u104 Z383 104)⟩,(R u94 Z1536 94),(R Z2907 u88 88),(R (R Z5336 u48 48) u90 90)⟩,⟨(R Z692 u30 30),(R u104 (R u102 Z1966 102) 104),(R u127 Z3252 127),(R (R Z6046 u24 24) u88 88)⟩,⟨Z960,(R u42 Z2355 42),Z3686,Z6809⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7262 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1292,(R u113 Z2733 113),Z4646⟩,⟨⟨Z455,Z7631,Z455,Z455⟩,(R u127 (R u79 Z1598 79) 127),(R (R Z3013 u90 90) u124 124),(R (R Z5415 u60 60) u124 124)⟩,⟨(R u94 Z717 94),(R u104 (R u102 Z2060 102) 104),(R u127 Z3294 127),(R (R Z6370 u24 24) u88 88)⟩,⟨Z986,(R u127 (R u79 Z2443 79) 127),Z3866,(R (R Z6947 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7085 u24 24) u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,(R u113 Z2538 113),Z4142⟩,⟨⟨(R u102 Z282 102),(R (R Z7491 u24 24) u88 88),(R u102 Z282 102),(R u102 Z282 102)⟩,Z1390,(R u102 Z2796 102),(R (R Z4903 u60 60) u124 124)⟩,⟨⟨(R u76 Z599 76),Z7850,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u44 (R u36 Z1820 36) 44),(R u127 Z3162 127),(R (R Z5577 u48 48) u90 90)⟩,⟨(R u79 (R u76 Z785 76) 79),(R u42 Z2144 42),Z3464,Z6721⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7167,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u94 Z1111 94),(R u113 Z2575 113),Z4270⟩,⟨⟨(R u79 Z334 79),(R (R Z7525 u24 24) u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u94 Z1480 94),(R u127 Z2852 127),(R (R Z5245 u60 60) u124 124)⟩,⟨(R u79 Z645 79),(R u102 Z1906 102),(R u94 Z3221 94),(R (R Z5859 u43 43) u48 48)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z2238 u108 108),Z3613,(R (R Z6779 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1241,(R Z2695 u124 124),Z4470⟩,⟨⟨(R u104 Z397 104),(R (R Z7556 u24 24) u88 88),(R u104 Z397 104),(R u104 Z397 104)⟩,(R u94 Z1546 94),(R u113 Z2940 113),(R Z5348 u48 48)⟩,⟨(R u94 Z703 94),(R Z2001 u40 40),(R u127 Z3256 127),Z6148⟩,⟨Z966,Z2377,Z3763,Z6845⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7291 u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1302,(R u113 Z2745 113),(R Z4718 u48 48)⟩,⟨⟨(R u42 Z478 42),Z7665,(R u42 Z478 42),(R u42 Z478 42)⟩,(R Z1629 u30 30),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z5452 u60 60) u124 124)⟩,⟨(R u15 Z741 15),(R u104 (R u102 Z2071 102) 104),(R Z3316 u124 124),(R (R Z6390 u24 24) u88 88)⟩,⟨Z1005,(R Z2503 u108 108),Z3880,(R (R Z6956 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7092 u24 24) u88 88),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1069,(R u49 Z2545 49),(R Z4174 u48 48)⟩,⟨⟨(R u102 Z288 102),(R (R Z7498 u24 24) u88 88),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1395,Z2806,(R Z5098 u48 48)⟩,⟨(R u76 Z608 76),(R u44 (R u36 Z1827 36) 44),Z3177,(R (R (R Z5584 u60 60) u90 90) u124 124)⟩,⟨(R u79 (R u76 Z789 76) 79),(R u44 (R u42 Z2148 42) 44),Z3495,Z6735⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1153 u24 24),(R u113 Z2623 113),(R Z4298 u48 48)⟩,⟨⟨(R u79 Z343 79),(R (R Z7530 u24 24) u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1491,(R (R Z2883 u24 24) u40 40),(R (R (R Z5308 u48 48) u60 60) u124 124)⟩,⟨(R u79 Z656 79),(R u104 (R u102 Z1953 102) 104),(R u63 Z3232 63),(R (R (R Z5871 u48 48) u60 60) u124 124)⟩,⟨Z888,Z2319,Z3617,(R (R Z6797 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z7224 u82 82),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1277,(R (R Z2699 u100 100) u124 124),Z4522⟩,⟨⟨(R u65 Z437 65),(R (R Z7564 u24 24) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1550 94),(R u113 Z2952 113),(R Z5369 u48 48)⟩,⟨Z708,(R u104 Z2007 104),(R u127 Z3261 127),(R Z6222 u82 82)⟩,⟨Z972,Z2384,Z3826,(R Z6884 u82 82)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7317 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1341,Z2764,Z4788⟩,⟨⟨Z512,Z7684,Z512,Z512⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3061 127),(R (R Z5486 u60 60) u124 124)⟩,⟨(R u79 Z745 79),Z2121,Z3375,Z6402⟩,⟨(R (R Z1018 u82 82) u88 88),(R u113 Z2526 113),Z3978,Z6980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7104,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1074,(R u49 Z2549 49),Z4202⟩,⟨⟨(R u102 Z293 102),(R (R Z7504 u24 24) u88 88),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u76 Z1428 76),(R u127 Z2834 127),(R Z5183 u48 48)⟩,⟨(R (R u76 Z615 76) u108 108),(R u36 Z1834 36),Z3208,(R (R Z5730 u60 60) u124 124)⟩,⟨(R u79 Z793 79),(R u44 (R u42 Z2152 42) 44),Z3524,(R (R (R Z6750 u24 24) u82 82) u88 88)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1171,(R u113 Z2634 113),(R Z4390 u90 90)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z7537 u24 24) u88 88),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u94 Z1529 94),(R u104 Z2891 104),Z5316⟩,⟨(R u79 Z660 79),(R u104 (R u102 Z1962 102) 104),(R u127 Z3248 127),Z5990⟩,⟨Z948,Z2344,Z3661,(R (R Z6804 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z7248 u82 82),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1286 u90 90),(R u49 Z2719 49),(R Z4538 u48 48)⟩,⟨⟨(R u65 Z447 65),Z7588,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2958 113),(R (R (R Z5406 u43 43) u60 60) u124 124)⟩,⟨(R u94 Z713 94),Z2015,(R u63 Z3268 63),(R (R Z6354 u24 24) u88 88)⟩,⟨Z979,(R u102 Z2394 102),Z3831,(R Z6914 u82 82)⟩⟩,⟨⟨⟨Z258,(R (R Z7399 u24 24) u88 88),Z258,Z258⟩,Z1370,Z2781,Z4810⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z7758,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u113 (R u65 Z1704 65) 113),Z3124,(R (R Z5506 u60 60) u124 124)⟩,⟨(R u79 Z750 79),(R Z2134 u106 106),Z3393,Z6536⟩,⟨Z1025,(R u113 Z2530 113),Z4018,Z7035⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18055 ok18055)
