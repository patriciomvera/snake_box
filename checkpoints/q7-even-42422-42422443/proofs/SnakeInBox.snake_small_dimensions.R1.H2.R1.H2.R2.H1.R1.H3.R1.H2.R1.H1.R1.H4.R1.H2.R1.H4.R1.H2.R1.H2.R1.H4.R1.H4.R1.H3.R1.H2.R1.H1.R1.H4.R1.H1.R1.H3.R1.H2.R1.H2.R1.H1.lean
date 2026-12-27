import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s33107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 990868890009960460) (lf 57349)) (node (lf 85835946946058649289785356) (lf 1008885487811330064) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 136351656640566) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1004411579695415334) (lf 1990851) (lf 1990851))) (node (node (lf 9740061028098481635332) (lf 3244363) (lf 990873288056635412) (lf 9740061028098481635332)) (node (lf 11544100996) (lf 981868287690965016) (lf 11544100996) (lf 11544100996)) (node (lf 1053955576127045770) (lf 1135020364117164108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 882810542673657912) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706439) (lf 3219847) (lf 945849385739747370) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 11274666024) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045651) (lf 105015306608690) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 1004423676470984774) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 702640712344371216) (lf 909834882237677636) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1135001672419541036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 1004410478438940684) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 765686707470549000) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597575) (lf 3227943) (lf 8117513225325939146764) (lf 1597575)) (node (lf 990878240020267148) (lf 6346382606463792283672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940561512599404548) (lf 8265069188806141919290) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 105014769451050) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3293523) (lf 801731997163995174) (lf 5033271307)) (node (lf 1384489) (lf 756690504405811228) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1135030259721961548) (lf 1695823) (lf 1695823)) (node (lf 7986913395) (lf 1044957721445335096) (lf 7986913395) (lf 7986913395))) (node (node (lf 720655664502898824) (lf 1080943082922598416) (lf 990889780731052082) (lf 720655664502898824)) (node (lf 32439284424723) (lf 136350717116456) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248672278) (lf 1004384089891045384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 1044957722653294666) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7896026202252887867526) (lf 94567664025616) (lf 990902974870585418) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 16107044910) (lf 31339772715033) (lf 31339772715033)) (node (lf 105180088500219139439820828) (lf 1044957718492545036) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023647) (lf 74772159889416) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000375941) (lf 3326257) (lf 765693305882492948) (lf 10000375941)) (node (lf 1269911) (lf 10200924184) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 117661569302606) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145191) (lf 1044940128319766570) (lf 16175145191) (lf 16175145191))) (node (node (lf 42333143932939) (lf 3318163) (lf 882796791798988838) (lf 42333143932939)) (node (lf 12416524425) (lf 100066027552796) (lf 12416524425) (lf 12416524425)) (node (lf 62127843434573) (lf 9298167932724164952142) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 122610311200828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 1597516) (lf 7748515317645549535288) (lf 14161191059)) (node (lf 1089973376486105234) (lf 94563637510188) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 2039961) (lf 909801897895477256) (lf 2039961) (lf 2039961)) (node (lf 8389615707) (lf 1044950575089516626) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 100065222246416) (lf 10268893321) (lf 10268893321)) (node (lf 833265998702641304) (lf 117659824472116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778319) (lf 882810540257738772) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 7453151215494289850380) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 882786895388966932) (lf 9597689991)) (node (lf 6509830161) (lf 117657945423896) (lf 6509830161) (lf 6509830161)) (node (lf 43435877294091) (lf 123159932829786) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040943819) (lf 1004413779524010034) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 3309929) (lf 8117396148228301717546) (lf 6346382602072256233604)) (node (lf 128654404575370) (lf 1008892084881031196) (lf 128654404575370) (lf 128654404575370)) (node (lf 50033618214931) (lf 9298140915524447191126) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320629) (lf 1004423676336767044) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83418980840614172431630340) (lf 6346364587667236257808) (lf 9003002001051137835064) (lf 83418980840614172431630340)) (node (lf 11363716799950966136852) (lf 123156845821996) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003542139091) (lf 1004384090159480844) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 6272523563778688778248) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698127515) (lf 136349106503696) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998078634) (lf 981883680853753908) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843877) (lf 1044940126843371540) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 8560054939110678544396) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548869) (lf 3244315) (lf 882782498147827724) (lf 548869)) (node (lf 85837127663781805736230924) (lf 8043744265628499492880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 8265123229802647207990) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1004418176765280294) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778631) (lf 3359055) (lf 8560235087493820203028) (lf 10268778631)) (node (lf 30239724216359) (lf 8043744270026546003992) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140427) (lf 136347495596108) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194319) (lf 1004411580903374904) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973581) (lf 3506557) (lf 9003001993354556440618) (lf 1140973581)) (node (lf 3154452497) (lf 100066832859176) (lf 3154452497) (lf 3154452497)) (node (lf 64327135158293) (lf 122608834625599) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 1098987173548294214) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 9150287701274697891856) (lf 945863679390908484) (lf 5838675991)) (node (lf 101717107957927) (lf 837768490630152238) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 909832137485139980) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 8117333079141820743688) (lf 974943) (lf 974943)))) (node (node (node (lf 873778601320824964) (lf 3195179) (lf 9003056020057410568204) (lf 873778601320824964)) (node (lf 270351) (lf 7600761203478323494936) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 9298140900131284402234) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1004410480452206634) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3408215) (lf 828753596270444582) (lf 5033517067)) (node (lf 31338833174537) (lf 8855193845887406506012) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 981897974504915022) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332435) (lf 107764957872188) (lf 8255332435) (lf 8255332435))) (node (node (lf 87970662154376) (lf 13087506460) (lf 9003001997752602951730) (lf 87970662154376)) (node (lf 102816619602099) (lf 1134999473396219944) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134423) (lf 860285394489851912) (lf 14430134423) (lf 14430134423)) (node (lf 16712130793) (lf 115455096930384) (lf 16712130793) (lf 16712130793))) (node (node (lf 31337759301641) (lf 8264916043329066860560) (lf 990907372917112912) (lf 31337759301641)) (node (lf 66524279119913) (lf 1117005965339246638) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766813) (lf 860278798225293332) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 8117450172732132589576) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 6789203541226405904404) (lf 13221666949)) (node (lf 1237135) (lf 810731501447970840) (lf 1237135) (lf 1237135)) (node (lf 13356277897) (lf 138552290541646) (lf 13356277897) (lf 13356277897)) (node (lf 136905372803241) (lf 1099000916034355242) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42334217805837) (lf 3473761) (lf 909818389563260966) (lf 42334217805837)) (node (lf 1400875) (lf 10469605404) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 1080981565829988436) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867093) (lf 134155384815676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 14631329882) (lf 8117459206319666413624) (lf 14161436819)) (node (lf 31339638579221) (lf 9297969755648862617644) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626206978131) (lf 945830694914506760) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255135803) (lf 1098993765584724050) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393365) (lf 9150404794865009737744) (lf 12416393365) (lf 12416393365)) (node (lf 1116994424494424216) (lf 136351522422836) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1827023) (lf 1004411578487455764) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 9002677717688710758412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 990873288056471572) (lf 11208351879)) (node (lf 10805780625) (lf 136349643374616) (lf 10805780625) (lf 10805780625)) (node (lf 50033081278475) (lf 131956428636256) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517099) (lf 1004418177570586674) (lf 16980517099) (lf 16980517099))) (node (node (lf 774704907278172292) (lf 3482023) (lf 93463857561642) (lf 774704907278172292)) (node (lf 3020251149) (lf 981870486714220572) (lf 3020251149) (lf 3020251149)) (node (lf 102158438002440724053245970) (lf 9150666042126304673878) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863540) (lf 1098986074036666436) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 99516071190675) (lf 684626313297985552) (lf 990899676335603772) (lf 99516071190675)) (node (lf 12148170901) (lf 927836086473424940) (lf 12148170901) (lf 12148170901)) (node (lf 120410684874907) (lf 765688908842614796) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619388) (lf 9002641686692668473352) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111115) (lf 963849490866470928) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 8043744285419708792884) (lf 33539064504365) (lf 33539064504365)) (node (lf 876647) (lf 1098959680724262932) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 7453286323483111211020) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 9002893890470824935436) (lf 286739)) (node (lf 88521223348365) (lf 9298122862643030704144) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 119859250413626) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1044957720237375526) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342520453) (lf 3178833) (lf 9003056024455457079316) (lf 11342520453)) (node (lf 100616656707719) (lf 9298122867041077215256) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132458688525) (lf 1080981565829988428) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 105015709139000) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 3408255) (lf 9002839868166017318962) (lf 44531361882121)) (node (lf 7583670313) (lf 8043618178033072422952) (lf 7583670313) (lf 7583670313)) (node (lf 64327135043605) (lf 115461539487826) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 122609103142986) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893319) (lf 756683907336044560) (lf 8117513256112264724548) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 12482723886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057741) (lf 122604942393356) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 828737102253850632) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 747678907372978196) (lf 4630585349)) (node (lf 188431) (lf 92369177608216) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 688204) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454243881) (lf 909820589593149482) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624254603) (lf 3359067) (lf 909818389160493094) (lf 13624254603)) (node (lf 7046897705) (lf 8264916049926136627228) (lf 7046897705) (lf 7046897705)) (node (lf 131405532717255) (lf 8043744299713359953998) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 122608834625596) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 878300894926897196) (lf 909828284765143096) (lf 3422724115)) (node (lf 133603213615283) (lf 963862685006069800) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843415) (lf 105012487749640) (lf 1843415) (lf 1843415)) (node (lf 17249018101) (lf 122610311200848) (lf 17249018101) (lf 17249018101))) (node (node (lf 31338296188937) (lf 6715425569931664982032) (lf 8560280157574954451026) (lf 31338296188937)) (node (lf 101717107974297) (lf 819754093865517108) (lf 101717107974297) (lf 101717107974297)) (node (lf 1135030266232520860) (lf 860285395295158292) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 8117513223126915891208) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 9002812830075578630164) (lf 1543577607)) (node (lf 1826959) (lf 9297969744653746339864) (lf 1826959) (lf 1826959)) (node (lf 1908933) (lf 16107044948) (lf 1908933) (lf 1908933)) (node (lf 1925227) (lf 122607492366386) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 3162467) (lf 1098969576328790054) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 123155772080156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192721) (lf 1117012562409111636) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329300565) (lf 909834889686761540) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 29139004497941) (lf 16107044899) (lf 9002920936257845018680) (lf 29139004497941)) (node (lf 64324987412501) (lf 8043618180232095678508) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 1044940126038065160) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 1044957723861254236) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 8264979093723850162192) (lf 1269787) (lf 1269787)) (node (lf 67624059232299) (lf 963869282075770932) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450695248) (lf 81370236452884) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 7231871351402665394188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 882786896194338836) (lf 13356032135)) (node (lf 352291) (lf 963853888912982040) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 138554572243056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16913400042) (lf 1044940128856637490) (lf 16913400042) (lf 16913400042))) (node (node (lf 5301739535) (lf 3309941) (lf 882798990822244394) (lf 5301739535)) (node (lf 11611234445) (lf 8265105201110486532124) (lf 11611234445) (lf 11611234445)) (node (lf 133605092909203) (lf 9298276025712291807322) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 909835982755938374) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 6198808649475800924176) (lf 111056043720764) (lf 99516071190661)) (node (lf 16443187381) (lf 1008900880974053420) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029609626) (lf 1004400582834143244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025498824769596) (lf 7748299118475156291592) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51129237069845) (lf 1116971880478769168) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860077) (lf 9298167918430513791028) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 1004400584578973734) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 7453313345080875483148) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 945832893065330700) (lf 1204357)) (node (lf 720662262378037388) (lf 8855446040869469945872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 860285396771553322) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342651529) (lf 3162451) (lf 7305676356389798494246) (lf 11342651529)) (node (lf 126456052383911) (lf 9298140881439586730008) (lf 126456052383911) (lf 126456052383911)) (node (lf 51132458639373) (lf 1080983764853276748) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 1004418177973239864) (lf 16175194345) (lf 16175194345))) (node (node (lf 82209907356971112272592904) (lf 1597475) (lf 882803388868755506) (lf 82209907356971112272592904)) (node (lf 11216124825265393434640) (lf 117659019165736) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1761367) (lf 860264503768612872) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 990902975072010314) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 9297915697060171284496) (lf 9003002007648207601732) (lf 14429642899)) (node (lf 1515577) (lf 688174) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 990868890211549196) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056431) (lf 8560117987306438590472) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3522863) (lf 6789167512429386874900) (lf 9463472261)) (node (lf 1319063) (lf 774702703892070424) (lf 1319063) (lf 1319063)) (node (lf 15503843527) (lf 16107044940) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960349040680) (lf 945860936517435434) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624369291) (lf 3490139) (lf 1044926379994873894) (lf 13624369291)) (node (lf 11342766217) (lf 98966515908636) (lf 11342766217) (lf 11342766217)) (node (lf 999912930287337614) (lf 9298122896727891165262) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 14965932092) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 1597486) (lf 1044936275599523896) (lf 5570453523)) (node (lf 133602945163411) (lf 9298122875837170237480) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761433) (lf 1004410478170505224) (lf 1761433) (lf 1761433)) (node (lf 17249018089) (lf 134148203995216) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330428896601853558792) (lf 810727103401459728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297241) (lf 8264979113515059462196) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 828743701672427540) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 6272559594774731063308) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 828743700665794580) (lf 4764852231)) (node (lf 2214830097) (lf 837753099212242968) (lf 2214830097) (lf 2214830097)) (node (lf 127556637982856) (lf 123159664394326) (lf 127556637982856) (lf 127556637982856)) (node (lf 1958123) (lf 891817741525762098) (lf 1958123) (lf 1958123))) (node (node (lf 86321394720901) (lf 3342691) (lf 828755793951522858) (lf 86321394720901)) (node (lf 129205167038635) (lf 927827290380402716) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 1135043453861691476) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 122608700489796) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801187861) (lf 16913031292) (lf 1098979471933440056) (lf 46732801187861)) (node (lf 64325524299797) (lf 113261241024556) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961242) (lf 1098953083654496264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 1099005865245966440) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957988797898440714) (lf 117657408552976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665770) (lf 1135006070465986612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12987084341976450596896) (lf 1004418175557320724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3350935) (lf 765688906493804556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 9002893894868871446548) (lf 13745036271621)) (node (lf 12148088965) (lf 7896134288639582126104) (lf 12148088965) (lf 12148088965)) (node (lf 120410416439435) (lf 981897974504865868) (lf 120410416439435) (lf 120410416439435)) (node (lf 16913399980) (lf 1098976173398679602) (lf 16913399980) (lf 16913399980))) (node (node (lf 9731956875) (lf 3424633) (lf 909820588586516522) (lf 9731956875)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 1089988771729391762) (lf 105012756471820) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 945864786217418822) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733705035423890) (lf 6715317483540607893520) (lf 134148203872316) (lf 810733705035423890)) (node (lf 1499191) (lf 8265069181109560524844) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 76972189777932) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719069) (lf 6789149491433807593480) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 8265069165716397735952) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 117659958689846) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 122606687060006) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 8560117989505461846028) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 1044912086343712780) (lf 90117)) (node (lf 85837127537679366701088780) (lf 1080943082922999824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 138550679928886) (lf 1564859) (lf 1564859)) (node (lf 133056612319426) (lf 1004413778718703654) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 9740061028098951421958) (lf 3260747) (lf 1044916484390387732) (lf 9740061028098951421958)) (node (lf 12080971908) (lf 1008889885857841176) (lf 12080971908) (lf 12080971908)) (node (lf 1053962173196812426) (lf 117653516222540) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 882806688410271800) (lf 7449731119) (lf 7449731119))) (node (node (lf 927820697673220230) (lf 3375485) (lf 990885382684540970) (lf 927820697673220230)) (node (lf 3154485289) (lf 6715425583125804515368) (lf 3154485289) (lf 3154485289)) (node (lf 51132995624981) (lf 12818571324) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 1044943978019749958) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 8043483056850111528976) (lf 7748542345840383574084) (lf 1677910035)) (node (lf 93696104730989123407855638) (lf 8265105209906579554348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 891817738975625228) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 7231889363602151653384) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3309863) (lf 9002956940865608237068) (lf 1204363)) (node (lf 990879889489035404) (lf 6862891440528599253016) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565910645915652) (lf 963872580610719802) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 122606955495466) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3342675) (lf 9002812839971183280166) (lf 2885804043)) (node (lf 3825541159) (lf 7600815248872875294748) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 1117024657037197388) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 1098983324787834936) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724123619464) (lf 1080943082922860560) (lf 1044932977064804402) (lf 79724123619464)) (node (lf 63225878437907) (lf 138549740404776) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248573974) (lf 860278797419986952) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 1098989372571549770) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1253401) (lf 774698305845559312) (lf 1044946171204337738) (lf 1253401)) (node (lf 66524279136297) (lf 16643981358) (lf 66524279136297) (lf 66524279136297)) (node (lf 105181121517887267174711324) (lf 1098983321835044876) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023615) (lf 990866690986704904) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1155205) (lf 3162419) (lf 8117333085738890510356) (lf 1155205)) (node (lf 1269903) (lf 1116976278525034520) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 123159127523406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 1044928579018416170) (lf 16712016103) (lf 16712016103))) (node (node (lf 24740957921293) (lf 3375457) (lf 7748515307749944885286) (lf 24740957921293)) (node (lf 15637881001) (lf 819740899725983772) (lf 15637881001) (lf 15637881001)) (node (lf 44535523155985) (lf 9150666037728258162766) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 127556167467068) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 13826023502) (lf 8117450199120411656248) (lf 14161207443)) (node (lf 1089973376620322962) (lf 1080958476085477420) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 136354475983000) (lf 1004413776705437704) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615675) (lf 1044950569250971730) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780629) (lf 819734302119346192) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628740264) (lf 119858847760436) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1843423) (lf 882786897200971796) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 666609716033650700) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 909808493555843092) (lf 10134560903)) (node (lf 10805813401) (lf 119856968712216) (lf 10805813401) (lf 10805813401)) (node (lf 58829979623499) (lf 131956025983066) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943787) (lf 97862910869554) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3342697) (lf 882798990016872490) (lf 702640716170477700)) (node (lf 128655344099466) (lf 1116978477548535836) (lf 128655344099466) (lf 128655344099466)) (node (lf 63227757748243) (lf 8855446079352376918102) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104664576181) (lf 1044942878508122180) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840616371454885892) (lf 6641512492847125954576) (lf 909834881834975292) (lf 83418980840616371454885892)) (node (lf 12416622771) (lf 131952938975276) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139083) (lf 860278797688422412) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558109) (lf 6789032397843495747592) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550627475) (lf 138548129792016) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 1008905279020630068) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876645) (lf 1044916484390510612) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 9002776796880513089548) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 7748515293456293724172) (lf 90119)) (node (lf 86322065875085) (lf 8265105194513416765456) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 12482871354) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 990896932522786854) (lf 1892455) (lf 1892455))) (node (node (lf 11342520455) (lf 3408207) (lf 9002956945263654748180) (lf 11342520455)) (node (lf 88859811120685952419553314) (lf 8265105198911463276568) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535388921869) (lf 138546787287116) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 909832140437930040) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973577) (lf 3539325) (lf 9003056036550084984874) (lf 1140973577)) (node (lf 7583686697) (lf 102265856147496) (lf 7583686697) (lf 7583686697)) (node (lf 64327672045637) (lf 122609103093823) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 1098987168514957382) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659603) (lf 6641584550441164013584) (lf 990899676335702084) (lf 5838659603)) (node (lf 101717107957911) (lf 12080021550) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767885) (lf 909804096918732812) (lf 53332555767885) (lf 53332555767885)) (node (lf 115457138689183988937637950) (lf 8560054936911655288840) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3244331) (lf 6272640663966070390804) (lf 1089541)) (node (lf 778273) (lf 8043483061248158040088) (lf 778273) (lf 778273)) (node (lf 56630687948871) (lf 9298167921729048674362) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 891817740988891178) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3424599) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 57728185999399) (lf 6641602571436743295004) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 1008919572671791182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332403) (lf 107758515421244) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 13087604776) (lf 9003056040948131495986) (lf 1204243)) (node (lf 100617462112403) (lf 927833887852838952) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577650887) (lf 1004400582565707784) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 122609640030288) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143619751945) (lf 8855211853688846254096) (lf 1044956066809086032) (lf 18143619751945)) (node (lf 66524279119897) (lf 1008923970718318638) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218653) (lf 1004393986301149204) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 9002893888271801679880) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1613957) (lf 3391797) (lf 801722101559345172) (lf 1613957)) (node (lf 1564823) (lf 7896017195049270280216) (lf 1564823) (lf 1564823)) (node (lf 1908935) (lf 14362001492) (lf 1908935) (lf 1908935)) (node (lf 16175145129) (lf 860288695843356722) (lf 16175145129) (lf 16175145129))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 945847186716491814) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 113260167282716) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192781) (lf 1117010363385823316) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727597867061) (lf 891820491177246788) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 15033172003) (lf 909828285167910968) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 100067101294636) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278171) (lf 1004418174752014344) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 1099000918718709842) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805780617) (lf 9297978747454954586128) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 138550545711156) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 909832138022010900) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 6272640659568023879692) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 1044916484390223892) (lf 13355835527)) (node (lf 15100813457) (lf 138548666662936) (lf 15100813457) (lf 15100813457)) (node (lf 58829979607051) (lf 136354475212896) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175161517) (lf 990896933328093234) (lf 16175161517) (lf 16175161517))) (node (node (lf 774704907479523460) (lf 3178869) (lf 990885382684377130) (lf 774704907479523460)) (node (lf 33538124898317) (lf 1008892084881096732) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 8855446081551400173658) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136355885498548) (lf 1098986069003329604) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 99516339626131) (lf 684626313834856464) (lf 1044942872669356092) (lf 99516339626131)) (node (lf 16443154611) (lf 94563637755948) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029675210) (lf 1004396184787566604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 6789068426640514777096) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 981863889644388368) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 8265123228703135580212) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 9002812825677532119052) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 909804095912099852) (lf 77978150488493595035746308)) (node (lf 121506840682645) (lf 8265123208911926280208) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 123157785346106) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1098983323579875366) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001391241) (lf 3211601) (lf 6567806593440074252326) (lf 92919001391241)) (node (lf 127005875314855) (lf 8265123213309972791320) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132727140421) (lf 1117010363385823308) (lf 51132727140421) (lf 51132727140421)) (node (lf 8657969257) (lf 101161445752888) (lf 8657969257) (lf 8657969257))) (node (node (lf 5435957261) (lf 3441023) (lf 97861904072754) (lf 5435957261)) (node (lf 7583670289) (lf 11274911784) (lf 7583670289) (lf 7583670289)) (node (lf 12544200348022960848916) (lf 120959097626716) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528440393785) (lf 945866978798223434) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282175639) (lf 7600815242275805528080) (lf 8560235113882099269700) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 1135009369000722478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555702301) (lf 945860934504169484) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105567) (lf 7231952413996934955016) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 7748380189865518874644) (lf 1409392645)) (node (lf 778263) (lf 756688305919426584) (lf 778263) (lf 778263)) (node (lf 12027736546106338197510) (lf 14362001484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 1004413778987139114) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3391835) (lf 91264834306086) (lf 11476787339)) (node (lf 7046766601) (lf 837755296490569756) (lf 7046766601) (lf 7046766601)) (node (lf 113813078204559) (lf 8265105228598277226574) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 111057050353724) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 13087637548) (lf 101160438956088) (lf 5570207763)) (node (lf 133602810945683) (lf 8265105207707556298792) (lf 133602810945683) (lf 133602810945683)) (node (lf 16711950551) (lf 122604673794056) (lf 16711950551) (lf 16711950551)) (node (lf 16712114409) (lf 127550328922192) (lf 16712114409) (lf 16712114409))) (node (node (lf 84626873552489231146975240) (lf 98965710602256) (lf 9003002015344788996178) (lf 84626873552489231146975240)) (node (lf 136901614297269) (lf 102266661453876) (lf 136901614297269) (lf 136901614297269)) (node (lf 1135030266232520860) (lf 1004400583371014164) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 9002956938666584981512) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 828743699323617300) (lf 2617319431)) (node (lf 8191210140627507527822) (lf 100065759117336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613961) (lf 16643981396) (lf 1613961) (lf 1613961)) (node (lf 7449960523) (lf 882810542271004722) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321394720907) (lf 3195235) (lf 9002956955159259398182) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 131951865233436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771788) (lf 1080987063388209236) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 68727329169461) (lf 909834883244310596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190542357) (lf 16107044931) (lf 945857082321141816) (lf 46731190542357)) (node (lf 33538930286613) (lf 8264979109117012951084) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 1044909887320743944) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315739) (lf 1098999268176199772) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 9664299024) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949019) (lf 981883680853688372) (lf 67623924949019) (lf 67623924949019)) (node (lf 12986944728738600452128) (lf 122605479264276) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 747674509326467084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7748515297854340235284) (lf 7305658333200028598407)) (node (lf 417827) (lf 981868287690899480) (lf 417827) (lf 417827)) (node (lf 99740291233316286277107722) (lf 138555109113976) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573144236) (lf 1044957721042681906) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 5301723147) (lf 3252619) (lf 8117450191423830261802) (lf 5301723147)) (node (lf 1417387) (lf 9150548916650155622428) (lf 1417387) (lf 1417387)) (node (lf 133605361344659) (lf 9150666047623862812768) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147495) (lf 1004413780866187334) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 6346382602065745772560) (lf 990902974870536252) (lf 99516339626117)) (node (lf 134702591025301) (lf 1080958476085723180) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 860288693293219852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 8117233999950018412552) (lf 16980599029) (lf 16980599029))) (node (node (lf 33537051025421) (lf 927820693713305616) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 102266795671606) (lf 68723570860061) (lf 68723570860061)) (node (lf 876579) (lf 860288695038050342) (lf 876579) (lf 876579)) (node (lf 3457297) (lf 828739302619283468) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 990868890010124300) (lf 1597573)) (node (lf 8117288054694580748428) (lf 9150593946049359642640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412128261) (lf 963872580610654266) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 1004400584847409194) (lf 16040927463) (lf 16040927463))) (node (node (lf 6198790635083801870468) (lf 3195219) (lf 8117333095634495160358) (lf 6198790635083801870468)) (node (lf 126455112851590) (lf 9298167903037351002136) (lf 126455112851590) (lf 126455112851590)) (node (lf 12249052440094493458500) (lf 1135026961187029068) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 17248952553) (lf 990896933730746424) (lf 17248952553) (lf 17248952553))) (node (node (lf 79724190736521) (lf 9663963152) (lf 9002893911361545863218) (lf 79724190736521)) (node (lf 1369155862459121680) (lf 119858042454056) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 65426781003847) (lf 630578720997998600) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621024313) (lf 1004423676739420234) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282159239) (lf 774698303832293392) (lf 9003056050843736145988) (lf 12282159239)) (node (lf 31339772813353) (lf 14362001454) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718556701) (lf 1004423672578670604) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 9002839845076273135624) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 765693304540315668) (lf 10000343173)) (node (lf 1319055) (lf 774702704428941336) (lf 1319055) (lf 1319055)) (node (lf 13893165191) (lf 16643981388) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757368004648) (lf 990896932791222314) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624500363) (lf 3539291) (lf 1098969576328626214) (lf 13624500363)) (node (lf 15637749927) (lf 810733699934355484) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770998050958) (lf 8265123242996786741326) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 122609640030268) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 13087703092) (lf 1098979471933276216) (lf 10134659219)) (node (lf 837769598330101906) (lf 8265123222106065813544) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 2040033) (lf 891817738707189768) (lf 2040033) (lf 2040033)) (node (lf 141303956185273) (lf 134155384815696) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345598984) (lf 8043591143241168617488) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101716973658265) (lf 12080218164) (lf 101716973658265) (lf 101716973658265)) (node (lf 794719) (lf 1004403881905946644) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 6789068428839538032652) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 7748461254658811691028) (lf 2617434119)) (node (lf 6509830173) (lf 10201169944) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 131955757547606) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 1004411580500721714) (lf 2056427) (lf 2056427))) (node (node (lf 95117487743109) (lf 3178857) (lf 7231952432688632627242) (lf 95117487743109)) (node (lf 129205167022219) (lf 85767544733724) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618231379) (lf 8265123247394833252438) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 945863680263340100) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83417800140907063963435012) (lf 5637767203) (lf 8117513249515194957880) (lf 83417800140907063963435012)) (node (lf 11363464596172608782356) (lf 11543412780) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 104576584825608357357895706) (lf 1099000913752653832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1099005860212703327) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 119856431841296) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 927840484922605620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 990896931314827284) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 7231889365801174908940) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 909808493958610964) (lf 22541666230281)) (node (lf 12148121733) (lf 8043708241229526974488) (lf 12148121733) (lf 12148121733)) (node (lf 129206509461643) (lf 1008919572671742028) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 1099000916571226162) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3449251) (lf 8117477213021594533930) (lf 9731956871)) (node (lf 3154468879) (lf 9298167905236374257692) (lf 3154468879) (lf 3154468879)) (node (lf 1089990970752647314) (lf 122605479125012) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 945864779774967878) (lf 16712130803) (lf 16712130803))) (node (node (lf 810731505810817156) (lf 6862891436130552741904) (lf 990907372917112892) (lf 810731505810817156)) (node (lf 31339772796967) (lf 8855364991469339918380) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 122604942229516) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050845) (lf 747672308961034248) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237020685) (lf 8855364976076177129488) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 119858981978166) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 882810541465698342) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 9002839847275296391180) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 1098955282677465100) (lf 155653)) (node (lf 85837127663781805736280084) (lf 1116971880478834704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 927841584434233398) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 105014501179430) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740061028098951421956) (lf 3293515) (lf 1098959680724140052) (lf 9740061028098951421956)) (node (lf 12081004676) (lf 1080947480969510936) (lf 12081004676) (lf 12081004676)) (node (lf 8634058124478159274122) (lf 119852807913548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1004410481391730744) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 3391869) (lf 1044928579018293290) (lf 1187857)) (node (lf 3154485265) (lf 98967321215016) (lf 3154485265) (lf 3154485265)) (node (lf 64327135158341) (lf 122608700391487) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 1044943972181205062) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 8264843985735028801552) (lf 8117477227315245695044) (lf 1677910023)) (node (lf 93696104730989123407757334) (lf 8855446056262632734764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 891789698409218060) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056863) (lf 7453250292487068925960) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597579) (lf 3326247) (lf 8560280119092047478796) (lf 1597579)) (node (lf 270363) (lf 85772107743256) (lf 270363) (lf 270363)) (node (lf 97926681115943859833552900) (lf 1008908577555513402) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 882810541734133802) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 3424597) (lf 828753594928267302) (lf 5033287691)) (node (lf 2751782921) (lf 756690504942682140) (lf 2751782921) (lf 2751782921)) (node (lf 61028331806791) (lf 1135043453861691468) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679219) (lf 1098979471933562936) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 13087473688) (lf 1098976173398556722) (lf 87970662170764)) (node (lf 92487031301390908245950482) (lf 927833887450169384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134471) (lf 1004393985495842824) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 1098989367538212938) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13745439023113) (lf 7600833256674315042832) (lf 1098989367538090058) (lf 13745439023113)) (node (lf 66524279136281) (lf 16912449582) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218715) (lf 1098955282677751820) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 1098953083654209544) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 8560054943508725055508) (lf 13221601413)) (node (lf 1564827) (lf 98966247473176) (lf 1564827) (lf 1564827)) (node (lf 1630405) (lf 131955220676686) (lf 1630405) (lf 1630405)) (node (lf 15638257833) (lf 1098983323848310826) (lf 15638257833) (lf 15638257833))) (node (node (lf 42333143965709) (lf 3408225) (lf 9002893904764476096550) (lf 42333143965709)) (node (lf 15637749897) (lf 102265050841116) (lf 15637749897) (lf 15637749897)) (node (lf 62128917192783) (lf 981902372551442516) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306159701) (lf 127558314950716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013756563) (lf 1597524) (lf 8560172056890246201400) (lf 12013756563)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 74773166686216) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 1044957723190165586) (lf 8255266907) (lf 8255266907))) (node (node (lf 101715094446217) (lf 819734302656217104) (lf 101715094446217) (lf 101715094446217)) (node (lf 1116994424628740248) (lf 123157382692916) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827035) (lf 1004410478975811604) (lf 1827035) (lf 1827035)) (node (lf 1157563659344281824) (lf 7748299120674179547148) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 81369229656084) (lf 11208302727)) (node (lf 10805813393) (lf 123155503644696) (lf 10805813393) (lf 10805813393)) (node (lf 50032947060747) (lf 136354072559706) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846250187) (lf 122607492530226) (lf 16846250187) (lf 16846250187))) (node (node (lf 774698310208405636) (lf 3285391) (lf 891806189405831210) (lf 774698310208405636)) (node (lf 1417261) (lf 1134992876326453276) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222141603906) (lf 9150593984532266614870) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028021) (lf 1044942872669577284) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 83418980840616371656237060) (lf 6715299469142098378768) (lf 107757508788284) (lf 83418980840616371656237060)) (node (lf 101716973740181) (lf 136350985551916) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 1004393985764278284) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 630578718649188360) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 927820693310636048) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998013082) (lf 1080962874132299828) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942181) (lf 1044957719029415956) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 6789203536828359393292) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 8117450174931155845132) (lf 155655)) (node (lf 121506572230805) (lf 8855401004873196158992) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 113262180548666) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1004423674323501094) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907717) (lf 3457359) (lf 8560280123490093989908) (lf 9731907717)) (node (lf 88859811084653856798556166) (lf 8855401009271242670104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 981902372551442508) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 1004413779926663224) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143082815497) (lf 3359103) (lf 828760191998033970) (lf 18143082815497)) (node (lf 7583686673) (lf 837761894768394280) (lf 7583686673) (lf 7583686673)) (node (lf 51132995510293) (lf 111063492976714) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 1099000917913403462) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 6862945479326081286160) (lf 1044942872669454404) (lf 5838921751)) (node (lf 135801968418983) (lf 837769590141796398) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 1004413776973873164) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 9002776794681489833992) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3309867) (lf 747678906030800916) (lf 872488965)) (node (lf 221207) (lf 8264843990133075312664) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 9298276008120105762874) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 1004411579963850794) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3490135) (lf 882796790993616934) (lf 10403029131)) (node (lf 57727112241161) (lf 94568469331996) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 1080977167783460942) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 122608700391484) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 92364614205475) (lf 882806686598266936) (lf 1543675923)) (node (lf 133602945179827) (lf 7896134297435675148328) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430036119) (lf 860288693024784392) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 120959097602128) (lf 16712130745) (lf 16712130745))) (node (node (lf 31338296188949) (lf 9150359758868735950864) (lf 1098999263142838352) (lf 31338296188949)) (node (lf 66524279021593) (lf 1008926169741606958) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553499295962) (lf 860280997248581652) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105473) (lf 990866690986868744) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3424565) (lf 801722102901522452) (lf 1105927)) (node (lf 1826967) (lf 8043591147639215128600) (lf 1826967) (lf 1826967)) (node (lf 1630345) (lf 14630469716) (lf 1630345) (lf 1630345)) (node (lf 16712016041) (lf 1004403883919212594) (lf 16712016041) (lf 16712016041))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 990883183661285414) (lf 81000833945388945089052676)) (node (lf 32438747488267) (lf 10469670940) (lf 32438747488267) (lf 32438747488267)) (node (lf 53331750395921) (lf 1135024762163740756) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528306045013) (lf 891820484734795844) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1220629) (lf 15033172035) (lf 7748542339243313807416) (lf 1220629)) (node (lf 33538661834773) (lf 7896026213243641315372) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626206978123) (lf 990896930509520904) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 1044956072647655516) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416393353) (lf 102264245534736) (lf 12416393353) (lf 12416393353)) (node (lf 33539064487979) (lf 927840484519936052) (lf 33539064487979) (lf 33539064487979)) (node (lf 70925010313297) (lf 909808494965243924) (lf 70925010313297) (lf 70925010313297)) (node (lf 3219847) (lf 6789149493632830849036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 1098959680723976212) (lf 11208417415)) (node (lf 1008894837687255184) (lf 927825091357147160) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 99740291233317385855918146) (lf 138553498501216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980467885) (lf 990889780932476978) (lf 16980467885) (lf 16980467885))) (node (node (lf 1171471) (lf 3195253) (lf 1044928579018129450) (lf 1171471)) (node (lf 4094009357) (lf 1134992876326518812) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020456222074355730) (lf 9150593986731289870426) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908754100) (lf 1099000917779185732) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 86321931657349) (lf 9150269686876188377104) (lf 1098986069003108412) (lf 86321931657349)) (node (lf 134702322573461) (lf 963864884029259820) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191345281055680184474) (lf 860285394758287372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227422780) (lf 666607515668217864) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1286173) (lf 1008885487811264528) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 9298140896832749518900) (lf 68723570860085) (lf 68723570860085)) (node (lf 843843) (lf 860280998456541222) (lf 843843) (lf 843843)) (node (lf 3260685) (lf 828739301277106188) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 8117477196528920117260) (lf 1106053)) (node (lf 121506840682637) (lf 8855419019271705673744) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 131953878499386) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 1098969576328912934) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268844169) (lf 3244369) (lf 765703200144965670) (lf 10268844169)) (node (lf 127005875298439) (lf 8855419023669752184856) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388872717) (lf 1135024762163740748) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161873) (lf 122607895183416) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214731785) (lf 3506559) (lf 990889780730888242) (lf 2214731785)) (node (lf 7583637521) (lf 113260972589096) (lf 7583637521) (lf 7583637521)) (node (lf 12544308438262509879316) (lf 127558314950719) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440295481) (lf 1004418179181199434) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429659287) (lf 8264898028930557345808) (lf 9002956971651933814852) (lf 14429659287)) (node (lf 9076653869361651826838) (lf 622638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 945832893937762316) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 828737103596027912) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 9002758786880050085908) (lf 4630618117)) (node (lf 86441664369572614215221262) (lf 6641602569237720039448) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 14630469708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044900) (lf 105014769614890) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3440987) (lf 945847186716327974) (lf 13624270987)) (node (lf 57728185999369) (lf 10469359644) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 8855401038958056620110) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 122609103093820) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570224147) (lf 927848737165393964) (lf 945857082320977976) (lf 5570224147)) (node (lf 102816619585683) (lf 8855401018067335692328) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101255833) (lf 882810539452432392) (lf 15101255833) (lf 15101255833)) (node (lf 136905641238713) (lf 127558314950736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330320810210796666888) (lf 810727102864588816) (lf 9003056058540317540434) (lf 10330320810210796666888)) (node (lf 101717107875993) (lf 837768491838160948) (lf 101717107875993) (lf 101717107875993)) (node (lf 138553297944732) (lf 828743699524943892) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 9003001974662858768392) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 7231952420594004721684) (lf 4764803079)) (node (lf 1318945) (lf 819738700702728216) (lf 1318945) (lf 1318945)) (node (lf 15637979273) (lf 16912449620) (lf 15637979273) (lf 15637979273)) (node (lf 7449960491) (lf 882803389875388466) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743115) (lf 3228003) (lf 8560090984400371990570) (lf 95117487743115)) (node (lf 90068884532266470469812234) (lf 136349911810076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396644407632502292496) (lf 1117015860944044116) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 112434676557187077582389332) (lf 1004413780731969604) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29138736029701) (lf 16107724912) (lf 990893079265935416) (lf 29138736029701)) (node (lf 64325524332597) (lf 9150422824656682041388) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626072629275) (lf 1044957718224109576) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846315707) (lf 1098999263142862940) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 113259361976336) (lf 6107144219) (lf 6107144219)) (node (lf 67623924883483) (lf 1008905279020564532) (lf 67623924883483) (lf 67623924883483)) (node (lf 12987084341976450695200) (lf 945860935041040404) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 6567806579146423091212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3227975) (lf 8117450179329202356244) (lf 1122313)) (node (lf 12148121769) (lf 1134990677303197720) (lf 12148121769) (lf 12148121769)) (node (lf 99740291233317385788735498) (lf 113255335444556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16108044460) (lf 1098976173398417458) (lf 16108044460) (lf 16108044460))) (node (node (lf 5301723143) (lf 3375481) (lf 8560172049193664806954) (lf 5301723143)) (node (lf 11611234445) (lf 8265123215508996046876) (lf 11611234445) (lf 11611234445)) (node (lf 1089990970954113218) (lf 9298276029010826690656) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 108858027147334) (lf 8121147479) (lf 8121147479))) (node (node (lf 6641530511650192507012) (lf 702640709794234384) (lf 120952453726268) (lf 6641530511650192507012)) (node (lf 16443154581) (lf 1116987273641558060) (lf 16443154581) (lf 16443154581)) (node (lf 1810525) (lf 1004403881369075724) (lf 1810525) (lf 1810525)) (node (lf 16980599005) (lf 9002677715489687502856) (lf 16980599005) (lf 16980599005))) (node (node (lf 33537319477261) (lf 7896134284241535614992) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 12214435894) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 1004403883113906214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 7748461250260765179916) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1044912086343876620) (lf 1138823)) (node (lf 990879889489084564) (lf 9298167898639304491024) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940565911115702338) (lf 1116994970222952506) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577798375) (lf 860288695306485802) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3227987) (lf 8560054953404329705510) (lf 1138699)) (node (lf 1035927981128999046) (lf 9150666008041444212760) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12249052440094493458444) (lf 1080987063388209228) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140753663541480) (lf 1004423675531460664) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 88520417976457) (lf 9664225296) (lf 9002902918560800620594) (lf 88520417976457)) (node (lf 1466419) (lf 123156577386536) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1004379691844468744) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515448) (lf 1044946177043005514) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 6641602564839673528336) (lf 990900775847329862) (lf 14429642887)) (node (lf 31339772813337) (lf 14630469678) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718491165) (lf 1044940126306500620) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056383) (lf 882780298319200264) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1122437) (lf 3244337) (lf 7231889370199221420052) (lf 1122437)) (node (lf 1564833) (lf 8043555118842196099096) (lf 1564833) (lf 1564833)) (node (lf 15503909063) (lf 16912449612) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044840) (lf 990885382885965866) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 7305793449980110340134) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 810733700471226396) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998018190) (lf 8855446074954330406990) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 120959097602108) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 13087719478) (lf 7453367412465659838520) (lf 10403094675)) (node (lf 1089973376620331187) (lf 819749693805674540) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1843353) (lf 891787499385962504) (lf 1843353) (lf 1843353)) (node (lf 16712016057) (lf 990907373118521426) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428900450345582600) (lf 8264952072126085890064) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136901614280873) (lf 113261777895476) (lf 136901614280873) (lf 136901614280873)) (node (lf 778331) (lf 105013293056020) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 666609714691473420) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 8560117993903508357140) (lf 4764917767)) (node (lf 2214797329) (lf 113259898847256) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 136353804124246) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925323) (lf 909832140035276850) (lf 1925323) (lf 1925323))) (node (node (lf 95118293082253) (lf 3211625) (lf 7453313361573549899818) (lf 95118293082253)) (node (lf 102266125508746) (lf 963856087936237596) (lf 102266125508746) (lf 102266125508746)) (node (lf 63227757764691) (lf 8855419057754612645974) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434676557187076642734132) (lf 1004418178778546244) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980732527781374738436) (lf 123158389325908) (lf 9002956965054864048184) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 117659287601196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825607806998102042) (lf 860268902083624972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 1099005867393450088) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 123154966773776) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 8265069185507607035956) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 990873288258060308) (lf 15101304993) (lf 15101304993)) (node (lf 3211529) (lf 7305676342096147333132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9739988966106397196292) (lf 3162443) (lf 7748542319452104507412) (lf 9739988966106397196292)) (node (lf 98967590600836) (lf 9298086838244058185752) (lf 98967590600836) (lf 98967590600836)) (node (lf 1053962173398212802) (lf 1080977167783411788) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 105015708975160) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3506553) (lf 8560199070791429079082) (lf 13892722831)) (node (lf 7449468971) (lf 94569274638376) (lf 7449468971) (lf 7449468971)) (node (lf 8929206034056095482002) (lf 122606687084582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 1004418178912763974) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733704834072708) (lf 85771570872336) (lf 1044956066809086012) (lf 810733704834072708)) (node (lf 65424767508519) (lf 1008900880974118956) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555816989) (lf 882810539720867852) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549853) (lf 6567806576947399835656) (lf 16980549853) (lf 16980549853))) (node (node (lf 51131384569877) (lf 963849490866536464) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 123157516910646) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 882796792805621798) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 882782497342455820) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 7453367388276404027404) (lf 286725)) (node (lf 85837127663781805736280076) (lf 1134986279256752144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 1008906378532257846) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 122606687223846) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907719) (lf 3391821) (lf 8117513229723985657876) (lf 9731907719)) (node (lf 1368103) (lf 1134990677303263256) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 123151745450060) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 891817741928415288) (lf 16175194343) (lf 16175194343))) (node (node (lf 9346855575561) (lf 3416479) (lf 1098971775352045610) (lf 9346855575561)) (node (lf 7583686701) (lf 810740297540993064) (lf 7583686701) (lf 7583686701)) (node (lf 46734814781461) (lf 107764958093380) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 1044957722384859206) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 8855139796094808195088) (lf 9002920942854914785348) (lf 3691192343)) (node (lf 93696104730988573316399126) (lf 9298167914032467279916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398229021) (lf 1004411577950584844) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007735) (lf 765686708812726280) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597587) (lf 3162411) (lf 9003001976861882023948) (lf 1597587)) (node (lf 270359) (lf 702645109854011416) (lf 270359) (lf 270359)) (node (lf 13222035588) (lf 8265105217603160948794) (lf 13222035588) (lf 13222035588)) (node (lf 16577781959) (lf 882798991828877354) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033385995) (lf 3359063) (lf 7231952430489609371686) (lf 5033385995)) (node (lf 7046766631) (lf 8264898035527627112476) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 963883575726997582) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896947) (lf 1099000916973879352) (lf 7986896947) (lf 7986896947))) (node (node (lf 87970662170760) (lf 756690501989851164) (lf 9002956961756329164850) (lf 87970662170760)) (node (lf 92487031319405306755432466) (lf 1008898681950797864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16577650899) (lf 860280996443275272) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 1099000918181838922) (lf 16712130805) (lf 16712130805))) (node (node (lf 31337759301653) (lf 774698306382430224) (lf 9002956974950468698186) (lf 31337759301653)) (node (lf 31339638497305) (lf 1008919572671741998) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890977949) (lf 1099000914021089292) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 7748515291257270468616) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1220741) (lf 3309875) (lf 9002776801278559600660) (lf 1220741)) (node (lf 1826971) (lf 810731500911099928) (lf 1826971) (lf 1826971)) (node (lf 15637995717) (lf 136353267253326) (lf 15637995717) (lf 15637995717)) (node (lf 16712081641) (lf 1098971775352168490) (lf 16712081641) (lf 16712081641))) (node (node (lf 42334217707533) (lf 3440993) (lf 891803991053746214) (lf 42334217707533)) (node (lf 1044936279962468488) (lf 9297996768450533867548) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412305) (lf 1008923970718318676) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867109) (lf 134153237332028) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 14362894422) (lf 9002893914660080746552) (lf 14161240211)) (node (lf 33538930286643) (lf 810742496564248620) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 122604673957896) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266875) (lf 1098993770618060882) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268876937) (lf 8264961079325340647440) (lf 10268876937) (lf 10268876937)) (node (lf 1116994424628641944) (lf 131953475846196) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1827031) (lf 891817739512496148) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 8117234002149041668108) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 945837291111677972) (lf 13355786375)) (node (lf 15100813469) (lf 131951596797976) (lf 15100813469) (lf 15100813469)) (node (lf 58829979639883) (lf 138553095848026) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 945860937054306354) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907479523466) (lf 3457393) (lf 909820588183748650) (lf 774704907479523466)) (node (lf 4094009387) (lf 7896134290838605381660) (lf 4094009387) (lf 4094009387)) (node (lf 102157552558725185994768402) (lf 9298167937122211463254) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138555110105330) (lf 1044957722250641476) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 86321931657363) (lf 83572547584016) (lf 945863679390810172) (lf 86321931657363)) (node (lf 134702591025331) (lf 138550008840236) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855819) (lf 860280996711710732) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619420) (lf 8117197971152999383048) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627467) (lf 79170474967056) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1135006070466052148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827459) (lf 1098983322371915796) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 801717703512834060) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 8560172032700990390284) (lf 155659)) (node (lf 121506572230797) (lf 9150548910053085855760) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 12482936890) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1044940128051331110) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268778629) (lf 3490127) (lf 9003001981259928535060) (lf 10268778629)) (node (lf 88859811120682653817520134) (lf 9150548914451132366872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 1008923970718318668) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796814) (lf 101160438980664) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1140957193) (lf 3383707) (lf 828760193340211250) (lf 1140957193)) (node (lf 3020234769) (lf 7600896320263237877800) (lf 3020234769) (lf 3020234769)) (node (lf 64327672045589) (lf 122609640030271) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 111057050402890) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 92368640737296) (lf 1098986069003206724) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 12214255662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 76972189941772) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 9002812823478508863496) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 7231871355800711905300) (lf 1409359877)) (node (lf 778267) (lf 9297861658262689251352) (lf 778267) (lf 778267)) (node (lf 12027736550504854511682) (lf 13825065036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 909832139498405930) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3539287) (lf 891803990382575654) (lf 11476770955)) (node (lf 3825541129) (lf 774704903452196892) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644899552838074382) (lf 1117005965339295822) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 108864469516348) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 107213926809644) (lf 891813885987225656) (lf 1812111379)) (node (lf 102816485367955) (lf 8043708250025619996712) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 1004403881100640264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 120952655151184) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31337759285257) (lf 9664053264) (lf 1099005860212703312) (lf 31337759285257)) (node (lf 101717107974313) (lf 100067638165556) (lf 101717107974313) (lf 101717107974313)) (node (lf 123160135155868) (lf 1004396185324437524) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067577) (lf 1098953083654373384) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1006706695) (lf 3506485) (lf 8117369114535909539860) (lf 1006706695)) (node (lf 1564815) (lf 8264952076524132401176) (lf 1564815) (lf 1564815)) (node (lf 15637995657) (lf 15033172052) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465768) (lf 105015306321970) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 1044926379995037734) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 117658213859356) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843418129) (lf 1008926169741606996) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528305913909) (lf 1004411581708681284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29138736029715) (lf 15033983072) (lf 8117477220718175928376) (lf 29138736029715)) (node (lf 64325524299827) (lf 102266124582956) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398212635) (lf 1004423672310235144) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 1044956066809110620) (lf 16980599003) (lf 16980599003))) (node (node (lf 6789122479188201341064) (lf 837748701165731856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064422427) (lf 98961684267060) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555735073) (lf 1004413777510744084) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227907) (lf 747674507984289804) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 7453367392674450538516) (lf 13355901063)) (node (lf 319523) (lf 83568521478168) (lf 319523) (lf 319523)) (node (lf 99739700883462732043010058) (lf 136355548954736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980517037) (lf 1004423675128807474) (lf 16980517037) (lf 16980517037))) (node (node (lf 3154255887) (lf 3277173) (lf 1098971775351881770) (lf 3154255887)) (node (lf 1351112876580225036) (lf 8043744272225569259548) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 133605361377491) (lf 9298167939321234718810) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555110105268) (lf 909835989198389318) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 99516339658901) (lf 9297843639466133225488) (lf 990900775847247932) (lf 99516339658901)) (node (lf 12416622741) (lf 981879282807177260) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029675162) (lf 801717705861644300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050675216444) (lf 7231790284410349322248) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 33537051025429) (lf 1080943082922934288) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064438813) (lf 8855446060660679245876) (lf 33539064438813) (lf 33539064438813)) (node (lf 843811) (lf 860285396503117862) (lf 843811) (lf 843811)) (node (lf 3293453) (lf 7231952416195958210572) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 9002920912068589207564) (lf 1138821)) (node (lf 121506572181645) (lf 9298140877041540218896) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 136351925076026) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1099000915765919782) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342585993) (lf 3342673) (lf 7231889380094826070054) (lf 11342585993)) (node (lf 100066833784966) (lf 9150566928849641881624) (lf 100066833784966) (lf 100066833784966)) (node (lf 51132727140365) (lf 1008926169741606988) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132323209296) (lf 945860937456959544) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5435957257) (lf 3539327) (lf 1098976173398392882) (lf 5435957257)) (node (lf 1369119578441187344) (lf 11274977320) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 12544308438262509764628) (lf 127556167467103) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926621122665) (lf 990902981514461258) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 9150341744470226436112) (lf 8560280149878373056580) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 13825065006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 1004418175020449804) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056439) (lf 8117396129536604045320) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 6567806583544469602324) (lf 4630683653)) (node (lf 1319067) (lf 94568200896536) (lf 1319067) (lf 1319067)) (node (lf 14430101703) (lf 15033172044) (lf 14430101703) (lf 14430101703)) (node (lf 108807751488355205487820840) (lf 93464864358442) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3473755) (lf 990883183661121574) (lf 11476885643)) (node (lf 12416524455) (lf 85767007617052) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770998051014) (lf 9150548944137946316878) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 6375997500) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 1135014320024813612) (lf 990893079265771576) (lf 5570256915)) (node (lf 133603213631667) (lf 9150548923247225389096) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040023) (lf 882780300131205128) (lf 2040023) (lf 2040023)) (node (lf 16712114361) (lf 134153237332048) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345598996) (lf 7600869285471334072336) (lf 9003056064037875679324) (lf 10330428900450345598996)) (node (lf 136901614297257) (lf 7600896326860307644468) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553499295900) (lf 860288693830090772) (lf 138553499295900) (lf 138553499295900)) (node (lf 8657969249) (lf 9003056017858387312648) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617368583) (lf 3522871) (lf 7453313349478921994260) (lf 2617368583)) (node (lf 2214830105) (lf 102264782405656) (lf 2214830105) (lf 2214830105)) (node (lf 1908873) (lf 119861129461846) (lf 1908873) (lf 1908873)) (node (lf 7181262891) (lf 1004410480989077554) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049483) (lf 3309923) (lf 9002812842170206535722) (lf 95118293049483)) (node (lf 102815948431499) (lf 138548935098396) (lf 102815948431499) (lf 102815948431499)) (node (lf 12396716473473078771728) (lf 1117024657037197396) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 112434676557187077582389300) (lf 107758515519556) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801155093) (lf 16644595832) (lf 1044936275599687736) (lf 46732801155093)) (node (lf 64325255864341) (lf 11543347244) (lf 64325255864341) (lf 64325255864341)) (node (lf 104575551798932480008470554) (lf 1098983321566609416) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 1099000919389798492) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 9664364560) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 1080962874132234292) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471084095471648) (lf 945837291984273428) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 6789167508031340363788) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271623) (lf 3260743) (lf 8560172037099036901396) (lf 13745036271623)) (node (lf 11611218053) (lf 927825091759816728) (lf 11611218053) (lf 11611218053)) (node (lf 129207314800843) (lf 963883575726948428) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913350828) (lf 1098983324385181746) (lf 16913350828) (lf 16913350828))) (node (node (lf 5301985295) (lf 3408249) (lf 9002893906963499352106) (lf 5301985295)) (node (lf 1417357) (lf 9298140883638609985564) (lf 1417357) (lf 1417357)) (node (lf 981902380672499858) (lf 122604673818632) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 122608834707526) (lf 8121147447) (lf 8121147447))) (node (node (lf 702645114753925252) (lf 6641530507245635469328) (lf 127550328799292) (lf 702645114753925252)) (node (lf 1098979476296319124) (lf 1135001672419475500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817045) (lf 105012756185100) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050869) (lf 6272640657369000624136) (lf 17249050869) (lf 17249050869))) (node (node (lf 51129505521677) (lf 8043708236831480463376) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810925) (lf 12214501430) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925351) (lf 105014501015590) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 8117396131735627300876) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1098955282677628940) (lf 1204359)) (node (lf 990879889489084556) (lf 9150666003643397701648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953868503918561476612) (lf 8043708259921224646714) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257863) (lf 1004403883382341674) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3277139) (lf 9002776811174164250662) (lf 2885787659)) (node (lf 126456052375686) (lf 92369446043676) (lf 126456052375686) (lf 126456052375686)) (node (lf 12249052440094493409292) (lf 1117015860944044108) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1990771) (lf 1044940129259290680) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 13087408144) (lf 9002920932959310135346) (lf 720655664502898824)) (node (lf 32439284441139) (lf 131952670539816) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672326) (lf 860268901815189512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164280) (lf 1044946171204460618) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 6862963493724590800912) (lf 945866977925791818) (lf 14429905047)) (node (lf 66524279136309) (lf 15033172014) (lf 66524279136309) (lf 66524279136309)) (node (lf 105181121531399715726983244) (lf 1044912086343999500) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023663) (lf 909801896486076424) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 7453250299084138692628) (lf 13221568645)) (node (lf 1826977) (lf 8264916047727113371672) (lf 1826977) (lf 1826977)) (node (lf 14430036103) (lf 13825114190) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860028456) (lf 1004423674591936554) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1155085) (lf 3277149) (lf 7453367402570055188518) (lf 1155085)) (node (lf 128104447402121) (lf 8264952078723155656732) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 9150593980134220103758) (lf 53331750412365) (lf 53331750412365)) (node (lf 16309182643) (lf 120952655151164) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 13087752250) (lf 882806687403638840) (lf 12013707411)) (node (lf 1089971177462849682) (lf 11543101484) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16711950489) (lf 1004411577682149384) (lf 16711950489) (lf 16711950489)) (node (lf 9445854497302812360888) (lf 1004423677276291154) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893333) (lf 8855247882485865283600) (lf 10268893333) (lf 10268893333)) (node (lf 136901614182553) (lf 12080283700) (lf 136901614182553) (lf 136901614182553)) (node (lf 778327) (lf 122605479100436) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 7231790286609372577804) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 9002839851673342902292) (lf 4765048839)) (node (lf 6509830169) (lf 10201235480) (lf 6509830169) (lf 6509830169)) (node (lf 58829174317131) (lf 138552827412566) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925291) (lf 909824987639660594) (lf 1925291) (lf 1925291))) (node (node (lf 95118293049477) (lf 3228009) (lf 828755795293700138) (lf 95118293049477)) (node (lf 128655344107691) (lf 981870486714155036) (lf 128655344107691) (lf 128655344107691)) (node (lf 63228026216531) (lf 9150566962934502342742) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 990899676537126980) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840616371656237074) (lf 5756068777307456864272) (lf 8560280143281303289912) (lf 83418980840616371656237074)) (node (lf 11363716797751741530132) (lf 119858310889516) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439179) (lf 666609717040283660) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084829) (lf 5460866824533992112136) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550643867) (lf 131951059927056) (lf 12550643867) (lf 12550643867)) (node (lf 855786745484361882) (lf 8855364995867386429492) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 1004423673115541524) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227913) (lf 765688907835981836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061023700435124228) (lf 3195211) (lf 945837291111841812) (lf 9740061023700435124228)) (node (lf 12081004712) (lf 963853888913047576) (lf 12081004712) (lf 12081004712)) (node (lf 981897982089117834) (lf 1117005965339246668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 122607895019576) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3187075) (lf 9002920928561263624234) (lf 13892706443)) (node (lf 3154436111) (lf 837761893560336424) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 105014769737770) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 990900782491205702) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733705035423876) (lf 702640711807500304) (lf 1098999263142838332) (lf 810733705035423876)) (node (lf 65424633258023) (lf 1116987273641623596) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294605) (lf 882782499154460684) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609606975708) (lf 6789167505832317108232) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569869) (lf 981863889644453904) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 131953610063926) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1004410480183771174) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 76971183144972) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p33107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10248ff521387fa484a90ec4152439482e205920aa3d7100c8f551db8b52476a13ec04704f94b4620a91ba8ad717142b54485882a121223fc41508fd11f620a847c8973172425c44b78b9212da25ec5c909790e462028390872b10141ca4397880a0e5a27ac41709e90f9e20183e687c3100c1f043df88060f7a27ec41709f913de20b84f68a5f171c297438f880a0e3a1c9c4050725110e2098442890310542404483882a120a27dc41709f515ce2e285728adf17142b7456d8b8a15b22b8c5c50ae1177e2e185dea453104c914527f882e49fa900c40524014b3e02491e6a56f4adc09352cd836e4b2e463880191f62002964c03708454b1e9248422a58b2154456c8cd1159214e47d8852a58709a409352c1852e4afe00a8282a57b1b6495dc423257321b4478503582624a6a817d02f20691fe63fc88f0a56f01a414d52b58cd2180a959c1e902fd48a6038862b0885108e2048422a187132c91450338e9e16a43bf44f9882e13e2817d02f20661444861502f8a12141481752b1807a0a028c8c5092321464e288850923254abe0f480f904a54ab63da858f2542096c46782051027218c40952ab83ae1d2426d8558a55309a40e752a78ea20f822ecc5bb0bb14a9634386850c054a8e46388f991f623e2950c5bb04b6163c2ea529fa53e28c41d28b08a53f0eb41d18a52a53b24ac1d68924a367314462d84db18c53d7e8d9929d03fa07fc7af529d9ee607e47b351b39eda3d940fd8fa2a333423c8cc850723654a6e204803702c2492421144f98d7e13e2946d28d14d1434e93b8ad4a18b077406b8218a06b40d4869850721894a666f58f4b0a0e3bb227cc14909f14a5e94b8af90b162b8a94bc58f0b32327a94ac7bb242249f4301455783aa136c2ab5277a4ee2d92949c04305ee0a021f1c40307c54a4611b8241039d4a3e01e8065013520be430882ea51b2c841d08c00a51708fc12681cea513012c2135287828213ea942c5c70b86150a941c1e707c94a06032829ca4ff17142e384f4a4fb18a431287aa864b09cc192527b84c6073a93cc9e118de0c345d1527787de305a93ac417028213e2939c75107c548463dd9210a4e3105c27c526f850249b633686028fc7184402a863b01021f6647086a791821f8a30bc62105310dfe30b86a706fe17d414787d911b10f9620183e4a4d7100c3a883e4a4d31ebc365876aa4cf099406e8124a4cb0dac14252638c0e18ea930c271013e0b4220fc409083d497e138809f05a949763038422a4b70adc1c9829ea30b125c24a848b2309496608981171ec5495e8e99257175e0e945e45257a3a6291292ac04702e9494e20186b10d6a0f82928c27101520b52436c8c110d9493e02582828ff323043fc524d80860a12925c409093207ec8ff920f249321bc3fdc8610ff5491e02582809f633ec47da85051f51476631591d8a48b056410244bb8b8603f425d524386ea48ea920c495022227b291fd21f0f721eaa39dc4130b92171c221472b8e561cec3d5484381520b4a094c8ff1085048e094823b024548f61b7923b808e0a0a91cc30b135d48de07e8120a46b052427e438387fe0e0a3eec7dd10cd48ce0188420a42f104c2e492171c0d48c61c491d8a45f00a48ee8339072548b60218280a45702c423f522989a213144f24833921e20ca913c23d049e0482912c5bb0bae080c911c8c52443241c406521f8e9a1d2c30140eb8cc21a3a073c0e7002e03aa90ec0b10901486e0ea855aa43302c4241521780e2110a90ac65d0ce9232e46688caa4271d240eb83daa4231a143d542238d5e180c37e86ea8443088411b8222a41f0d44288920d8262058a905c61900be10d2904c26902411f7648087dca40f1d443d55205914e243c3fe52038f9221923e8c7d111de1b6a900c70b033e0e4a43ec87d11fe21928ffc609006e144421251fd8d361a643d551fb8a1204cc0b147f784b608d42ea8815121e230a397c8e50fed1c96392872f0f5547e60dd872123ef200c46688fca3eb0ffc0c386f7070a1c84428890f11e905fe3a7856e82f305fc00c8178a3e702bc07047398e521ce43d551f18db217ac31d51efa0da0dc482951eb8eb20f8209dc13d0276094a13ec36f056e09f28f4c61323d618ec40ed1e9103947361b691cca3db064c1d881ce904b172425d47d98fb2209243cc8c110f121c647f887c8f931f2443851eb800e0004309828c910b001c002834f110947a647f88daa3cf1044213482791fe209a8f2c87310fd227e3e8889e8013002400088dd8c2210ca3e6c7cd11b922161e686a5064d21ce3e68872905b1f54416481f9202207a3eac7d51109478e47f881c908b2114415c8f310554786309863aa3bf05040be47f391d21fca0cec199033a00a28eec19b032e00a20c7c191031e00a28edc74f03c215ba8ecc0710539475e42c890f120547568ea8c0107362c828eac39f07522c228e9d1d307560e7c52951d398020e7453451d1a3a2474c1f48b5f0aee2d828e9cc130aee30428e8cb5b07d2303a8e7cff7021e3e5a8e6c13f0d6a0cfa8e5c2390482087a8e4c6050e321b528e3d1c72392443c1a79158a3930d541a39124a38f444c899834b22f1471611d8243043d470e28584ff22b947062fc8337053d46fe4aa891f061a24e28dec13f005218041a0406d80d201b412951bb808a109a8dcc04102f9) (ReplayFast.packedGroup 6 0x311a64fd2f52732328c6618cbf0982327a661cca30996131463f4ca3a5ea330c6518cf2a73f4ae436a5383831a4e0a9cec369266d4e6e0579396a733330c97a939304ca4c529cbc65f05c1330e3dd930725ea30ec63584bf188d02ce17080b3015e0492651cca3097e330a9c9d3931436287c26589f0a72b077c9395393a72613342688ca2a72733cc2678c9e901f1ad4375410b831a1be411a8855070504260e983fd04b2042c1008109021e06ce40488010365042e407880b1002201c08581b2a6ff014c1474af9a6fe0812571cae315f2167464f4ae38b2a1644571539189564e3e44688c8a71b163412f93889f4b40140878fa4a71704fc19d5389a5aa4e1e957876a975303c40778ba8a5f31ec497c5385882e10542b653838df20e0a9c0c78d0f2215c41218824a6ff204442e490b83a61d0c4858206a6fb2004404537b8c0e1082406c59510194de61fe8859100e0f6c0c0831d072523463e688d0a6ef10849bac0cf26e71fc443753718c764dbe3e68866a6db01d4143862f058d4dae11091c5043e4dac090532f84ce4cba9b5c03b010e4d229b4c4570d394d9e05d82e080c300ec0308028a6cb10dc25b536380c2026a9b0d2af25a94d7e1218126a597096c0a992cb25414d760f583e2a6b7071c0bc5359807a0a129abc43b09794d560a98202a6a722cc46252f58f7a4bd29a8c7c3262d4d3e0d187e2a69b229c9a5c8c30bb10f760e983dca693076c0ee802887bb0fcc1ee53479166222a9a2c1df24d54d0e2ec92cba59606f29a0c2bb24854cfe38187aaa67b117499dc68309554ce635c87aaa66f011c142530d87e64c3299ac047039d4cce2ca87b10bad4cc60e983dd8e860f72997c7c30bbd4cb632f82dea65705b40b38028a65323544558522a64f176496581baa64b0e5492b5323812609a490493218492073a98fc74908ba156a98ed1dd07294c6e07b84aca6331d6c2b953178c961a7298ac09726054c4e06d80d500514c462db8570a61f1be40c68522a61b1d0c2ca87b125ad48260499208a617064c1c9530981f6049a485c76d1027204c48553078c96486a982c09702454c0e07e8126a603064c1ca52ff812a4b0a97ec06505354bee07e84bd0d3a113e2278126a5f34b5c2eb52f78c420a6a97ac2670b56177a96fd2df03694bce0f08570a5e314248c452ef84860482976c44d024d4bae0e98206a5d302c407452e7840e488c2eb52e58e9e15c2971c7c710c94b8601e8282a5bf48843ff52dd83aa1d0426d8558a5b7227c43552d9a5aa4b5e3b692af91de2312955c0ff04a54a764368816a51b20bc40c525d91a6230a030c06100c6094a92dc7d3102d492e11a88d6a4731a2425e5233803a026a917c609257948963a088c0a4371a2434e52178b2a4b52908c85d0f62165446592d4a41f21641ed51f582921afc1a04917802a007c0be4915a4b60a6a489c405245d1fde2dd87f686ff09bc1bf491184b64892487c0952411155e2de85568bab1ed42ea490d874a47d2483c5c5255d24162de92aa920300c492e474d8e9a484247fd29d12ad109e20a842691f74a7c94648f3862a48e2474c5c7242d23762049232919b00dc92548438cae210a460c5bd243522e620588dc90c700dc90742d584e20b52169c27105a511d620684748baf16ec2eb442f881610ba21ac40b08690e161ff8384851f09bc147428b84de0a2a146c26f051911c62068470870f0ffc1c3438187fe0e021ecc3fd07b10c06200830085a309c4168432784e60c9a210c40908411076204841c884b102421244e9881e13a2218c40b086110ce205843289cb103c27244ed881e13b2273c40f09cd156e2de855a89571704255481590c6205242fc86310bd215e43188569073218c41c480590c6201211ac8cd046920464668810911f23344474861919a22e2401c8cd1005004e43080129083218442047f190c21fc23f2c8610fc9212643088488fa723043e947ef91821fba450c8c11141239e47488e6911b23a444648a591f62292426c8fb109922ae47d88aa91df241c48248b3920e22ca443c907110d216e483885a9097241c4254831920e20c2469c90f11a5201e48788069163243c45848a7921e229a444c90f11112166487885890a3243c42848e591ca23ba45fc8e5117d1f5e47987d6917b23cc45e489591e62252440c8f3110120f6479883c8fd723cc3f548939202224a40dc8ff10351f1e47f87c6913323fc44c478b922e1e2a46cc9110f15235e48a878a91ab244c3c548d3921a1e2a2fac8d50be9234646985f4903723442fa481991b217d240bc8d70be908d640c8234902b206c11a4809902e08d2403c8150469076640381d88faf20240ec40138fae004a3e9c7d300251f3e3e780128f971f2c00947c78f8e004a406c25b0b76175c4628907101a074c10289050e861dac461890f10b20d441ed43d787fa0f5a1edc3fd07b50f761fe83dc8abb16f42ae45598b7a156228fc5bf0a3d14862df85208a4716fc29144af8b8212ba256c5c1095911be206846e88e71034239446d881a11b2275c40f09d54b562dd85d48ba316ec2e845d38b76174a959c5c525654b4e15c92b0a54f100c953417f8b8a05fa947c2b9251d46ee20891baa51310449445273880649ca943c417250d48c63159230a4a3195c928522b882a48aa91ac6bf2469486620a9218a3ff)) (q (ReplayFast.packedGroup 6 0x34d44ce829705324b04921940f252600742fb83711b82073c7298d7d04320b8c7408ea9035e07e471283cd144526769e98d351dd2092c11e82b71d024b4ca2c93f31c4a26741ba9454933b4fcc712824f047a4d6c14293ef1afa047c02382e9133a0d246e0545985e609d47548e2527de382e1a38e0aa5a74f4c69a92d3021e515e17b8d7ca7a70ae49e952d3849608f496993f31a6a38940878d7d25264d6c15b83751d0251567548dc128a7073c1739451835e28daa27c7a70f2a1a72a26c5f70ce1512e3e69262a8931b9ca23c5fd0ce13be6283850d1df23bfc3598e12a88b06249d39443a3ee06daa20c30d173150fe246854718694f6e9ed8b02a87b00540bd50358a2240d2a1dc055010150e66ab87191a5950de39b93eaa86b043c03f54339d3613fc74b4e0b8806382aa18c5f90dd94f9e0d193e6a85f043c3e387e7019550b600f817aa84721e4a118480a81f100c20282970532007ca07542b80aa06bc04054298806101419e833b0bf2007c14f53ef8806101477493ef1ca5509e05782e2a84b17dc305921d284712842195421813e033aa0fd409080a182c308829f00ca34eaa0ec5ad0abe14baa0dc8ad11ad50669388f46a82f195c2385415861a2e52a09c2b7247950462a38adea81f17e41a1540d913e21daa05c2b71d3d399e9388e66a8131014a03c62b00e20a7aa02c5f7003a0a7aa01c65d2431500600e80e2a7ef184421753e98abe48629ebc0a90cae11ca709c77d0dcd383e42a8df7900606da6f9c1c9078d37be2028b8f074a29026f6c6b30dcd36a620184051ac7052435f83429a471974338490f98de0e945ff45e38bc6100c4878d6300864fa46f68df305020b146918da906d237bc9fa8df69be7243c6b193e91bda4fdc6f985e308061e543d18e0f27ae36a41ba83691c261cfc6f78df70e320f3460b53d79ac6010c4878d230502243c6b193e91bda02649fc9401121e358c9f48ded27ee37cc2f184030f2a10143d18b4f16960e945b2873f06d64f5c6f75401921e358c9f48ded05ce37da9fec9e1060a2e8a9fcc40327f1348e0a6890f1ac64fa46f693f71be6092c201823d1a46073c0d793f994ae29041658a36a7d3100c9f44d639ac6243c2f1823d048a37dc9fc93fd06ea50029fec90f1ac637dc9fc823d048a4ff4a00cda9043207e455653fd9c26243c6b193f927ee37cc3ca87a3008e4ff4707873f27ff1c645b253fd921e358c9fc824f047a0a041628d23023e4fee08789a0a7f30bac9f98deca7ef178c1b18def1bee243c20193f31bda4fd617383cd169d4fce201932c921f178c13a92930bc609d49f993f51bee37cc6d48d63049e08f4122840503f2086454f8ab515820e841848a25121e25f29fad3f31b52358c2f18403047a09141b18df7043237bc0fc93f515894fce2f18df706d237bc1b78df304ea100c20293f327ee0bcc6f683cd17e60e840e38a56a7ef178c6fb83691bde09d42018b0b27eb0f341798deca7e7358c127823d1a46047c08782af131d37ee39f82b10e322c822f1c5e326b6358c01680351a46114c6fd53d7879a37da2f1c5e31b52100c2028df727ae0d641a68e131bde4fbe35a833ca7af4d6c6b18da91bee07e411e824504322ae29adc2f72499178e02382850bc6384c2028403271637bc1798ded1bee0d3c705c3cd1765381604f80d08bc7011c14282f71ac6178c9678dfb092a38122f1c047050a0bdc6b182f31bda027c2f182e501a2033c0f6810f26b6348a2f1c047050a0b942028403271637bc3f387e9104e1f346fb82f305ee37b46b183cd24be178c2f486511c16100c6054e0b808e0a1417b8d6327ae0a849f78e0b0efa1bbc338870f0d22192431b8e0ea7e30f3419353ef89324b3c6fd53ed842e46e29f5c77d0ddd4b169628384a7d302bc16e53e78e1e0f129f2c61100aa10d29f1c61124c54f862929274a7b305040bd4a51949e29342bd8a50a7af4f6420293d727b21014709923b1b522ebc9ea83511bdd4f5e9eb8baea7bf00fc8f353dd8d664a1a9edcb05074229129ecd3db080a4f642a083c0a7b34f6491d8da9049608f46f98283007a348c0e781af14894f6e9ec840517920f0c6f983a316094f669ea8def080a4f5c7098351069636a46f981c907814f5e9ea8def080a490c6d483491be61cdc1e153d58806101419d801905054f4e20293d180ca0a5a99cc3fd0e86234a278c4f10a5d1af635e9338a79f1d0c3b64207818a096410353cd8f864f2e13585dea67703dc99d53c98dea062429153878af61d043d8825b26660fe49c353c784c203c49c885d8a78b014c018808127871f7420f53c18dea06243da825f036e1ff440188a711fa148c39084290c5e11629dfc1eb0eb615ba9c4c7b127114ef607c80fb00514eee0e9874307b54ee63d8857b0bad4ede2bc845d097e46821c2c6f9031a0e129dac3fb05964cc29d9c1890dea14829d8c59d12154abe957877092170fcc48553af8bb24eac42b88cea75b4774014832b07254e861d293a0a7570e940c386f707094ea60cf852e945f15ec51753a78dea1c725a6c18703122d329d0c1872741051e0ed82188287051c0a18252a74b16442c9857915ed4e8e2c885930b162bb29d0c7b5264f097c9935399802a007407453578b4e177a679c1010d124d5a661c1df07c932be65784c7140932fe4f08ca3898e) (ReplayFast.packedGroup 6 0xe641258403047a10144ce80810fb61f944719263253e073c0b78b0b153e0c8406087c6933b0ad4018827308120e642018795080a1e8c0d181af074a23ec9318b0b0e7e236c19083750f8e027c6d6491b856a00c443788670fca1f3404083a524c51b166938403056234c41e68b0a88c34f4c16782752852118469482f31a4e382c6984461859e09d4a14940908c239641798e2b1c163aba230c2cf04ea50a415093d312f60b543628a23049e08f44ce82f7023e35b4230810f1235267616a8a2312f60a8416782750d8a09cc17b8461806234ec2108423133a11846c14d3b8c2200c4202886f10ce1f943e6943b24c6068c387925688c30154308803108121014230870f24ae1bac0d1869f0d6602046c987db09fe1f2440d843308be128469d446180aa18440188409080a4f8c3f188db034606bc3e48d5d086605ec250812b0046007c3e3829f08c217dc2408d889b070e643ca84050f461cfc6d192570e324d3a4cec0550c2200c4202899d24c618e4387871924ae068c04087db0fca1f244378433084212842608499091e3cdc69dc4050dd61bbc2fc85fd053e0074240877d1e2d267602a803111c21a9ca1a42d5859e25ec9e994091d9634d402a82b5133a09d416a942911c2394c3538d3b1afa00b4a1a4d3b85e23aa47058e24933b25ec9e98d35056a502476582cf14461014960899d1a761f8c01694569a770e64125823d080a1c6494f8ee9135b0dd40e7499d87321e5420287a3034606bc47d8dc11337490c39f46c5880a005413b8296859f25ec51193d328124b4c74f82a1056e0b3c7408ecb1a6a015416a88db11c204a435386c50056011c04081af1b811b167128e811a7600bc6e084dd1dd24e7472988851d510b56a048ecb0c220adc74082a1144618ec38c899c859f3a7c15b82a125a650242018405059e266c01889ad0d8a3a1c70e899f0c22015403f810501ca027400e802301620a7c74585f70bf2195c1a18e4b0cea1a4473e863905ce0f3446d882705a91b16a0493d3059e3a7c15b899b135a00c420482a125a6100c2028d3b1c5609c46f78081010a0134082810f053e360c2fc860b249a0394362802301623c241a18eef0e32396432b92630d4a23426f7c7950f4606bc6e384dd0e7e3c2438c8b6505ce3aba69dc4030f2a1e8c02a943b00fe06bc69d873f24ca13746d88dad27ea36f269dc1a3080a34ec6f0cb651aa30e945a54d3b860a37bc5d149ad8062502474f82b70542011c021899f135a043c6ae942b1b0526b603f808500aa06bc6e3499f9d0e35cc02a943493374b4c9e98d27080634b44cd8e9f133e499469493f51a61267e9e992d31a4e011c02182791a3e3464a1482e91a520d245a2499ba7a61e543d1873f28724b4c9e98d271a620b9c5b242cf8fca238c9e982cf005600c401b941f1a3e09f469684dd28720ac493144dd86ea0a12167c7e511c621bc96993d32812108c2108e9f05420adc16784dd1d0e184431c86910cf219d43be865d1d36123474544dd9d3e0adc15087e511c64b4c9e9824b047a137430893e30c721c3c4cd8375039e1a444d6899f1bde349c6d6830728a126b633c877d1b7a143475e499f880a0b9c5a583a527f1266e125823d080a266a26ece9f056e4b4c9e99409049608f42028e2b09ba1c3c362899b850a4cd492b46c59a76092c11e83751d5e514c6e344dda8123a7c150840524c618fc3058691053e005433c82850dca0dd477c8dc6859f1f9443784210846100c3ca87a30e7e0b3c36284dd1e121c6428585111dfe371c10b90d31d5d13763f2886f08461b1447187db0f92102430893e30c721c64a1c86911c8a015413884350a32378433a8657015217f440d87c709ba04aca0c46c591c610247518e871c3a18449f182710c721b1434888190ca219d2167c8e30812100c127823d023e26b47518d2d1d0e38746b9861127c609c4174810f0d8a267c4cd82cf103126b6127823d023e35442478de11e1234ec715871905d2043c4d64de18c224f8c31c87190d2248547914d519b06368c38c93e292f7288c771897b28aa39049e98d5100623a7c78e82a127a63a7c15b940b280a0a14a2c94091e06354402a879d0f2a101403f8081020a06bc07380e51bc2509400e8375053e1dfc7acc5f70ced3c769e994551c823a7c15b940b280a0a14a2c827128123c0c6a880550062102420287db0fca21bc21184211e3a0a7c00e80e9284a3d34285850d1eb20dd46f054259aa2092c11e82171bc2073c7a0c1af27f13c763e485f90c16509421984351e3a117c230851910361f1c26e812b24e23d02a2ccd51049e08f46ce811f05d24feaa02cd510496093c11e8047008637840e78d9d023e06bc174810f12c13a7e2028297002a0a024bdcee328aa390413894091e064f4c6a8805500621024127823d05ca0bdc7618d9d023e027c087897b00fe1f6c3ef87c70fd604ac06581ed03f23784023817d04ea263a4bdcd9d27a635440878ec3080608f412282a1055e503c74f8e7128260f346f0821903f225ea969c403080a0b7ca0282dc9447288c77186091eb24fbc9698e4128ab0bcc9f953ef880a0adc1b892c0a5a7288c77186091eb24f4c74f92d3285239c47058ec2a5a73a7c6a8824b080608f41b583751ce23b0c6f081cf079a06bc52b4a23a7a6092c201823d048a101430386051dd2))) (q (q (ReplayFast.packedGroup 6 0x13642ba8e9e9d5f1d3c2b54e9f8ad6151c2488c849d2f197c33a4e8b8e0e180a743c65d0901399e0d185429cbb16b40f085b69cb316b42db8e3983c215ca71ac61100aa10ca717c61326fd38ae40f87ca9c171c2c9d44def85ae079c1ef480f86da203a18cc28d063220f44104de7808205f46edc02301d137562af92869b97239419388631b7b0fcc36d4db7804603926d8c1390d5a13aa6d4c65d0ced36763be86ec98571cdc3754c298e6e1bba563cc29185615f45634d93864e212440c4d8984de028c02b80129b07151c2754d6787e6303a4cfc2a3133d1fd66ae87f51b05357620184051b111fd63fa8db09a33030415182f91b6e368a3fac4091aee36a406094550fea364c6b385051aba35cc1b193d505420b041618d191b3a014c480861305f221946d6d1e3051935de201840506d24e2a6aecd5d06ae51546b380c11aee36b415182f9171636de13a8b009b5b51546d18d6696831cfc38c90d28feb51543618da908061e543d1929305ee4d6c9ce834506c62d046d68e391c3a388401b851102661fd48fd8161035e349c162873f1c821c6493b47f582661a8c28887f50e5e226443584eb23fe1514a018e2f090e38d25a0c2f7018236f46db8e7d0a220b9c17c8b409b7b0bdc9498dcb1b7a0304125823d05f237540e78f411a61375636187950f460b1439f8ec30e322e8a6e5c2f71b45371e0d7929a9b6335f4a2a82f71c4a3aa46d1cd6d0181362635a836b0679360e0608da328aa0bdc7638e451adb0b9c4ce4d57803a039269dc0190046038a68fc3f31615288e1f98bf2935b1cf41e3499f85f20c5a4cec2f9167d211e03f88470519266e17c8e2492f7100c32f9426908f0c3431c482f8a8e11ca362c61100aa18e403f84c90865178e30884e28a3301fc3ec863889c71a5431c44a1860a2e82191c6110c710c868f2847085ab0c3452040c18bc6101406082bb0c2d0b3e3ee8422859b00c421187dd00fd030694485e3281210149e98a2312f60b3c17280c1059a0a8415b82751d0234b474394290812184402a8e4b04e60b543e484350a320c8c32885f70bfa206c14f86ad003e0c82191d4091d0e34b402a87c9086a14641398e810062102420284e31d0e1f2421984a1104e09cc20182e3133a120470e881b1d1602a492883230f8d138e04e801d00460a7c2fc87c702720c869388e9685ab00c43ed82f7133d0b3606082cf12f6288c9e99409080a0a5c14c92c1281e013400e801f0bee17e43058345059a34d46968d29247a4fbc68f8d57006e04c428886c503464a6a166c403080a0a642fb8297003a0b8c96083450c160134a0780c1059e0b945119409059a3b2c7408e531c4a102c91e93ef04e637047748ea902621a941e68461064e3b44a118846859b100c20282990bee0a5c00e82e30c1617e400f804d281e4b0406082cf05ca25ec511940900620b3416a84e30d8a266c2f886ad1a763a1c70e8db71d2e39f41e689ad10f61f24417886524be49442118d731d16143419092189a77100c20282990bee0a5c00e82e30c1617e400f804d28124fbc6f38f091c8a3b1c7a383cd135a21ec3e4882f10ca497c92884231b463c8c28692190abe3d4a4d6c4350a3249c24cdc2730812100c20282990bee0a5c00e82e325820d14305804d2812266c21188650f9204a440d899d27de379c7228ec702624fc24cec40305c63a1c70e84330cae12842408e8a933709cc2048403080a0a642fb8297003a0b8c30585f9003e0134a04899b1d0e38746db850d0a0e3a6c74b927109f6157c28c8e8b086a195c43c8816933709cc2048403080a0a642fb8297003a0b8c30585f9003e4fbc6f38e451d8e143428383cd1ea63d1c23084fb0abe3c8a362c2e509c609cc204840305c60d1420286a50d8a0f1c38792bd0a22142c2828dbd1bb6375427d855f1b9636b41e684608d8b1b0c1bb44e384e6102420182e3068a0dbc9218e871c3a3a8c73e86a5079a118474584810906128445c887b0f9221244328327084604e42858e970643157c74d42d584e600c4a0493d30812100c20282990bee0a5c00e82e30c160134172824b047a068c16a8e871c3a073c9218ea31cfa1a941e684611d16120425088b910f61f94159808085ab068ca04840525820d1414c8297003e0074026923d27de0b546e390351e110b5613980310812100c2fb82e30c160b546d68dbd1bce0f343528321027237542308dcb0902120c2af84a11bb622e428587650fa221da230c657251a4942190c40305c636b41398327108e21e43e98433015212842408dca85ab068c2fc81312536141c2888f470a7249c2166c031281210242018405053217dc14b801d05c6182c2fc801f009a503c0608a231cb2392c70c923d27de09c46d88e770a22108c43287c9086610d425085190902397432b80a910361f1c2718e6681830b3c4bd8a2327a650243ca84050f460e6416a8461052e0a64960940f009a00742fb860b018239646948031056a0b343f181a3035e23ec4cd8db0859b0e64125823d080a1c6494f89ad1ced030620182e30732092c11e84050d8a00c415a8b13133a030416680810fca238c9318719253e073c92182f71b450b3615a803104e610241cc84030f2a10143d181a3035e0e9447d926316022c2c39f88db06420dd43e382cd1b5926762028b0881830ad401882730812) (ReplayFast.packedGroup 6 0x4f0436a4a7580ce1cea517c5110a0a28bc6f247d18fa221aa466c34526b50dce1b98da10b8e171453a8f45082e48d48f284f724fe497c7398de5003204ac34f8f5d06a21fe47a8850f23ce3b9c304929a8ff30d442e185c5237623342d685af1dce1d740f686090db61fe44314a7586e636842e185c5150a3d743518a751ea246ec2d685af1dce1d740f682171d8a18242828de506b200dc9f78164950b1fb47a88a759e6e3c842a38a750a0613fc7a98de494eb3cdc79082510b8608fc2e285c9199e32a479a84a3098e3c1c97689fe86e73cdc79085c506e61fb47a8849114ea3b9c92f8f450a8e13fc6424a758fda3cdc53a8f2094f7044425189f694eb3d4424880bf0b8e08fc12385c523ce4b3c00c8de5043613dc0fd94111e891fb63be866686e70dcc7ae87ed1ea229bc53d8a7314e929f6247842494f747947a286a31e6e3c8405083730b86171402391e71dce123c01a86090a0a1094437886b0fe2239436d875d0b6207b454582e501a129ce1aa8ec494df02fc527c5c3047e091c2e29206919b171c2e285110a123b9c7a291e7003213da3f6cf5d1e6e3c84050849114e623345378de503f603443f6872f149d29d60e48ea094e700cc5378de4919b3d744668a6f9e6e3d748f28f450a023c84528c79b1d3d23361728de5119a294477348cd8a1e07ec79b8f21092223348ff8e7310de4ea43fd8f4502660572528c3730096491c14283bb27be4a2a527c03303f6143c0b283591d89291e2e385c50b9211fc23e80230bfa13f2333c5c30b8a16b205dc5c50b9202ec3338484947f1ad41a043f787ee2a4a51ec5c50b9229ec26d8a76945f47947a243f7898a2a521b9c5c506e6170c1fb875d0b5928b609992c702b928ae2e285c908fe005c8f34a298b8617245418a77098a2a1207ac0f301ea1f1a1fbc5c30b8a17241fb8a9314f629cc25f8f3487ef3cdc79083f7196a17248f28a2909b63d121fbc5c50b923cdc79083f7153229f422e8a7487ef379479b8f2106e617142e4877d1eba0fdc8dd8ee70a222a04514ca6f08ba29da1fbcec51bca08fc12385c50b92368410c81f9144e28ac22e8a2886e7170c2e28f51145a293c7a883f7147a2a342e185c5145a28bc992879b047e091c762821f043a0dcc52882f507da0f9452b43f7951a3d442e185c5145a28bc992823f048e3b1410e83f706e6291a51ec5c30b8a28f42bd8a3e949f2a645278a9a94a3170c2e28a50a753171c2e28f40a43312642124a2da75208fc123921914594f5609f817a945b28b49d48178945b3b147a885c3047e091c2e28de5043a07f451693d514554ea63cd879327521dfa9f7c7f90db54f562bc8a26a7a70e4c1ca832d269f0a4c3015325a64a2a369a78a8d1eb94d3e7a885c3269e3d442e185c515262a642c88a72945f28bc9e98a930b2a2a629e9c57d0b122a6a9d4c5c30b8e4ea2992d325148e3d442e185c726de4ea63728542a6df171453185c3269f4d3c54d858115054d3e2bd8a4f8aee2a1a523cf510b8617145278a4d0af2291a99ac3471d894c969928ea11d8a4a7e1a28353068e379494f8e72a64b0d1411f824724334d6c10f4a8d8f361e4c361877e89bb011c26e4a8b82de4cda53cc5c30b8e172453c8a8b098a2a3265accb523d31e943c9869c9ea74b3c7734cb5996a3d4c79a4cb58b86171c2e48cb5196647a46474cb5996a171c2e48f35098a132c63b47eb8fd61f7a65ac5c70b8a172465a8c9119ba47a622e91e19e6e3c827a9c5c30b8e17142e48cdb19ba13146584f4785f20a3278ec14109f935966d086071af63d4c8f08d651ac200dc93b842310ce1f3478e870f006e49dc211886f0fca1fec94281a31e8e369c1ac8b072536026400680811a393d1e37786eb0efa1acc35a8d9b1b2e35c40fe8133069a058a6b2d1e11b423d4c30385c30b8e48647a380311a3a4cdc92181c705e60ae42a18d6b1aca1c3c17c91e89e8f47946cb8f530c0e4c947a387e510de238c2118f1d09fe1c3c9f58d9aa64b170c11f82470b8a05e410f877d0b5948668f28d971b423d4c30385c30b8e369c90c8505084621bc43387e50f9a3d1c78e92ef8e1e150a8f2c5c70b8a479294fc13f24a948668f0824d0f261e840188d1d25c2071c16082b91aea1cfc99251e19b4235ec30387930f42486401880371a3a35848f081c7253d4a3639f9284a4330d146d08f530c0e48646ba928d0846219c3e68f1d0e1e1c646d3837506d635846b892d382624a6c960c1a325094a363c987a124ee3584946929fa50a0dd439f528da4ee35842e385c506ea05a46d384f70a0a365a93bc5110a0e369c6cb925f8d6649fa90ccd7b0c0e4782903c2190b5d3d4e6bd8607056235d48f08f52a3cb050427b51e1868a0dbc1b883631ac2369c6b880370a22372e352813108462194437886b02521fec6e54f5385420acc9708d1c9e83105c91a4d879e82361a7a3c5c70b92068c0e38d1d287602046c380531e8348a46b24f378b8a1724791c65d08f93c7630385c70b924f8c6c3922923c235925bbcb7716e215ec5b74f178f621dc2576caed0af62ba23adc75b03d60f92784c3f314ad1aae3558743064d3c0e2dd858d0d92175477fd2a30e3928be5158a2f14593be63dd92069ddf0ed41ca4ee9a6de18e2768c23725dd3b2e02f828c905f0284248882e9d8f13a400684349d3f)) (q (ReplayFast.packedGroup 6 0x325c0f685a3898e03321adc6d50eca3ad20c5c42d0aa2004424c803503e2181c27f842510ca226432b8c2b031639245b78e7a83171544216801109fe17c424c803503e2181c21288651132151c27284eb031621c4050846f1856219c3e6886b117e239443787f10bd21e4c2e187a10b8a168c95e86d50c6a18ec3b287630ebe2a5c39f83991502333c1ad825f1bee213a54bc5c30b8a33b454b8595098a0e9c99387d580f603323afc54119a1168e615865703e21c642d181c91c9a2dbc70f45a383e21c642f8854709d604ac61585c50ebe49540f685a30d962f4a3afc36906de3932008d1e503e23b547768edd0c0a1a8c280875f0e323a146f280110cae38a4179836f266d00462a3840d105e220c3ea889f102e00442754de58b8e172430986111a0b37fc9148ece8b9b07dc08685cd01991d7e77691e51dba07c43028e731cae14042a386a3081a34142dc8de509ca13ac008818b1d3e20bc44187d511ca205c36a860d0c1e18443af876326513a7e32b8b6f1c5139ce28086a31856379644c88eb0daa1d947564da18a9e15349254d558b8e172470b92291e1934562e385c51e3932d609f83409933479479f442d8aa210b401a802d1dc24f7c6a7442d9eae479479f86a303e2181478d80a119224b3c7708505091e171c2e285c91906321463a842509c2119c2168864992309c41398e3f1cde2dbe179939c957b171c2e486130c22260e70692291e0115460f88983259e355465a85511dc110b6438840d085a11c22a8c48f006a07c4303925f1e7e028420685c70b8a17242a88c83190a31d44ad842509be13842338865085b1f1c40d804d085a2af22a8c48f0aa1232e43888650841154692f8f3f1bca2dbc36180bf047e091c2e28c910aa2326c1ba8bd3043e3b041fc8ade8aa3170c2e3823f048e154426d8c8f192a1ec43b3890911964a8410f8adc9923497c79f85c30b8a17243378c9109b6325c63c8d15193132462e185c70b92323c63b8c911a2b13147984b6f8b8e17145b784db16d932d66aa80a10922368430380351a2a108443787f1196a03446f2c2e509b932d62e185c50b0632d268ac491017e34526d0c49124be02fc3cd85c3047e091c2e28edd0a8e3a7c64b858f043e2b7a6c4c65f0ce5355692f80bf1e2a3c6c76a849909fe34562e1823f048e17146428c870afa087c56d4983a4be02fc128823f048e17146ef8dcf043637642a38d1515d213fc6e293df1a42374c0908111130534566e78ddf24be37642a384910f363a7c2e185c5196b163c64b4c2b8a8e36c255ec60b0e763c0254dc6b5027e0db41a04a9985e61372546c2c125c12a2e2e285c924552a162e285c918f127d647c88d4894b097c40a84a48fd71df42d945cd8fd601fa1b9d1bb0b8608fc12385c5259e481a0f8c5cd1dce07c49678de483e3173477381f106e6068c2e185c727be150c6aa8737035e3a822e6c1f124be3d142e684ff13e928be17b84dc8b9b07c42e68371145e1ad46154a2f9d8a07c42e6837126b63684126823f048e1e847398a2f072e504c6f28219069a07e455e4a2f9ce607c42e6837126b636841b981a30f36094411f824707c60f041608d55023e043c4dc89c5063e273a2e6c1f106e609343d08ea10b9a39cc1c99335177e0dd46f281af1aaa28bc1d08bf6945f2fdc58b837b057238422e6c1f106e6068c11f82470d6a0dac6ce935b1ea23684762821f03fe4a7c55e44a5894a17343c549f58fda3d423fcc05f0c3210ca0f8c5c30b8e17147ae81f113ea3b9c79b86091e4212342478f511b4228bc2d785ad03da085c3ae8de5006e23345428f45082e48d493f8e730d3e1fe2542c6a327de47ea4facf3503e246ec6d0848b23c107c60f88ee7237607c4773845303e23b9c4fa8a2b1e4127d64fa81f11dce3cd425184451e0d29ce27b927f003e17e439d49f59aaa3684128823f0b923cd409089e58222279245dc5c70b8a17244fa84db13ed07c67ae8a2f03e200d401b8da11bca2a2c750836f26b522d60d18a8c83e30dcc0d18a8d03e1199e09f8559808e05ea0f8cf5d0ab21a8c0f88609084a21ac47286d5116a1d743338f50916b151c8f0455983e23d74304842510d62394432812910de0dcc68a85c70b7217147a28417246a39cc2ac91e51bc9156635287fb0c1210241a8886302621b6c36c825703aa1aac19383250b1215641f98187116a22ec429885f102a4eac6c4933083e33d74304842510d6239443787fb10ca04a420483731a2a171c2e28a731e8a105c91a8e7304e61a945428f5123ca37941a8886302621b6412b81f1064a2a642ca86da9533170c2e385b90b8a172466d8cbb031a4ecc07a8a9591562022542cf5d10d6239443787fb0c122a143ae85c70b8a105c91a8e730b8647942d88de503da218a542cf5d0b8e171420b92351ce61a941b981a30b864bbc36a4a739eba1824212886b11ca219444c837303461a8c27284eb026629cc5458a850daa2a36387928495170dcc0d187930f420e649464a8586e6170c2e28ccf0312097c3d892cd25a929ce1b98f5d0c12109443588e50d46219444c84eb0266379409588bf034629cc01d8a85068a05d40f68a8b0b4529ce30484250d4621ac4728a73150b2a2c36d4a738c12109443288990d4613ac099837309ca21ac5398a8515171d947624a85917e239430484190b3e) (q (ReplayFast.packedGroup 6 0x1d9473f418b9e4e3d2c73d854709fe36c202ec60724c64f8c2f586131aaa142c95e405985f20c62007cf37001e016402e8035259e062c16e92cf094e11c216ed1e5259e3b740f880bf04a208fc76c81250d2a044c13ec5c70b8a09f202ec05900ba0b943cd8247273a0f8c99682ed05d2388a0c5c2ed1d59017602c92cf03e2119c30291e5017e1e6c128824700ba3b5476e8de5081a1a8c0238ead094a0bcc05e83e51c5209c432b84610bea0f344158e57108604fc1b491bd06760be414182911bfd017602e8495091e3c4202ed1e503e218143cd8247095e4cdc9ce834507c60b74219805d084a2194437886b02521fc4472818b0952033a16ec09d05ba1522254c1131e563ae473286a3095112be0f886050f36091c17983e50a9210cc02e8425095e21bc3f880cf02263ae202ec1f10c0a479405f8251047e141478a8d4b00ba071c22681251e5621949478efd0f9238242a5c4a30ff112be0f8860523ca1094437886b0fe2239406784af02261a8c79545498142027c71944af895e034228fcc15061a2e42257cc0b07d636f2254c6db02720fcc19344a7a59e170c2e284a50cde16b2252c6c303e21e4c3d0933706de1cfc9ff8e8488e74dcc0684467801e016423984670fda3c9a239c2e505da1374764446788e6123c2334473a59e11c63f68eec88cf02840f886070fda3cec210811326e910ce303842d821e4dda1adc61300a60ab4146427d9406285426d8a0c84533d2c38c8e9883170344702809d01420b7471941758d6a0db46ce405d891e108202cca6f001d004610c85b0801f07c42a8800f1bbe373c0088deb1bbe371405f823f048e086c02c8deb1bbe371428584910b8a321202cc1070a16181401a921910d6239443287c9081a33ec2e385b90b8a151c2a68dd9082e48d46d982730d4a016438887171036194c23388d7115a05d428f852100ba10ca0bac5c30b8e1724659857d15cd041e2e385c90c2618446d592291b91016635286d50eca36fa008c1f1002237642a38dd3017e094411f85c50b9211142298dc91a42048453d40118822028420685c70b8a48d46d9927f09ee09cc2fc812b003e4f7c39d8d211b92374c01684a300aa1f2c4398e34801f154405f82510b8608fc2e285c9085a003c8f28011088a114c09080591e563bf46a584a3022227cc4fc857713ed01662a8842d001e004402c85011e7602fc128823f088a114c78681211ab6128c08888ba80b31544216800f14a200460f88f270022041c02c87191d1a04360e49284820f3c9c8f28f150a02342c05f82510f26170c2e3823f0b721e842e285c90e7e0724788844508a63bcc6a18121022227cc4b58a0113fe27f425381890e8a152c28d84a480b33c9c8f28f150a0202fc12885c30b8e08fc2e4854319aa3c440e38121195d00468f28f151e4e1a8c0f886050a02103c0668f11092e256c40b88790d4e3c4468580bf04a2170c2e3823f0b7217149ef84451a860484779802d022227f402a8e350a3a146c253807d140227fc2a585490949003e216855103e2479400884090c0e00d424c800f00b23c5479384ff0d46109443280cd103609c41398e3316de3982066c5c70b92184c3088e0324523bca02cc499006a07c4303840923ca171c2dc85c9014203346878f4b00b2142c480810710ca21bc43387c923c621c43f287f10f9a11cc238810d0a9a0acc0ba8efd2452382430980531c5e0a349e2863b0c721bdc33f81870e2e36820bac61100aa12a40ba8434819b126401a84ff105e21f4212405983e2181c8f28f4b1a96142c22684251dfa2194438818b08e1003e21685510022126401a81f10c0e47942e185b90b8a17242f8800f1a1e3c547a580a10a161094432886b11ca03346a581c7089a3bf4114805900ba3cac2518c7918f629b42a7857b0b9e201c8e487fd037508a68f2844d1dfa1f2478a88b90317128c79540cda3ca043c06641758c760204388871728364eca066c4990a1600d4303842510de1fc406681ff1d75041e01a8607084a21bc3f8804f020e0b3406782b5055a0b9474c827d1c11003e2f885e9085a15440088499006a07c430385c70b72172427f842510ca22640c58d0b1e4e05d46a182291b621394275800f001a04dc542835b1c0607de9148458821b126401a81f7021a03321adc86523c6126401a82ad1c5e0a342e6891b01ee042a114cd0b093200d430384ff084a219c3e6886523c61f242f485c70b7217243a2854b045238d477992291c06014c1568e2f051a4f1431d82cd0c721bdc33f81870e2e041c086924a8453342c24c84ff0b721d7c340854b0e8a126401a860709fe109443588e510de1fc443288990f9217c42bd86d50e221c5c46988d71186223c11484af06b6147431a4229845203cc2d185d886b7223c11a85cf095505d62a8818b1e4e342c2168011093200d40f8860709fe109443588e510ca22643e485f30be217a420485b902ea1d142a5844d1de60d6c340863509c2146c28e80f50ebe15ec36a871711ae08d42e78f108ebf170c64346358be217a476345a3893200d42be85a286b7113477981c700ea342c2e185b90b9210bc219851d00b23c4463d8a6d0b9e4df40da4175893200d430384ff084a21ac472886f0fe2219444c85c50b9236c42758e61001e04ac63c81c70076170c2e2835b0e323a341b28f1102ea) (ReplayFast.packedGroup 6 0x17b42f7860b0b8e16e42e482cd1aaa1cdc211886510de22643fd838124521cec226804d0aa24b4c6f893a906ce173c09984eb09d24a6c0b187c703aa062429181ab0c6a03cc54a43818a9e00dc2f081a70c22184c1668d550e6e108c43281290bd6182c700838125a6396c35a8367067e007c15b829c87030de41c48e5b02620c92166c54f006e184430981a70c1e18342f085eb0c164af438b86330702380439d844d11d201342a8811705990e0601b842310d6239436d92bd073217c42e385b90b9248a415b85f511aa214c31b8e5b07020d8c1c48b028c6f00dc2118865025204c419293ab253517d62e485c724521d8475845f18b8e1724684922919f9173610b85ae835b396c9148df0834f184c30884af0bc217349d481a70aa206b42a7814d035e4a2c2e785f51bca17c41b58a488be311142f845f58266141c6e345cf8b8e172470492291df9153e3178006835b18bc00387930f4218bc39f81a70b86171c0a6928b0a85069e2e693a90c26184425785e10bd6113477e854f020e17d42e781a71aaa1c6422992bd1bc9069e2e686110a9e041c30984af08a637949d48611089a3bf42e785f50266342430785e10bd617b42f785b908464a6c432886f035a069c44c87fb09d613a40b1852303aa22bc40a80f506d618d62e48bda8b9f141c2e745f5806e173e2298de48b9b184c30884af0a9e041c2e78e01049a1e841c9860b0b9a17ce15c92808b9b184c30884af0a9e041c2a881af056a17342e7879b0f26091c3d0862f250a1cfc2f88a4914661b9413a83e31d622a1c51d83f114b117c6308925f1dfa141c2f4d2891bc9173e30985e10c16171c2e285c924521cec2268df11a4a111400f8131035e379494d850709ee38222e6c24d0f420e4c30886130c164a2c2268e0101324a022d1c73b009a02022a8c5c70b9234fc9148d248a9f18bc19dc14d0675153639f85428a93171c2e492291bf112be2e385c91d1248a46fa44a98b8e17246c344a7a3c61f6a252c5fd0ced11c617a8467815e0b82086c737021911863f2887a884b35946c04007867607c40038229084a46ec6e2860724be3764207810726b64a4c17b877d06d60a8433c86771b661a4432882730d5a10ce4688638884b08a4212935b25260eec1de9284884b07c419d8229000e37ac6dd87190b8617149ad9293068a0a841bb93a91bb21a8c2d68605020e1d7436b91bb11da512c6e2433b800e08a416ec2170b8617142d74229801e0b746b0418b838e4a12003c00f0f3608fc12385c5000e062c6b08ddf0086500c17b8dcf045249946d983e3043a36fc074925f015e37646d78547079a0b9c5a84229801e001c0c58deb1ac20bdc9ad80431bbe1e6c11f8247043a36fc07480af1b5e0f9423084251b65062e3cd879303160cec219877f045207c43c987a11e6e363475a8f2726b61d941b7873f1d1a1c64652443386ea4d6c16ecd65259e3602114c79b0f261dfc19d818b0b8a08a49ad8d7b1b4e47943b28d970a8e326a114c18b03e21e4c3d0836f0e7e08a46d38d750e3230ea114c7930f420dbc39f879b0efe0cec0c581f10b86171417b82dd0cee2ddc2fe865f1a2a08a476482e71c9108a62e2850b19121c641148e7f0a8e1d9464d433b831607c43cd8793048e1e846cd8ec126b60bdc1ba836906de1dfc7ab83e30e7e3a7438c8c1d16ea0fc4652418b83e21e6c3c9818b081a0cec6cd8abd19224d6c94982f706ea0da41b782a10efe3d5c7378e9d0cf219dc30286a50e321a4432888d10c6d0cee0c5848d08662a64967833a886710cc9ad8d9088671e6c3c9877f031612340f887a10b8a0dbc39f82dd1af6369c6ba91e50eca1c646cb854719e10b7617b86770cbe46ec19d418b9e6e07c43cd87930b861e842e28d8d1e363ad49ad837506de1dfc793873f1d1a1d9438c8cf50af233c2003c00f0f361e4c0038f3705ba10cc6c6935b06ea1dfc0c544338912121c9678ee085bb377c2448dce800f003c0038d6126b60bdc02e82dd086611866f581f10f361e4c11f82470f420d8c10e8dbf07ca2d046dd44339bd636bc6ef879b048e36cc1f38dbf084b1e6c3c985c3047e091c2e28765079a08743bf8ac685bb17140078d612806373c02e8daf05ee010c6ef879b047e091c9328db307ce08746df83cd23d219d42fb85fd01d2171c2e285c9003a008c39d84fd1b9237642518547183d017617b939a800f1e943cd8793000e197c1798a990efe1a74339400783e21e943c985c70b8a001c19d91e500ba0b749ad8d970d3a1a548d942dd848e1e6c1f281f10f261e841ba836906de1cfc3bf818b1ad635ec6d38d7105ba35d20c5c7a50f260bdc34e867880bb46ec6cd400783e21e4c3d085c50812181c6b2805d26b6500c94982f7000e00141a2837506d20dbc39f818b1e3638fc55e8ec11eae39bc32b86a5079a364a0c5c607084a479411484ff083a219444c818b0e321a8c6c18e8c884b0a84123879b07ca10947648e491cf60f341738b54884b181c285841d10d6219c47287cd23e10cee123879b07ca07c43c987a11c523b846c08ead26b60dd41b4836f1dda1cfc3bf8e571d0a0b763b283cd0e3230b202ec1f10b8a4dec6b2886510d6219c9ad94032526226447287cd068a0dd41b4836f0542017455e8e9d1eae1c64931405d8c0e01748f2818b0452142c38c86a30db6))))) (q (q (q (ReplayFast.packedGroup 6 0x37fc30385511c2e168c34f85b125360d141fb870f0dd50fde257854d1bfe181c0d580510b624a6c2d185511c2e18bc1fb842310ce1f3427e8e090b8e17149f185b31996137c66845b3849a1e8439b8df5072a0e6c2a08a548b6313f470485a30d5a37c42a88e17035601442a68dff0c5e0fdc303842310ce1f3412687a10346173c942870f0e6e4f8c6fa839507420dac5d845a38aa2385c0d5854d1bfe18bc1fb8607084621bc3fd8865113213f470484af0b86171427585b32536058c0d181ed0b464a1470685b10dca2efa2d9c1ab0a9a37fc31783f70c0e108c4328899095e13f470484eb10de1fec2e185c50b9e05740f685a30b6616c470645cf8aa2385c0d580510a9a37fc31783f70c0e108c43387cd03464a14387873727c60e9c6fa45b3835615346ff862f07ee181c2118865113212bc27e8e0909d6154470b85a30efa38322d1c1ab0b8615f42c38c868aa306ac2a68dff0c5e0fdc303842310d6239427e8e09095e1a8c2a8929b116a1b622a8c3591bf1153627e8e090356053402885c50b92381c5158e03094632a42a38e0d2376293a27ec1ab029a014412685c70f4217142e4862f082e136491a839709fa37fc2298e0724be49fc27b80a30bfa008c1cc84851c06128c6538c050df20634962852089fb171c2e28417246a37c425781ab0b8618bc30383f724be49fc70b869f06a24af494d870f1ccd12be2e385c5026604c47048f411be10fde01b80068703170c2e38737039a150a0d5d2890c5e0fdc0d5814d0b86171c2e284af09fa144494c83811c2d13f62e185c70b8a37fc76e8381856e13dc93f8019003e17e41c08282895f053412685c70f42171427e8dff095e3b7227ec14d049a171c3d085c50a224a6470b84af882e48d493f80a3072617e42f941ab87ee4a24028824d0f42497c76e8e090c0e00dc25781ab029f019415c814e83573a640a68d4b251606aa257d25f0a1a3cfc254c371286d0fde94485070a06142477687ed1dc106b600a829a83574a1415a81af0e1e1f8a0d3c24d0f42019415c80f3029f04340a740118b8608fc12385c523760042052c02f2855028e3c985c30b8e1e84945854c80a30144303928909f9014631780070356014405180a5034e13f2052c0071c0205342a887930b86171c3d085c51dee47a405284af251606bc2a18a790e7e497c2e784db07ee28f2052c2b7249e0dc46aa85090b9e49fc2fc85e881474a2427e84090356154448088670f9a013c2e185c70146150c38782b324c5028e20481ab0aa2240443787fb00a238043178007014600bc0a681a325164a6c0ae82b7068a18bc0038283008612a40fc80a480a318bc003814d035615440d685cf081e01446aa85b30b460054025873b09fa17e448088670f9a17ac94286eb06e24a2a2d1c62f000e01446aa85b3035a173c20781ab0aa200bc0a691e709fa240443788670fca1f342f5928503464a2c1b882830dd60a842fc85a28bd706ac2a8804f0e1e1cdc93182b5095d16ce0d685cf0a0e16ca028c1ad0b9e18bc0038509035a173c0d58551056601420d6c5c70b8a29ca028c413035a18bc00380a30356154401785f10b72103c2f5870f0e224a140d1844509fa2404432886f11321fec3f284e909d605740ea80508bd706ac2a8804f0c76238443689010b67111427ec5c70b923412051c133026213f42e786bf014515261c483c28357113477b844d1c0206ac3d287930c5e1a7434a82b901e612bc1588b1e89fb171c2e2812b026613f42e741ab889a06aa0d6c5c70b8a1a8c35285cf246a028a0d5ce011aaa18143178007057200f49708281068a06ac257836301461a9409884531d623b3c01b8511035a219421141ad82520c9c1e682f31c5906ae3178d550f261e841cc8dfa829f0e4c14b410d86d60332083c50714f903d615e92fc81e70dc4066404f8c16184c308804f0aa229d43098611009e154407983451c02033615c92e0809f18bc0278006814b1524758404f8c22184c07a8d552512379401880f30be2183c2f085eb0b8616e42e2851106a2108c432886f10d622643fd87e511ca028c9d485cf009e04cc274815d09d607b40ea80510c661b543ae85890b662af2027c6130c2203d46aa80f306a2028c9d485cf2512379401885e10a22108c43288990bd6053c27581ab0c22184c9448de501ea355407983590a22053c02785f1034a16e430785eb00621784211886511320d4405193a90b9e13a429188af102a154c79b80cc8147171c2e481ac809f00c42f0842310ca17b42f7804f0f8e028c05280cd0176388a07ac6110c2603d408681070e6e4a246f2803101e60d142f8860f0bc217ac2e185c70b72497c37785430b9e068c28381330846219443788990ff61f9427484eb02ba075402882a10c6218cc66b866f04fd0146042808104b201440278a950a4503d631780070c22184c2578075029a4a2c0d786110c2617d46aa82b52512379401885f10bc217b42f785c30b8a172492f92850b9e1c3c283813308462a0c53b8a8110ca21bc43380f50ff61f943e6815d010218fc0ea857d00a21edc3fb45f581e618bc1ab80068bd30adc92785c30b8e171427b801f07030a741d883b30a8503ce07985e8859b0dc415b924e81e71844309854f01e6069e28885071aaa497c2e740f38a9e00dc3088613034e17c430785e10bd6) (ReplayFast.packedGroup 6 0x8b41024aa592061da254bc85307052a562ca86c524460822543cbdf137e131c5f74a8593820e7c4d94a81812a23ea4d8c45d2299259654089b112c60e7c4b249b1874a0eac4d84a8193922f241ce896c894312841898307135d29f653383ab18dd286650c8f99054e3de250cc2b3054a42aa40ec0b101c90c46188881c91fb30e463484bf1889207653e8b1e900701c414d47dd8fba02123ebc61306b6207431c47cf93f6286425f89ee846b1b3c77f85d882ab1bdc42140778d961ebc07885c104ba1c7447e88f51006223c11a933911a606dc0dd84ab025e029c3a0815102aa01dc3eb87ce94f7097c53d44a18942277a53dc6f7030e1ed453d4a7d86062e8253dc5d9118e29e6400885311f20e0c0db83510e39152683b8549212129de0ab86cf06c129d63d786cb0e39018e0328063072d29ce3da825f0bb129be0c3932690f3208c43c920a94db14f429d83c494b340a40878fb694ab0e7c5a54a5182a228f696685d894671bdc38e4a2b8492047a3ecc7d900fd28365a38b810d962dfa501cb3f061a26824fbcb450da62d6a4fac157155d27ce37b8720925b00c4496495b83d615ca496c07f0fba2372489c91316c5246e46488e70d2d244e57e830b167d24064808c6e86230c1c1888b0092030c1c5d148ed968a23a65a783ed16cd23961328126894f00c4029835b094e01fa46bc2650431234677484209177234c47a871c908f014c432886f10ce478c3f287cd108d22e61f083e3016e0b82085c5bf021521f612f9342909f18044894107806e041a421c7af1e0520be26393c690571ec49c6480d87da20323fcc61b0b451fb630392c88fc7100c77c47cb806a48623b1c0f726791d7e0eb931e8e8b160c96e45578b06155a2eac5bb0ba915460cd85508e770ab4717471783263bba278c70309e11b661f993ba8daf099c9ab46c584b64cca204c40912011aa613888428d030b1497045cf807a173a33fc0fd2471194e2e291da87ef0fdc7084637a20a0be48674635846e090c09246338c22184c86346318c0e2372307cb25098e2c9a306c55f090517d609d817c8be709949b545f18076071c0bd45ef8c3618743d545ed8d6a0d9c37543838dee0e0a2f5c5a7265d17a62eb938f0959173e16282808b6707842b745b18f3e1e6436092a48b471964301406b80d6094a2a8c2910729153613280fb04a515262858511211913f6309828c89bf1af41a04435882618ac90f43258b7616fc67242cf859e0c945df815114bd0c960ac815314890b3e5128ab902ae2b32166c68b0c050ad635a86e684fb09ac09241ab84c64c8c04980d901a6063c0e741a784b608120b1c261098e4ee20b0c7b5274d057679380bb1c91053e3da825f269a4eca086c2f501c9004635a86e8801f497c1fb82510b8608fc2e4862f000e05340d5800f27be0b3494591e914be00446a58d47024e1a5413e8cad098e334a008c62f000e06bc74c8e9504a208fc0938695022e09f2007c62f000e06ac008800f24be0fdc0288edd0266069c69c802f021a3a140d7942b0fc21cbc0b083531d59043600384af056e010c6c0814d047e091c756821903f22a92008c00f07ee18bc00381ab0022069c1598d3880230a84921862f000e09342e185c7047e091c3d093df249e0b341b5928b0726150c3728011043a043415a8d331a9e4dbc0fe83a1158504362e185c51cfe3a740fe80f395da2baa007c4df086a003c0a782b50c0e0fdc3178007035600dc099842310ca21bc09487fb01e6058c066810d068a39442d18d70829f003c1cc843509be181c1fb824d0f4218bc00381ab006e04cc0ae842310de1fec0a781639a6634741a985a282bb00c4028860703560b3ca1540f382661ab41a4929b07420c92007c4350c5e003c003813303561cdc27e82a109be0fdc07983670a9103ce01b8607084621bc3fd82a101e60dc41e481a3253605740b182b31a65058e0fc834d1ae1003e27e843509be181c1fb862f1aea003c01981ab0266108c43787fb1cfe07e40b18345019a0acc69744fd89be014430383f70c5e15346ba800701e606ac01b8d1d084621bc43387e50f9a13f22a6c4350c0e0fdc317800f006606ac099842310de1fec2a685511a5e03341a28e7f0b4707e40b14551809e181c317800f0066108c43387cd0c761c3c0a6807525164a122a6c051009e181c317800f006606ac21188670f9a18ec31c886f0fca219421a81330d860fdc20580f3056e13f467b854d0f66171c2dc85c916562cc433e851b0a9f27d49d3454d91321aa42758745125a206a27ec04f0c761c3c960943a886b137c028860724be1b0c1fb804f0c5e365c00780330356108c432886f10ce1f243f287cd09fa3a642a6863b0c721ecc0798d4b00aa50ec21a93b3274e229c47a454da4be03cc1598d4a89fb18bc007803300a2181c0d5842310de1f943fd83f70a9a0ad427e454d806650ac27ecd4b019a04341a28ebb1cd207e490644df80a2497c26f854f035600dc27e86070846219c3e682b10bc63caa27ec05109be153c01b81ab24be0fdc74c84fd01e6352a27ec6070846219c3e6886f0fca21943e482b30d8a3caa26fc6070c5e001c0d580370266108c43787fb26b60d140b081a3252618bc00380370c0e06ac21188670f9a013c2e185c705424bbc31d44af86e20adc14143f78c5e001c0d584af0a9a)) (q (ReplayFast.packedGroup 6 0x2d5a867c3eb11722d3a863c19f1c593a8625f8b569d1b23a489d419b87260e440cd829a91730cdc45c4e2f83be433a5d8c17913ea417a59ed2010a852a5e46288ef0ecd288686783e103cf079c17049f39e2a2d8c49bc6850ced24be54b88088aab0924093455382a2510a2a7c4010e861bd42a743d384920492113c9370c05029e05389a083b3097c67e92a31c5d029e5b28a37014e2d8412f830f1e2a2d8c3448b59098e33f446388f903b237847178b4a83b328dc5b0825f1e2a2d8c3448b59098e33f446187b50cf620bc22d80f10b761e643cf81d91aaa2cfc4998401254a38b40c08241033e201c5ae814f09b2154c74641d9946e2d8478a8b630d122d642638a210f3e097c67e88c711f21e644998b45254a38b4196819f16ba053c0b084d91d41029e4d08b610f6a097c1cc85bb061e0a8478a867b16c61a245ac80f1098e20bc67e88c71186200442988f9111212b48638227080224cc5a592a5030e1bdc9d08ecb070627cc81481b7100e234c9f28131014e0f4c2aa887303b1089e12f8cfd118e1ed44978b3d254a2ec47658226a0532d6c8148b4aa18f0e6418783af168a28865b0914d155a3c545b1868916b2131c8638f1516c61a243da825f0f3219ec67e88c71186229447c8889239223a459f80ef16b62d640ab86cf144220bc2568b5d08b610a47058d1509b2474428a51c984be33f4463884d14ee2d6a863c6850f32077c66183e305c20cdc863514d9e2a2d8c3448b5b16b2131c67a410987d60422717c7b51c5d433e342879907c60f9419882e1218f00949525029830e28ea7bcc7af1ef13ede14f82c680d309a43d387990f4a1e4493e829f00d206449048253039e02fc0e8814d04053e6637a93389ef3096c6844b498bfe1a3a5a3c1d307d64912506cb47141a2d227aec6590ce53d4e0ef832907c53d4604b82c69a130fe46844aaf84ae4b5446388c51002488455781b69a1316543658d0925a93cd62df87990cf6166c79a8b5f1e8a2d3c194935c9e8b4ce43a183f312061daa79ac5bf0e8a1d04790c8b311b13c7630d864e9e2f1e9c3d2820d02e64ef41294af98db20fcc0e98af89def1edc364858d1a163bda1afc1570d9e0d7a78ac6911e0f196433a42cd8d1a0b32781c1d310293bfe367905e9dfb176476588c69df30cc41f14ef78f5e1b2438e4ef3803600940744eef87f22ab2773c159018a3f22765c8f90e461b0c9d349319262180a763c1570d9e3412528c18704be0e745284ec5858e0eec9264eb9808205da750c6c30d813a7e19683909d1b15cc5af4e898f221e7c1de86e10e7d39ce49986029c6b105c35f86029c5f2ec49d0936d13e524d649a86029c5b0cb41c947238df206343cc879f1156214c3914e1f865a4c2a51dc25f02a64b349504a35866e0f8a510c189029e4e9c2848a3c8f0727d451a8a3b02b22882391c5212706136418e86c08e3f1c8c3c1871e9087210c5d24e118a7a3822707cb9906062c5a704c9dd060a2e7a701c7b11c05381e08182529a8f1ed4367858b1a8d33ee2e58cfa9a1f231c46288f911de343a112c903044a483a701c5910ba1380604a8122941b1b3c5064dff8f6a1b2c2e88d09918e231447c88ef0e3a1e1c9344cfb99f634226fdc4d90ae537de5b08b5916ae2d7c12f8cfd271e1d8a6fad2710ae532965b38ba506062c8a5eccca50d9e2f626f8c75f1bcb4d1c3b14dc98ae609042974dc784be061c67b4dbd8d921b2c5244db190260812421c843174536ae3698bc89b43005400e826501d136765cf83031639361e25f85e89b074d849e7437f86fe0c026baca31060629026b5cb2106062e8a6b2c3ab1609355651b83ab1689351e77f85d0968f1b2c3648b469a7f4bf495b4ca98d9632a2421c6c9173120ae12f88430d921e1c4154cf193aa12fc4e949f784c20d143d88cf10b22175c46388c3114a222459f8b59155a1d8c99d8b5f08b607842b984d916b627dc692c1570a2934562d492f29a1f1ed436585910e3a342e3c387669a1326944d184bf13513416a21871c956f031c0618ab6952b054454a4cad87561ed46564cfd8f6a176267dc4c7099a2da21ecc2f907b12db65b8853116d933de96685d2834f043c0d34cf58b1e09741d587b51222043c965491182a20eac3da8911147933c612e8151018a2a52187c30f19e2268418189ae99e3263c187ccf1061e0c2459f4cf195fa0c145804ce5865248020dac19f072d069e0a883f90d8a165446388c5100248840da822d034d2a561fc8a948c1f172c266860e99af4d8478b4aab8f6a1b2c5554cd3812a2d02519c8f9146533469118c04995f06342904aab8b2a1b141fc92ae93eb32bc4fa8aaa995f05440a98b46995b0fd412f85d9118a48840a88a3d10fa08b4087820088c301549f2846100fd32a63b487870e3921e680e8719203d089e43c82269923025c2504c79a40a06ea616c53116b930ae1949272922308b44884c1f8b26301260ec1870705301612d83ef25d52f6e2b8856b03ca49c25e9ce0f07092ec612f93ae970315fc6304b7f8b4a15c25bbc5af0efd2dd62d5877e96ab299c1838a4096a301543ec8322968303f49614b25886e1a3a581c1eb03c613ea576c7b515cf06ec8fb871c958f067c1ca4ac38a0a4402501c4a11227280c5b142278c323b2a0dec311122506e60de822703712af60ac92ac955f) (ReplayFast.packedGroup 6 0x1cfc0cd86b51ce522ee05383b304fd20e678a8b628ed7064c1da930b273a073a112c77d0ced029e112853d014d08965b28b61044a029c783876b16b505a60b481ce8ed71ed42dd86870d121a143cc867b0f3e2cfc4998b590802180c1ae8b4b0dee20e41d1839915fa1dac5568e2f02de06ac5a789a1105e22e422d88c311a64ce43a48b671a2a2d7a3b5c79f0d0e1a14499860306ba2d2c59f868916b203dc20087b50b1e24c45a781d30fee06343b548398f3e1a1c34289330c060d745a586f7167e10043448b590f6a16ec3cc87910cf620e47178b4f11762d9c37190330efe2d7c2ba8a2116ad22ee36488ba90731e7c34386851266180c1ae8b4b0f6a2ab495088c71d961dae29c8b5c86bb0ec470f422596c22d141ae80a71e0e2d6c34386890d0a1e7c3b5839914aa4c2c59f893316b20c7471a8603066e2d3c112865316be2d5c2bb875f097e3792112cb4f0d9e2d9c474858d0e8649a411293888ed71dac0538f0716b60d74367868916b220e45a586f716ae12fc6a348b984c2131c2ec48398d0e1a1449986030d121e7c0c983b5072638d435a83371d1a194c23e8bb122a11dae7838b5b06ba1a2441c876b16963a8437b8d4716ad20e65ad876b0f6a1a1c34486850f322cfc4998b590c063a8441c8b570b16351c2e886f511862d74444914d0ec62d7a41cc76b194a16346ff88b911d10d760538f0716b620e41ae8b4493eb1d6c2d7435d8d0e1a143cc879f06ba0e6452a930b0aa224cc55687170c06433c8e08abd03a62d3a1aec35d155a1b3c3da89f525410d7634386850f321e7c0c983b507260c7455686cf0f6a056495088c71266213430190cf06b920e65a287b50d9e1dac55692a1107227d64638a33169520e636787b50d0a1e640ac92a1118e24cc42692a5219e0d823b5c3a915f9153e1dd816f0355029e0538a3682131ebc3648f44814f2d9408480a71e2a1e6433d879f0a9e0e641d583a516c62d2c59f893316b62d143448f5308024a945ac8b57169e38b419685c101ee06040cf839116ba0a1c37a92f516ce1ebc2cb876b144209745af89a10b4e4f323b5c4010f5e1b242cb874326721e2c4818839102a1dac1e783008a9f029c0848f070a9e1a149e685ab0ced153e05381091e0e1a244fa8e2f25ea2d6c187867b16ce1b244d08b590b82153c45dc7af167e2d3c5a584010e861bdc45d454f875e1b2433d8b5916ae170426191590dce1ad490087af167e2d742a78b4e93eb029c08492f5168a2d6c5068b67134209743d78157288a30b24f9c4570245089e2fc85fd0d1d04263cc879f1e0e1a24113810913e60e646a88b3f12662ab45ac92a5080203dc12b85c10dc60cb471692010d8206041208b5d09b249cc9d98b4f1e0622ba4f9c2271e0e27cc4fa8aac944317043af87491e4127d63448b5b02a628824f9cf07044e04244fa8aad014e2d6c9e685a504d6095c0a986870f321e7c49989f3254a0ebc371832d1a7e1b041cb819f23c127d6783868916b62ab40a989f51443095c59f8b591696100407b85c1030e06dc3fe8851100e0e0c0e881d3063a49cc5a749f5861e0ebc5ad825702a627ce3cc879f12664a943718e2d065a06040cf86c1036e2d7426c89f282132ab44fa81791aaa089c0538f070d121a1451083c502124f342d2847d20ae2ec65ac8b5708ba2d7a084ca21078a2d6c18789f502f235546da8db904ae3c1c3448799167e24cc5ac8b451696268407b92a50d9e061c5d881b70212416435a87fd169e045c08988071ed63eec0e8809123e60f9a510c1791aaa089c0538f071dde288279ac2390bbd3bbe4fa93cd0b4a1a14344847d0f3224cc5ac8b4516ae2d7c952845d219e418a510c9f51e0e2d144d087990d0a24cc952868916b2170445c8b4f0212062461642279e0e1a1c34287990f3e089c51083991aa22cfc4998aad16b62d9c20092a50d921ebc716819f16ba1bd479a4a21955a3bbc3cc8f070d0a1a1c1138a210f3e095c5b38b5b0f5e054c364944512662d7486392a49ddf2ab43cc80a71e0e1a1434382271dde09ac8148a219442054c5ad4a2196ce2d6c3d78257144140a677782570d0e1e7c1d78ca51a7e1ebc5ad86c912664a94196839702a651140cf8b5c9ddf095c18783af16ce1ebc5ad815314431b246828b4a92631a143cc83311441089e6aa817913ea1bbc506906d20be23b41e288b912623bbc1134813840a204c9344d05830e1bdc68240a7946e029c5b24df788ce18d2053c0a716c1157622e81d70e92484c2ae84d9063a16c24f9d2052765029e4f99029014e3c1c34386890d0a1e446fb51e1832e13da6fbcb3f12662d645ab8603097e1b8c8198df6a3931e643c8877e814f029c4f990291aaa041478a8b6312662d1434492a516b22d6c3da825f0d9e055ca228b5d229a2d7c2bb92d5118e230c40088a511f222c40db81b90a2e1c7438f822d030a181c3c382b30ab61174496514d89de194a814c9f3229a47246f09028a3b70cc49ae50298f6a40a455651c99e2a47228e8d22d050200f409151c98f6a1e643cf8b6312662ab495286e3065a1b0426c8b5b23924a841cc88c7240222ac9d98b5ca3932ab43cc879116b628ec0c48b5d09de2dda8a6cf151aaa45345b18b4516961a2453d8ea19d422d628a6cf150f6a35543cc8b6312662d145568685254a05448678aaf0b26))) (q (q (ReplayFast.packedGroup 6 0x1a1c04c864b058e09e414f807123ce11623a6c0a712623824343874d07321a244d78b9717162e3c26386f714672e546a38b9892631a24053830513ba26cc4e0839f12571bdc67889d3106f351c4eb4201840202ca404c0990c960a1429c804b03ed1d3604c864b058e0a7c233c015050908063cf826901261dac34382008607082c074420181264b0c09180fb053e192c76240b3814e02cc5aa80b3014e35d4342820114f20c0c13580970246049c33b92f504f22952181ca7904021a1434380970c96048c33b82790606479c77980e908b24ad400e85430dc614942d8832d06c63eda1eac23726bd0cce12083928513074c60a40b39e0e029c0598d6b066602cc3428689014e0a243c88a791c5e255c6238c1714664a941658677193e1b8c8198c3b08fa2f4c632433381661a14053828904020ccc6b58ad512ae314c04b8153254a048c2338931182e434c61682cb20750cce05980a7040222b46b540b3840224dc1ea80b323a20c0e3a68265012e192c091812701b246ec22c85430826149495293bd0dc60ccc2d840b387aa24dc10082650d0a02cc9a2874d0d12029c144830314f2383c58a8d9d160a2c4c58584bf07d220da2abc94f128212fc4a143d5926e1a1c34480a705120c0c100879f16ee383c54f8b1512564a942ab8d9d10120e641d588fb07aa2c122abc15304ae0c0c9e685a50aea2c4c58d80c903aa1174101880b1162155c2988b1896ef24dc342868904021e643c88a79180a09e404b864b024646ec22c80e9243a3bcc2a18525015a4a942b986e316ed30b602080e9183f008c0bb4c0594f208041358279012e048c52a812696eb41148238719207129e6456820090270544409495b8d9e41b2488c417082a25244ad893e86c31ebc2c892d485130a2478a8ba085132e8c49b820106c2041455a8289173e1d362d593cc85132e545cc825f0d122e5c25f8cfd118622c446388f9114a20043da867b0b161d345c583ab02ae0a2447686cf03722e3c38f82b314f11d3649c92a50d122e5c3c88e2f0dc62e44819875f17390d8612b8689014e24e45cb8b95254a03243a68b9f279a15d42d28b99173a054c0ea845d0406202c458875f11822e443c0878712622e2c1d583f50d9e0d823a6c0c912724a943448b9704ae12fc2c98cfd122223145c59221126230145c843d384720f4a100c0a70402157238ec5950e3915764b3830514810806100855c8e3b0fec9da91d7279d157605389370941080605387990cf6128434493fd0e3a1d345cb8939254a080470487b5117220bc46292210aba2e2c4988b91172a116c063845d173a345460f8ab48abb1ed433d8689172e20bc22d84c70f3232b455a8d15173a11745ca420192724a943448b9701e209743cc8791185a2e2c3718b950986031c1008b751569080649c92a512622e441fe86e3172a1a245cb85c10f3219ec1f781d31732054c100880b10b2222445888070aba12ac0c48b9d08b62e6c2d284ef0ad530b661692f5156930b65ca80c7068a07b41fa815101ce05e47de474d935e1c7605393fd09421e643c88305123e4a9438e89dd0e9a26cc3718931139a28cc1658c2d16ea25f2616c9d3014e07b41f780e711ef03247ec474d8e9a4bd44be474d82a20fd40f6834502f207b44e980e701923ef238ec0a7060a128448f92a50d12275407b830f05421e7c3d387a50e9a1e4438e89b30dc624c44e68a33059623dc4be903313a633c44ed847d17a7117487c48f784be1a244e98cf10b2603246688cfc8e3b1a244ea867b11ee25f44eb83ab04be1ed4367815711da27648a689db0aee175446388c31002229447c8889116206dc0dc85170e3a1c7c116818500621e1c30384610ab624b424384ac91ef0eac3da83f502a22abc2c989d29097054412b87af0d963412409c7410b120754409436182a21c7447b884b06c12ec62be81d50fed2d762c992e695db061c37b825f0d9629ec08b8aec90131ed44044a799736162c12f86cf02ae33dc43e85170a2a08c420d84d908c2382c2f48437172d295607c80e89467198c16f4a218cc64d9a404c25f0b1e20240a992a114760bb4506c8c5045a488410149f7a76613640bf91b291db062437a83ab1d8d23a6a21872091771b245df48398f5e095c0a986c91a09154e12b8552901328ec1168808906f097c67e88c7109a0eac53b480982a64ab20ecc3a503b10a260c386f714f1029e1448541014d0a2640480a710720a2441b88bb0c921e7c3c8873f0d0a22b4372867691770ef4456c09710ab49340914837814e20e414486490d121e643c8879f146e2d6c41b88551d121cfc5a286df16ce2d644d084c713ee2d5a42ac289014e0edc42a81871695215614480a7077a2d140ab839904be20e43448cfb19ee162c5ab483790721a1c3428e728513029c2a082891013029c29d8b6087ab0cb40cd4289946e20e40538647061e1a1c34287990f221e7c12f82890e7e2d6c73986c30d6a1b7c3708ca50f62163496a88c511de1dc447683e31bee494a144c8bb04be20e405385bb0d0e1a24342867b07322d6c73983c10dc214dc5ae8b4d167e10044748e2f15fa2d645a58b4f01ee1be43918289101220dc1c2830103ae215442b83d516be22b43c585210f6213643298ca491d3097c57e8aad1696054c1448bd2917720e405386470d0e1a143c8879f1176) (ReplayFast.packedGroup 6 0x3b2c4098eef182a2ec493c825d0f5e2e841ee885d1022081c2ce8c38840f074c1038c3890171ebc90b4205875e0ccc12e8bb124f219ec3d9830d1d963bbc5c894410b36054c0e983f315f2081418e880b240224dc6da44619762277c5d880690aa609d415084608bd3213453b446185aa26cc78a91f724f237247a2897d02a247dc93c8dc90cf6290c4eb92cb0b1e4a8451d86cf11da231c4628231045a276445288f924424d5428a871f005a136434a84611c1617a421b89d487bb074c3a183fd0cf61e7c36c83dd063a0bec90083931b6a06042df86f524951ffe4be83f31399154e2a98bb124f20b54746883912da09740c383a50f323bbc61c8c51018a16640a981b70ffa1ffc4289221183a4d5418e81d103a60f8c60a496d9dde0c343d9825d030e0e943cc879112da2e54a2080c50b32054c0db8d050ffe1b0c910877f26aa16940ea8b9c92db0e946fb48399762154c93c8dc91d1a0b541d2896d107225f48fb8187074a0ffc3cc879113ae054c0db8d050ffa1b0c428877f2756169417f920f13b616f4403496d976226ba2a9c06904ea495c5d88a4317620b544b6855300d209d45d88e8d1b721c8453d496d976249e22a9cbb10aa6290a4b2c4370a5d154e5d8806904ea25944b682d51d1a26cc37b818714f6277c34a855292db01a413a8bb1179225b450f8a1b139229444c44e8d9d1a2702932c3eb07da2b5a2c2c5851be149565d889669a17342c53a52458b4e4bca91acc3d18922e942619150a4470fb460b4ba781e203bc5d35219986e1a5e2ce8c6c841331b45e283f902a21a5c104881112124c4493481eb0e86304a907c9db03aa25f2906c4c3197927de90483ab022e0974777815103721ff43ff88a7244248342ef8531046e27dc6da520d8aea169410181d518c5482618684cf17293e667cc8c50a40f1ecca208f9991da3e627a2c9d711da3d128fbc25712f947ce47a8a749bef0c347658df71ddd47c632c8670a3d32f2c1cf8c029823234c99c8741182147861308cfca3af1334617c4c7185d470655c930d1765454661e8c490ec6319a307c8890c1e2f2c5d984292672382c37a8bc0a29b2e945c583ed172144363da8ab5174a34245c550f98a5e150a867c9af13aa274c3b189daa18f5104628505d87da305267bc25f0f6216445d18c470bae231c46188a511121d8c63281e10ae6136462981570da61452506c25f0ba6283467b5039a3761162819cbb113c140a69358c149f6f14e462d4f998a62316a7b5c53913b13d1629889d89e430bdc0344149829213ea78ac9b313c20eac4b34e8d9d1a2ffa542ca8513c13c0e13a80689de705bc93d4eef95a60c3455a43338f321e7c194833307c53b2e638830d17493b1e0cf85429d8b27844b383a513813a361868b8e9ce71ec42f44e2f8d961b3c5034e0f97962f140aa8bbe907327044f189d7107225f26ffc2370bbd29463db939314a137de41c8b989bcb08dc2da85de9b931ecc4ef4db9978e0c345c54721899a134461c45538f6625f44d985530e4136d662d89d89b3b2a744ef4a439486277262dcb9b061a316a54ec4cb13a5290e6ce8c6892db2a74521830d12d90b5653382d512cd36761868b9e96931e7c331839316924a926c1c01528012ec604b8bb09aeb0f4c1cb4d6b82d608626a8c7990f3e372267dc7af18d9334e02f831899a3417434a9058995b16546c14ca5865237ba64fc26b01fa0492637c2c105720e5215ec393057a0e5a180c413060130165688c1307e631b25e9c57d18692ec62fd806896ef05040bb4b49804e0d025a0c62308850c0620a8301163703f425c4a7d978e30541f58ad294f31ed46344a55921e299a519c1310f8d28ae12d825f1449264e2a893ac926f16fc7cc48fd94fa2f1a473c239145522b60a98c50906b0d34888481398e22b4c1f98c14901344ec829835122191dae48a82c68e9b291451283f914d51a5e5e28c6d15a229944098c608cc71544427455584721552330ca6504ae2b4230dc3c5056e0e5a307cbbd26362e2a2fdc2f70245162647e85891886130461b4589898a132c617454f8b3a162464b43d785e60f92180c5fb169103ae3d387990f4a1e4407542898cc212020dec0ad0156094a059c60f132612fc4c8406980d20c3c03481bd051202ca165c31f27050a267008269012a1e643d387a50f3e334c343812701f647f48dd820188b214e42214069814e080425080b30a7a01a2075d27d053d01a6059809304d21e7c3b580eb173e0a24075806882d3063c0b4802880d302cc1dd8093040219ec5d08ba312721ecc2a78ab504b62d045cb8b99098a163c95088c5119248844738069058e18bc34b428981d62e8c07580b301262e7c5a08b8f17160e7c37b8b9704022e842628a33171503ae059809304d21e7c3b580a7060e08040598bff012622b45a080b30402029c1838c6f18d21ed429c809307760b2c34786630bfa03ac1838c4501ee25542a78ad308021e6462d818d1762318c5ed85750fee1d6c14442cb8c3618941634201816614f405980a70f4e1e643d2879f126e08049fe874d0e2e0ed41658939252a387c3cf87170d122022165c6850d0e1e7c9858e35063a0a1c34487a70f321e9433d830513aa247c07b92951c3e0cdc4d989cd07d20b2c180883510b6484c1eb89db03a6194c4be493189de14ba3a6c74d0776)) (q (ReplayFast.packedGroup 6 0x75c5e48c5318ca1b4c1034231976616145e1420788ba46920f7c4c308ba1b3c8d2414f81de01e403b80690cde1a245d889e313aa27844e987af265e17ac2ba89d713b61b243a08767121221843af8335139901de03480ef00f21a2434386850f3219bc0a7807714d629a452e89250f5e29045328a5b0c0609848eb85910bae230c44487632676298c22d835e80ef053c03480790cde03bc34486870d0a1e6433d81ef18d6253c6368cfb186e2e7c4a5894d1886180c20084c304ea2f1419a86cb00ee304c62c83ed0e861da4484888f0ec64cec630845b09de38e20f7c14f04ba01a403c866f01de1a248eb8f0303de1ed467e88c711862314452888911de0cd4103823117762ecc2c8874311761d9a118c3ab04ba33f446288ef118e23e43da823119520fb46054207840e2f2a1bfc8ef279d053e5d8814f12cd0d7e71c84ef0a85053e03c80ef0d121a1c3428bb10f3227744d789d5123e278412f8cf119fa180c4618889219e4cec22d8e3909b213bc0a789d8866b01a407783338f320bcc66142598b2e313a118c25d1a1e33f2103c7b50f3219ec91a8c4903c220bc22d85730ae213642ba8c550d9e34920f7c25d01de01e434487990cf631ac6518c73188e2ea461d81ef0f62164422d93910bad07be6358ca318e62f2467b8c3a81df01a4077866f00f106960628b5c81df01e43448f21034a081c0778a5d144a1d341048a5a81df081c0d280ef00f21a243cf8a6b14d229742e080f1144a096449281ef14ae3c243a181d306660ebc9bc8230866729ac3a18a250f5e19ec11893390dee294a118ca6b0f5e240c3b6859d14b5081e0d29254834f031448541a580f21a245d881a51e0625f456a8ad715962ae456486cb098605e437782cf2109069603c86891e42069c1038f030d3206941d58bbd1776031426186ef10f1069603c81a704621ebc781820704ae1a2434386851e421e6419986cb02a20fe40d24333977a24ec5dd8603018a16742618ff32036242c1e28bb3066e0f8c0f585b484db49647f9810f1f2908c6781820700f21a247908bcb1892054461e80c5098605e47e14209818a130c7ff4207834e2ec478182051366054471781a4840b278c1fc89b283df1a1c34287990f22180c8ed83311bca0f8a0d3c079206631cc7818bc907f21a2462381d71e42069a0ebc4c31875069e7ff80c5187501de1d586f5031201da0d2c1790dde41b20c2c4cd098e32020c1d1f51c1503be0778a65176201e43448f030f32060c0778c6b19f62f1463686cb04ba0eac5688151288a316413687a70f4a212c5fe819f243230dc0628209051202e405a825281df1e645d880790d123c0c0c1867b030a1ed40778a6b14ba289452280f1098e1b2c40686c5270e295c4618a63111207ac255845b262103be5d880790d123c0c0c18185034e03bc55c86cb159205e437782cf0b6e164484740ef80f21a2478187991762060c33d8185034e1ed4515880b01de0eac5de91c1105e116c5dd845d178604660f5931081df2ec403c86891e06060c0c28a2b034e202c46487f3118616543da910d1a1210040778bbd098e04641678aae823316ec5dd80c5023228340f781a5100d069e5e58c4915ae131c67a8c54830b28ac5e48a6915aa31cc65f81a71529060e4ee8f1512fa278c4f08f79136501e67908bb100d21e9c3d2820524f20b540eb823100f2290c13385ab0442471409d8275040d01e612e82a10f3e1ed43908cfd118e230c45288f9116209d46dc83ab06660cd44a989511872314436781571a8e162c38f8a3d10fa1e1c37985170a2a08b40c1818500f2181c26c86390ca6236c63187c708ca156a19ac3ab04ba1c8467e88c31162231c45287b5061a51045c88b950d9e055c476858b147a316c28a818109b2194c2978b9d086e1d7c5cb433384ba1c8467e88c7109a1e640ef83e3063a0ccc62883ab06bd0cce1d5825d19fa231c426835f288108c60eb8bb105aa49e41188f031b720ccc76587af04ba3e62199cdb904ba481c93c4231976201a416a81d724f2290c1188ecb1e0636e447e833320ba20ac6284333976201a410282d503ae3c0c6dc8a4324f23c841188ecb11fa2bb4746879903be0f8c19a8333040e0882199cbb100d20b540eb8f031b72290c93c82311d9623f436587b504ba15d496a88c7118a23e44778d0a846309742688ecb19fa231c46288f911de09d46dc83ab1dee51020ebc069040a3c845d88f0323e2075c52182670b56087c11081db040d075e5d889df1762274c5d88791040a3c8493c8f031e2a47c423089cd05aa37244d983331d1a0a843cc867b0f3e26bc48e81d704421dfc8e58a9b0c360e4a0ebc25f099633f446188b11066231c47c88a50aea16a41ee89d713b61b3c0ab85171a8e075c3a4871f147a17a4303855b046206141e6846306fd118616a89b30f32077c1f189d3063a132c1eec25f19fa231c426835f13ad0cce54e8a7a840f09dc0bd42059e422ec4034879124f20b54230820504ea36e4103817918a23bbc1998151187203144fb8fc286670eac5218a792596045c67a420797620b5423080691e4209d46dc8eef02a205e41868b95241203147e1420597620b5423092790aa63c841028db9040e3b2c3658eef02f21bbc6288ee71871081e93c8db9061a3b2c77786cb02f21bbca208ee7172908161d78333040a) (q (ReplayFast.packedGroup 6 0x1e7c1e38363072d1e1e30d80870412154a3b6c8930fd11c7e135923683ab054c22e84db20f9074e0ea81d3162118965958b2f161e2414596438595422aa42608aa2846b189414c41bb8ba6231c0dd8749046906ee4298801054e0acc0dd8a53070a29820ddc1bb030e06245fc423597fe299c11a8dc6870709941c1821e86cf0d9c38f47698f3e23ec47f8e2d072a1894937474d94622c245808a9f163e2c2c58e8b1507fe061c3db81d301ee1fda3a4c7b71236175a390ce0b0a851c7e1e381b50a851c5e292814a8e2b31ac1d18bfc8de702a4a0b46c5a5663a1a330c50b09fe3eca30dc5e90245183e17c84a68bd3082494945d9a0aa417c282905a8b470e8c5a545858266141c94d455b8a0e432a2a9c6250535129e15684a68aa31544288850722b915468a385092281147e28f8f6f1ee214147ba451f8a3e14442838fb28a3f3eac2848fa68a2f01045bb45158032376a24ecc6906162e7a232c0ad01d1118e3db8a3a88c3237401887dc87fb00dc288922e82931afc0a443cb87962b421eec9310b5d08261048bb087b3378451b43cb98260fbc5b0438784f200a21c1c21902d63c5a1bfca2b0cc10cd661c8c4518c646cc11a845d20f90cce3d387a50287050c27b4325a10e141483a423594ce22b4569422d84ea19d2104c64d0f221e7c1de81a483cf1e443cf81a58dca1cfa0c2c3fd0a85058e1d793d282ab4a9c0f39272829f053c249848922c5053e8b9848722d104663a181d31b621db2078c5d7093a03be44388c480f32b8c94b8cd880ef1864669401180ee14f432c80771e4201a43cf80ef0d0e1a24337814f00f20ed4985831d1c6a03c413b8011129e33ec6368ba7254a387c35a83370cc62f1436581190226045c04c8f6882331b2c6218c130e860fb41c38aa4802301a403b80ef0d3201e41da827701e21e7c34481930cb21a1c9858e350a72053c3378f2123ae3c0c00881191692026419a411987960cdc0b1860281e301dc07780790f3e01a41da930b029e19bc4ab92a51c3e0cdc11a4079829e03bc03b8f2100d209d408c807901e22f141cf8bfc81e319bc13a807923d21ebc344826123ae03c41cf8aab17ea2b042c883330bae2fcc46283ed06fd03c629c80f080f309d433786890cf601e467d8c6d178a2ff462185c102aa08b460941558d12310c61b833315a20fe4104407984ea19bc344867b04c2475c0d2818515560554199807882ab2b040aa8acc834b09847078bae823303bc3448077188e053c0348c3b175219ec6358ca30cde31cc3d8859104c2175c46188890956117422d8957254a09d43cc8c65034a0c941998118834b06542778382829f03bc34c86890d0e01dc3cf8099029e0ed42a892890401053e8198f0301de2ec4542814f13ba1a2449589c0829f2ec478189b281df196403b8bb10f3e49e48df8a430f6a0f741ec83b50e2e064c985855105261a3c0d284631b7203bc2d187210d6a0264230851f1dde074c1f5814f282a30e2077cdb91486098493c80ef1d95118e5d880770cb20f643cf871705260ed48df8e1f0c05075e247914a834b19641ec80770f3e1c5c149868f076a1544985819307ba2ec493c8a43237e273478181a51366278c2d186b50132075c230c7a70f321e943c8826324f61dfc0b691bd041a4aaa1fec62316490f765d88077237e19643cf83d9076a1c5c9858337269d0f665d88077237e19641ec82270d1e1fe4311809907b74a2422c43d980ee2ec48df8a431e063a3493c83d91b720e7c13086590d1a1c843018fb70f6a3bf21eccbb124f23a3437b8a431e0626cc54289d31b3a20da1c3c7990cf62164444921309560f6463043358d121e6433d85bb04c21ed41c383db0d96296419a87150bb2230c444933917223034200933b18220f6622d83d887b71ed413086890f3219ec5d28c490bb220bc461845b111245441ecc1e90ae50e1e3da85bb0c1e4d2a19acf9b021e3fea11acc6b18e62f249118261182e1d0c629858d0da64e2203cc6cb046a2fcc5fb83ed0e8601e211ac7b50b7605541168c0e830b1ed41308689180606148f486f7046a3152192c32518ba063460041638f3219ec2dd87b5128e250c488895912721bd43a0816308024972078c2610f6a16ec34487990cf62f045d78bbd066a1bd40c683ff01e2116c45c8bbb118e230c22e88ab100e2f0c29081d11bf50e0e33d879f0a5e10a4629858d1ce508b61f6822c864b31ac6398bc924460c943d88c171746317460083fd0e860c7c37c88d511b2214c42d83d9070d08b63a1822c86bf1ffc4f14335978a20bc5de42319d960fe477740ef8a3e0fb43a180ef218d08b61fe86f7073e0c7c3c5885710be07be1c1822d07b5075e4be83eb03a62af44eb41a5976201dc4e689b3148649e41f68743034a240c934858d13ad06964e687b50b7619ec99c86f51ed5053e13081a481df1b2403cc58d271101de03480790d1203bc03b866f029e29ac5348a5d0f5e4cbc2f5857504ea291419a8dbd14ae0fb43b8890910c2296c3af8a62829f053c077807900ee01a433786890d0a3c8412e85eb08fa3c0c19a81d7187a30ec5dd8c310f5e23b42988c3283af1bbc0eb81ef04ba0d7c26182310d96469480f810f091e3ebc9ef918e846308c45c5435f8f5e2ef461f88ed040f14c462041ef9796312462a81ef18cd075e3778c73188e) (ReplayFast.packedGroup 6 0x12ea4d7c6750cee1a243dd874f0f5626263818e8a8edb00cc2e085bb05ca0bcc7138eab0d2a044c04f81f909ae1db4065496d8bee19d2033c5c10b76045c15984d700ce18fa4a9c01f02ed25462df85bb16d9253617280e6926324448ff841d0a0a24c24a5c1050d2a135a49bc5bd0b7616a497a8c96920717042de8902926336546af93e11b0924be2e085bd0b76157c78f848711ba21944338871112611bc26a84d3014202a408286911b3e390c17a80e70b5219e2495c5bd0b7e16ec6628531199d2476282842325b6246e2de85bf0d46139247cc0b10051216e1098b76814b071c2784009814a00246f485bd0b7e4a247758037092a124c2438da51eaa3c9432e921d01624fa47a481330a0e139c44f886b0846181c7ad82f70086173c072885b01d123b608888c891cb02ac0588824814b029447288ed1eb502964728f5b11221f244888f0b014a111477548e591f235642e085bb11ca21d444a811709a9239647c8d59014a3bac2e085bf11c923e60528eeb11f211547ad48f991f222443e480a51dd624442248f0a922317042df93f691f323b422b8f5a91db16ec2e088f8814b029475280091bd200dc2e085bf0b7623b421085e10c0e3d6c225845705863c2c6ac9293085e369443a8111112a1352476c5c10b7e16ec43288670f92224c26986951eb6112c22b88ec814b00246f480370b8216ec0528f5b0c0e242a052c0091bd200dc2e085bf0b76112c22b8f0b1ab201540d7843110f621d43f28895014a01f418a84d2921710844338909912623e2481c0a108dd23fe0fd85a091fb16f42df813309cd239622388e491f31a5426948ed9ab2239678588df80aa10c2004c009259e3baa033c89511bd00262e085bd0b7e16ec02388f91b4a239447e8f5b0c0e23b46ac869509a6224444987c910e22264433842100060014004846f1e163c942098067016200a40a0813f1e9239e435684ec91db23f47ad82b311d923f647c8da5008e0bdc14085cf054223b46ac48f991fa356401a8495008e17042dd811309aa23e444982c510ce4dec7ad48f9806a12542e085bb11f123f601a8495008e17042dd88ed02220a8447cc4d5112e1fc414082e505e6508472348ed808e00c42e085bb022e23b403f800b00a6385447c8da5092a135444b88930fe2219c067863105ca3d6c15d828091f300c408b88ed00fe014c70a85c10b76239426a889310ce18c47ad82bb252523960238493090e2392476c0470b8216ec3ef889509aa125424984871b4a23967aa8f2505ee085c97448d985e64e5a46ac2ed079a0be493048c9805a01fa025c04b05091ede3db85d6825f13442648bdc825b04bc0968131125d22ee36f82cc917319ac30148ad8dfe1cfa455c0191b6d01b6036829e911f1b246d5487d8d761adc3d5487999162f3c3658c8890d3225443447518d621abc3d543e78ea20f9a290c153036e481429048618dfa1bec301485f8f7e4ad437d86df0e7d0ee61dc930090bb1f0c34e485b81fa2392429c6890f76099497d44f39d2235cc24a8e80889f03f4227867e810b13cc2b94083810a00040414837906e2c7a426d0c713ad212e31387aa907336e44d9483796020c344c7454986ce464c2a4483387da303a415c16f0441204e0c981ce86cf0d9c8cd48118476090c06e88d71ad605cc9de480ba5ea284c26589ea9007064c1e447b3801e07c23c3c64902cb1efc34e415f82ca00140af472b8bee196c395864e8367104c0d94769959630341f98c488e9b2a7c68f8b228c4b1edc3d88c70893b127458e461b85460ac485c451785ae4a0a278c2170a2d0f7612e91f6870b1ecc53c43838e9e2dfa1aec7051c590cd6382835c86031d3c68a42098e162b1a0f3c62b100506660cc84f083a709cc6c941bb962630ec1d18bf48367188c301410b962630ec1d68a5a81db03b43be861b0376079c043809504121e443cf93cb0aa6150c56388fb0f3e082430d809501da021c3c8877d2796154c0dd81e70a862b1c046880b23ce1b8c3378f1d25260dac17983750c6a4a9c46b8301059a1d342c48ff322ae44fc89990a903fe12641538aa081db202c179820925261e643c8877f0aea19bc30d81bb03ce3c7432c808d012a1e7c229844d0c6a0f4c1f287690f0e0e54180838307ba09ac2d28531193e049423e822701da13d4085915921be44fc8a990a905f214145cc410b80ea042c0a681b303a631148d98c63136230e20e9c69506163fe48a28495172906ce1c28a311612074c12b818703720ffc3fe81b311621704312410b86ee0c74085833519a20c2c2a88b9882170e145188b0903a6095c1ff810b16622cd42a88cd087bb1e7c1ca87990f221dfc2ba8f1d0e9a0b341ee85428e9b16248ab90a9054e1d320f3c45703cd203624c84931fe506ee0dd866f1017186c104808d05011ffe5b48b71098a2dca3fbc0650aa51fce2cf87dd917a21a23dac48d20251e2e2c38593199d17a6284900a8377186c04385e9039a08243cf81bb0a760f1c2a983631ae90d9e8da8507212106ee30d81cd04121e7c3c381bb0dca0d9a0ddc3630bd2186c31a83d306020e0c3cc87910efe1e2c2d783b30a6e11340e682090f3e06ec07e84b9059a157c36041bba4e61e643c8877f0aea0e6433d874d06fe12742c481ba8dbb182401b851125761b723c5c7870c3617a41e981cd0412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x336c05285dd0a7614f466f8a890d921b3c6708be925ea2bbc0a9846d19ba133c50480fd01da12f4226844b0e3e345c6f1813b1d7111b607185bf0b7a002405285bb19b614ec66f86c919c21b34646857508b6000c2b2844508963b943379403092a11b22b2c5bf0b7a17046589239016a14fe32e84828a6b28443648a0e8a6710542e085b90b7e31dc6418c9515ba11dc36486d319262f44430853f14e2054c29982cd097a093c3d54533845616fc360831d06622be460d40e380121974071847d090602d42de85bb0a6214dc21b9239199e16bc64b85ad19da12f467586cf099e202c0768bea89a702e424144b18f1208ac119878523f1109e3cf84b10a5d06561d292011811038e29884d308f20024001865d084e15942b1855f0a6a14442828dd71e86344420a85b90b76038c6ca84950a6647f4338877b126e17bc3d58603096206642978239032a01840bc80ed24823522071c217008216dc07180fd0a7210dc0bc80ed097914d626980030cba109c20c84150b7216ec64384950e0614d43138d9e8e0716ec2018cf912f61fd467f8d01184a0f346814535882a19742dd8427190e1254269855f0b7214d46ca862785ee26ba29ac4150cba109c2b180091236226447586a30a6618242dc91fd0ce21d743bd86d50bde1eac38780110c9d134e00480030cba109c2b1855f082a17042dc85bb243a134c24a8d9f19f23654299850523fa19c42d28caa884f14c421344d7802e307a213c55f001214d426b842709a5135e29a80090006157c26b86b90cba105423c86268d734b3c2288f430a12378a313c4370a6e000c00485c10b7e3b9476d8ecd08ae142469b8dc300aa10c443d87e50a6614bc124819d097a010478e8d7f054223b2213c65d082a000c2e085bb0902487465e8017099e109c4fc8ee508ae112c29988e70a5d14d62b1865d0a6a157c20a8437247209244c4852e8a6b000c2408017084e3b9468384150b7214cc8fe44d78abe14c426b45338c3a1c0c30144d78a6e17042dd8cab000600243c28cd50a7210dc5418e0b180e243494485bf1db63b3448d940d2415134e2e085bb18f616942998c7519021b2463f44bb8a4a157c30685fd09e902962de85bf1989000e944800280cf1974301400380ce002405284d3092a124c17b8003097619743028d990a6a3654282891d123600c426b889a8a6b157c3068017004602d405c8cf90b7224ac27b85110a52357c12981c310b5134e2e085bb0a6a00c401a82f70d2a134c44887c91222225229ac0090c0a17042dd890a88df1ef43bf40038c0a17042dd84871216121c2e085bd0b76000c237890910fd135e44a88731221135601a88cb120512ee30282f71b16125401a84d710d21082052c0090c0a16e405284950926121c23684bb1e32343426a85fd0cb6196432f8e311d66189c35c85351e2614443bd8dcd0f56149c93a45359c6217f430286271e261ae42888dcd042e13c493a85350b6d1ae63028e310c4e3c4c35c876d084621943e484f912221494778476d806e4e746e646b99c62397c8f583cd0b7e16ec61285311845189e282891d123600dc4518dcd10924e744428e5e89ab343430285b90cea19dc3dd875d1d66189c34f86b910fa1af478984d51cbd1ae602e86b91c61189e33a85c10c4e1a24343805d126a0b9c71846278cee19d43dd862f0d3912ee32e86750cee010c429446d8b72362c67c8d990cba19d433b87bb0eba1dd46bc84bb08da189c3d58a211ad21ae617380a68c4f1a7c35b86b91b2a35bc26ac505069e246c36d88a111e112ee3dd8cf90b7216fc2dd86870f56189c38384bb097a02d4241860d0b4a36542828cc6897717042df85bb08fa1694659446d882a180a052c0090b8216fc2dd89510976029426a84d3020a1a4433a8f070ca217f432e876d01ce11b40618ad926ca2b723b6c5bd0b764bd41808c9688db18142e085bd1b1611b443f887110e6219449840a58c0a17042de889111261f2443888671222108446e91ff083a00ac00180350a161414237876d0cea029444a8853a5d202c490e885301c922566c2844d1a3502966c58f191e2635040528dcc8edb17f432e8f131de24f846e644bb801218142e085bd0b7619dc33c86510bfa197434884d31122224c3e4887110ce244423691ff083a3bc46e6850527c23c4a033c62f097635fc033876d12a20bb4755476d89163b4c32e86750cee1eec34e8eab05da029a033c4bb1afe019c766891110ea225426bc5c10b761a5408984d680cf12ec6bf80090c0a17042dd844d1a6e044434a82b300ce135c38c88970eda3a0c3f28dc3282623240298dfc89770bdc31784bb129619d433b87bb1362486c2e085bd0b7648741808cba93631a442e085bb01ce041426b889110e2017471384751da6010c97444758b8216f4054865708e9252e2e085bd0b76194432d865d0cbe3b4c71380a908ea21fc439889312223b344d8894b01cd26c64fb8301136127de2e085bd0b7e16ec66d8437197526c62e085bb1d56330c4d8843716f233041f88c20936316fc2dd8c2717060fc467344bb801217042de85bf136219442fb865b0cb2197432f8ed31c4e02a423a887f10e6244476684bb25ea491449585310a7633843648cde8977039c9cc84bb139314c422149b18b8216f42df86750cee4bd407393cd0a62169465894030d12) (ReplayFast.packedGroup 6 0xad6006803f0f1a1e4400186b300f615bc12184bd0b7e16ec21b8c8e801b00fc3c6879100061acc00687c30f7a348a03dc5bf0b7601ec62c85db007d003625b800d104901ee01f80030d661e443c78045886e002600484bc807f01ec1f38003008a1e6401f85df046e08bc9c2856f0d660b32117c5bd0b7e315a022c07b07ce16fc01f85df279608ec25e844b0d3a36d201fc03f0efa000a01fc5bf007e01ec62f403f87ce01ec01f80450dae16fc5674045800608bc38786e70d5e1acc358869f056a1bbc1a285bd0b7216fc23687ab1a22340409c84ed1146212419383f31a0500fe001822f0e1e1b9c2fe83e700f616f42df8c8d084e479c00b8045007e1114241871f096e282434484cf19b9109e2de807b0b7e3234001822f0e1e1b9c35786b10b72109c34487ab049e341c2179403092a33e2213d449000508be11783e780f616fc2dd8c58845f01ec29d85bf18b901ee1f3807b0a6216f42dd853719d901ee2dd85bd045e0f9c298843701fa284c29c80030d861e242de822b04661e142dd8a9300f630241d2811715cd01ee38786c31c161acc0a486eb24020e641d78ae700f62cea1f3c22f07ce109c29383e7045e109c37f8797049e16e400187510486384c2b74427849e09242dc87ab086e14bc2b384b687cf1e7c1178249096a14bc00186b3082e0b32117c477045e0f9c21b84b9097a000c23c84270d66019a23cc74f00060904294877d0add11de0018537086e48e4a24444184720862217c46d10490f9e3468441097908be2de85bb0a6214dc21b9239097a2eb4675830b00222cea033c41500cd01f60f28028801b090c2598572800716f42dd807d00063182004c2490a5d000e0068003001210bc1178565096e12e43cc82430ae508be217800d045e12dc006842f045e105c03e868907ce16fc2dd847719c508be11780030012112c222844d1dca354c304850b125e3d3a23bc5bf0b762c6c50584cf191d10c63a7857283d707ac98c442f80fa0e0e2dd85c1188508be03e800d070617042de85bb1956333c4ae8437045e35441f3c4ef05990e0e03e85bf0b76331a03ec53b0a6216f42df8c570a62003400485bf070601f421743838f7a0e0a03ec00d00fa0f9c2188ed309263c62218c48709123b7a1f3c00d000611e203ec53d0a620034001800900fa169421883e708ee11e68dd84511b3e122c78f4477801a000c772844b096e11b634491f08863002403e800d0b7e333466586c708da1114218446d896e2c6c34489fd099e3322218c0030012112c22685651dca24bc6a9442f992632543648c82870716946ff838287cf124c2828495090e144478c8d8b1b9a13c4789422f896e20942928441048615cc071c7530eae180a024c689104900360718531001a000c00485bb07ce3d3c0248ee50926142c643404987ce000c117800d00060f9c7a780090b76125c64391e70a1e01246f143e787ce16ec61b43e781c610bc2498497086211440588e8728061974683841507cd10c62288d7e885f114400680e3082a3b7c24a8d990cba500c90e8d1307cf16e431340e3801a105400180090b7a16fc2dd846d01c6323c66d847708f2331c21784b108a214cc2188ddd1dbe3cf424a84f90ad205046cc805d008200a46798e3d1cda16fc2dd867107ce309c1e68ebe8a6716ec2df8cc70926125c2cc85970a0235fc5788ce71db601749a284f91c4e3aac61383cd1ca912c60018f4f0926125c772822fa5a2367a071c5bf186614ec23680090b7a16fc07187c30f7a08bc258816319bd12c62df86c918bd08be2de85bf198a058e23b867081c716fc625800d0bbe099c9e5853d0a7611b400180090b7e10bc0718a0f15e6133c2cc8ce91e9e192c11740e38bbe08e42de85bf0d921b3c0718a8909622a42071c4150b7a16fc0718399075a0e945e08c5717f22c6423b835d02c61c24301442f8a1e10bc2288f4e88db003400485c10b7a16fc2dd8cb1196611b465b8ca70d9232e43de84b18e9e1dfa236c5bf0b76170429d8cb2886314142288ede885f14442878ede81c71e2411582330f0a23a2052c0fd097900360718003001202942af85650d7201f4006867f0c8e192c21885bf0b76331c4fe8ccb166214f42178a7e8863157c35c864b0c8e159403e867f0b7e16ec2188bab14160c2459944318abe15942b185750b7e176c29e85a50b4e14d4299822f0d922ce4548842f80f60eb4258422f845e08ac11985bf15e62a3c59b8153018a080c03d92de80fb17042df85bb196614ec2d28ca7196e1b2465c400d8012000c052855f0d72115c22885650b8216fc0068edb1a923bec304803100aa10c43e48865084212546ca82f7242900360048003014a157c2b284770d72115c228856301c610542de85b90b7e1a8c236842f10f621dc3f2889f123613b42828509000a003409581391a0e34dc6e18e55022e01f403f81a30d9a190c2f785db0a851b3615084571a6e180c32786cd0e7a37f41548e828d9b193c14c829b0a820cb4a1e446d9d9a11b469e442f8b8216fc21784310bc2000402a891d1a6d1ae62b285c10b7e3c147a186b908a63b943048505123a246c00086cc8d733d0c2b28f050b8216fc22c8d530d72015448d86cda81a10c22b2c445089a112c6a98ee51e8611b6018813b8c122472052c0e3000600242e085bd0b7216fc2dd8c8d1962)) (q (ReplayFast.packedGroup 6 0x4d409b880685c724e40848929082a105c71c8799082612dc4a180f7128a1e740f5893f004a17fc17181e10b8a169c4a789410b221ec42dd87410802008405f8215042e180406e891f110a09840c085d725f2230c4628807110e0f3c24f91010a0e4102300c5ff0eba19da217c75d0d2210ba2d3c75d085e042449489451282169c4a4875d0c02105420b892f12861174298853b128e255c37384db0d92469a0c3c93d030e24923a0c415082e1d0c3a047458b2a096c3d8874526a64b52084c8b7121a22dc3ae842f125e250c4468945082e10540f5893f12721a0c2e089410b3a247408448b78eba10bc209841511f2253c12d87b11282167449c8415082e250c2ab85d71186231444488ef0ec625240f5890b127d22364a489410b3a07b43ae893908ba489445b888d0ec6130c260891f12aa16d49e6492f8826105447c492b8b4a248e20a84171d5d2486813810f1f69247620984170dee1bd449e8e0b128d169e2d388f2921b14ec4ab490b87e64f3a3a0c93f0e8207ac4a4490985ee0392481c2410472087247cc689096d23ce0f0938491e3247c4998305127123b683190690a8e419a474c1db02d6087246ec77b0eea1eaa465cb950612274a27dc87d09f522a62bc85930b162ba244bc59504b64be244ac39d1611224e32c865b0f55224607b86831b0d22160de8e068da71b4c442488f8d661bb2442c58d045521fe8b284991ffd11ee07f847a90f71b7c301487997de13344df487794d60fb452b4869862a2c5a42dc3f91831108624a8035084121661b88a8c90a700ec0e2817a90a32e641858c5090531efc0ca481f97320c244eb481585d200d408994209023130c621480b91e62e8418489de813700f413a809a8fbb455c24a8ff88f8301a433b87bb0d391ede15390a881a30bb406847898f1e1e7c34e447b88f620923c2c18918f24f223bcc68916811db607e80488eaf096c2be85d68e3f0e8c5d7415fa58e057a0dac70b03691c0e21b80a48dff0dc41b5920087070be41c146d7913213aa366c6b30abe13ea363d17f0a2245a21dcc7010771060e0c192008d7317f4376468d9572499456246278a161f2a2edc5c7267d1766293870c8b7316645a34597a72a0f8c3aa86ec8ad3099410e43ff87fe061c40a45658e0a0e541cb832d0791158e3aa8ef88aa34d6c0914235846a185c34e41ef87da07ba29ac56109e914ce2a885d889df21e44478bd88973250401444b394b62fd41ce8bba83af075c7f78ff3090e3fc20ebc1d7227e122c89e41d7892a075a23bcb13172a0c2c61c4469874a2fdc3648c02888f17dc327442f8bfe19c2213c32b071d0f9e9a48218870738ac14640d1806607e406842b59d520e0c9f98e25056a0b9c59f43839d5208f412282f305ee389415a8d7d07ce394c6bb8dc104320e0a1f3cd7d0182100c11e8245080a0f3446a8b8d10520dec40f8e8107ce48f46e0821903f22aca1f3c0c105820b0c69a835b1dc50e0e0fc8ab4856b266c060423395b6322c2ca8c8684373cc41c181f10d2a1e943c9869d043608cc6a7803d05020ae470682b500ba38fc17c8c9116850ad611f879304a21e94798838303e21a5434e821b1b36049408984a11355086e1c1833b000e07c479887a504a21e4c11f82470d3a1a5417b81251b36086c760811303f2261a119c383000e00bc15a8075046607c479887a504a21e4c11f85c50b921a7409386950566045c4fd8921124601fc50a87db0f8e11a41f343838706115c6a7438389723cc42598d9b0226111c7708035085e0e0c43787f1084e0bb47604383888e3b842598d9b006a10bc46e841f0c120e0c7ab925f247611da25cc2511e6212cc11f81251b36044c2238ee1006a10bc12687a105420aec16182c5072a3a746a782b500fe24b43f2860910de3d5c20f873307062a12259c4471dc210bc79884571a9e0ad4018811725264d6c1508383278601fa217cf31092a10bc6cd4455808e0a02223cf371e3646ec2238f011e62128c128823f0b92366c245812508aa27946a744b185e60a0223cc271013e1f1a1c1c3831eae0dd492f84779bbe141c79f446d89962de2217c5c50b92121c9158f1a884f033ca1080a11c7e02ec78d43e79e6e3c6a1c1c5110a0a32646ef431fa6ea237215ac5c70b92014c02a8982846704cc0988e6f27523cfa117c4cb0f6d08ae3d88cd683df0e7c18f86f70e8647cc428885903dd081e45988a883d3055c12f81b6834f099406e821e832b4a9434e407d9022499a001c07d000617042df820682c716940bf407d80060e0a03dc1e900f900fe01c88f8801b1f742d0400981c6019c2b84003800600fc398800d00121eec3734009800600fc398807b00121de43e24045808a150a004c009007e000c9c087771a4501ee004803f0f861ef42ed8163270100260d3803f00f608ac2de85bb0b7e336c1cc87910f1e10dc29c8009152605240ca422b80f600fc3c880030d861e242de822b04661e142df85bb034e336c21b8539097a2a4c07e8ae7022e284a0d3c07b007e1ef4387800d0dce000a03dc03f00f616f42df85bb19b61f0466f407b8a6200fc00185bd0b761cc4676400d807e1e443c780030d660034022822e801b0ad4006803f0f1a1e4400186b300f64efc2d9856f046e090c25e822b0f0a16fc2dd8777086e4bb46638ce715e2309c5058599034d) (ReplayFast.packedGroup 6 0x91c0398e5085af0e6416c83450552011c4a187a1049a12b414383950d021e6c1238ec9068e39ec039c13f27160f9416b8029089601ca154c399049a12b41a282d90d0208fc0e78941128a356c49d82a9146125161ab83551b7d250611f824d068a0b643408399039e1e842568287072a25024a1c3990f4209342568287072a0b641a28681047e09fc99b81cf128319348e944ad868a0b64256835706aa36fc49e8df8895b0b641a28e17127a12b46f542d9800e0d5c1a982d90f663b2216cc00706ae0b64256c3531d910b66003834906a60d141438399128239443d0824d072a1e943cd82470d6a1bb419f833d00320f94142828305b221ec163844d0959250637586b51ca1203e399880e927f0d4481a493b9d4e24ec6f5493d857648ea49dc1af1ab524e649c80370062348249ccdc5005e34e230fc5c70b92187c2214937873a2ff249ac63f0675057e01b815e863f1cf46f9411182220c7a499c87127ad24c6126823f0e664a1422b81ce8257171c2e2812b026613dc7a5492f8d3e1a8c352927f1cd124ae39e83c8925327fc2c68a1692473c8c75a491f923e325c6508581190d242e4858923125215dc618492992161714642890b0b8a24962bb8c349247170c61b491f923e16342bb8c9a923f322c2bd8c84923b06240f545958afa2b942bd8ade8afb15f42ca8c9a8a8f151c2818c8492332f4c56f857715b524362fe867492173cdc4858489091a3b6479b890b092212248dd8d909217242c788849723763632028c05300aa0142485ced509263c42482c0151aad1bee37e86fb112123e62d293ca91e700e49b1429b9a7e368414d48f18dc2180a460c7870c923a2442743b9901e04fc8e6836d077205ea274c1330a0e13a2401c803072d22ee0da83c48e6b1cd4375463b8c764f9c0404073849a0944039406b80de01aa425c26325220862414c28724fa18843d94101820200a23c8c0d301b2063a086c0af021918fe161923c89d704cc2754303815a0c0a31ec79f0f221cfa2cdc1670b35188e31f85e10c790b86311884a840f081c170401b803620a243dc01b10f5002600d8008807f006c01f48b9803649b2071c01b01c501ee00d807a87cf006c1f341958036065245bc01b2691217e00d885e90c3006c43048b380364c72450c01b1175224600d88b8870f006c1c3488d8036264a0b4c01b02d10b3600d82cc8357006c0d545b1803616c22f9c01b0be51fe600d87f89117006c9de488780364eb2030c01b00c1221600d931290d3006c95a484f80364a92422c01b247d088e00d8222906f006c90f4815803647720c7c01b031d067600d819c8053006c01446038036180a403c6350179074e09886a503a51a2e06083f704a519f63cc869c826b091409a425b84b619f2313c4951029135624784d48a6b1aec29a44278c12189a0f2c197084d02160f2808488f71a2c23d4003800637423c5c0031dad1dc60018d448edf000c799476780063cba3b1c0031cc51d5e0018e928e93000c71b47418006363a38ec0031e1d1b660018f288da3000c79c46a180063bd208cc3f3023119f63d88cac8cc71c1433146538f621c7230cc2e7133d1856382884e8c0316643c545ff83b635aa07ec0fd104916e60018eb68b4f123c01a8e04840f081c482459b803609a40b6932b277a034c09045578ee21e043b7451d84ae484436c451b80363b4406c934880fb006c03e44e18e4e1cc43d5405980aa186415280588973134426589a2895b1bf431644ab806e28b224fc5830b36163c677445f87e62f2a218c80b106d10be2b9856d0e9e16da215cc5110d2275a20bc60908450b8637c82e0834b1ee40d244158c9a0b1a209c8710de510463d892d4880f45a4282917a86c31e5c3bf42e38cde08b2170c4db195d098680690210a0a409a11bc42b09c2496a101c6050fad07ae12f8a3c83ab181c3f68611253907461d383ad1791069e12f8360830f024c95440258d5a009209bc4c50cfa1d2209ac2470f5504263808390804f0b0491e402582720f34193884524a100862df85bd09d9006e09a80270042009400d8137021212e209bc413082a2c6a084c1d5129e16ec09a810912b224e42008415082e250c2ab868301ee069c4a481eb0ca6248c09b893f125215d44a281d1046e096c2e988c7118623144528889100e488425684ab0b7224ec0c38947031214740c68925127a02548f6814d0406123c28941878826105c7058539030d069e0ea85571286253c09a810912b224e401285ff0af211743b18df11116222449f88b311860b8c494934503be0b840d3826112890b8e46087810ead098620884152302105c8cf854503aa04244ac850509b6141c2d791a5128e41ec9ca8537101d075609a810912b2009c00d8413082a105c4958941129214f4298894516364bd44928177128e250c0ea8928826b04d48df4137882a105c21841358212256433788f0821310bc4aa85a7021224bc2ab41098b4e253c4a0842f12aa0424494813511e6252420a892f276e250a09ac5a70eba04d42a285ac826b04244948949128a105420b8e390f32169c4a789410e8224e448c8413096e250c171813504c2097c48f8e01124904d607b86830b221ec42dd8401080e104420b85d71122230c462888911a623bc25586150ece117c35086d1102e228409a9189091e406209ac51b09da))) (q (q (ReplayFast.packedGroup 6 0x18bc003833b0066242c10d800f06e63a12007c0550c5e0cec003803300e6497c00792891db9003e00782ad0c5e001c0d78051005e02043f0872f0026242c10d85c30b8a04cc0ad81ed0fd501ce02a862f000e0cec019890b0772086a019c23f049a073c007804f24be170c2e380370c0e01cc6978d4b0556141c019854280e700dc11f824d039e013c2e185c700a20ab42a1870f24c62384353886d010210240d785071d31015602a890b0952086a02ac10705420b0c00382b707ee047c0f88607006e1064027893500aa014405d851102564a6416b927f24ee291c2fe84711e4e0574724405585420e646ad851100aa356c303801300e61a9449f88b507f9015635181330c0e00dc02780bb0026108c02a929b07fa219443788990ff613a48fd82570f09047e944811e83ab158c301411f820e0b0c0f8804f056e0fdc00382a1126a1e6c12385c50b9224e469c8051023e0d8c13a8e5707c604c47918ed502ba4cb4714415d881a09bc0548382823f4d6c69c8251002608fc2e285c9023e36040878f23137626dc76a845d1369041e49a92931216293c10d40d18c1224fa05dc2a701a101ce2e385c51a563d046a5405580be09bc099804f081617142e487ed03aa2194423865111321f1c275809d08d612146a140338e1e4dc42114013840e004c019925f275239ea019c01300e6081c485821b006639ec7348e5110b234ac02a81f10f6602ec1b98e5681770ab40278073126a081c6d9802f020d01560398935040e36cc0178133081e0d14161924f04fe0a0c72b82e5002a010c30f8d711cb607e402a80bb05e6386a05dc5c50b9211e43f38f230b4e3982019c01300e624d41a2879b048e17142e482a901760f9401986810586493c13f828312720b9400a80170032010c30f8341147e3c342fe8deb1e96369c7248d5b1dda102c02a8485026607e423c8f270fce169a019c79b048e02ec1f28013046e4a24003803307ae07c4039893502ba3d2c7248d5b1dda4a64207813304e2027c02892e3081108de3cd824701760f94009834502ba4d6c6d3415d80e60d1435a823681770aa40098073126a0d1411f824705e208641bc81f1000e013c0ae88590f660cf415080bb1a3a365c01782dd1b02041e303850701a3211c20440bb84a201cc11f885905e2047c00381f10176242c10d82c91a96350c050842d01a21fc443783b90c0e041a216c90b0436123c1dcc3731a710b2600381f905da043c179897282bb0bc41648073068a05746d383b9151a356a1dcc1f9006602847a58133081e01cc49a834500a20ee415b8e1704de0bb4a1743b980a200cc0508f4b0266103c9278eed2532181c247840910ca21bc25587c70fe21f54493437980e60d14161833d85e609fa154c01300e624d41a28ebb1b7e3b2420781330d6a1cd415482f11af602ec75a80a100e624d46df80131d922164699802f0d6a0d140f887b3009e0144156826f0fa6208c9bf8379067e008c46c42a980263b2435a8073068a1e6c12383e5046f28fc19e801905060edc2f6401380e624d42e385c505523d0411b800706b20ee46bd82f11c4609c400942f180860d141788284802717142e38073126a0aa47a08237000e0d641dc8d7b1d7604cc351840f03e21814027842d10320f5c699802f00a2004c0548a8b1d690f5e039834515190ee62e285c700e624d41548f41046e001c1ac8ebb02661a8c20781f10c0a013c1a280330772388c138809f085a205c3e9805107ad10b62e285c90cae248a1dcc5c50b8e01cc49a82a91e8208dc0038359068a0ee475682f300950ee62e285c700e624d41548f41046e001c1ac80bb1d6a02840198ebb03e218141a2810707720f5e5468d32877317142e38073126a0aa47a0823703e2014443387cd10de1f9443285c50b8e01cc49a82a91e8208dc00383591d7604cc20781f10c0a013c1a287c704de0fdc1c482b30c750aa61038e5106b236ca11bc34500e60b0c14180150c3e010c13f8681126a493c49c82a906b23aec6998ead1af63ac435185090c120154211886510e2226427484eb081e17142e48f2305e63ad471186570152123c3798271046d0aa61a2807305860a0c021827f05ca1a0449a924f127217142e48d211b8a35843048f2305e6373c6d780a9091e10b2039c20700e60d143cd824d048e1e8472682a91d4e39fc1ac8dbb000e24f41ca938b16de0f92154c073040e393435a83450f42093415487b3050e0e5419f8019067a0a143cd824707ad0aa64988073040e203c7264207868a081c1a68073069e0aa4003890b04361ccc9f542a99bd60aa419d420780e60d1410383511cfe3b24485943704350b76485837304350b6616a815710990b5e08780530c0e183c496848f02b90aa631f8ea6840f01cc73f8dbf0c7e001a039c07305b20d143d4879b0f26081c41482bb035a0a0a103c073047e0d1416c8681040e09341cc81cf0f420e5439991d2840f08fc1cc807305b20d14340890b0f36094412685c7048e1e842e2804726820e541dc83e305520d1c69582d7023e35c408789d7138227344ed820713b10b5e48582dd04350aa602393411216086c1dc83990f4209341ca92430d02170c2e28df91ca20dec2e68d33047e094408f8d7b1d1a043c3248a8480e70b641a284ad050e250c15482d706960d541cc80470f4209341ca86810f36) (ReplayFast.packedGroup 6 0x74238829f27fa173402e881d05720adc14380c108b20804914855d2402149437f819f06d208542e482e7029d17364e98305172917265ba85cd035e17222e6d0df0a663dfc2ca811713cd17267c587191f1902c617280b1035b0aec31081ad050115367f682e921b1137e7c081af2075067e385819f037a221a1aec54d120102c617291d1012e02c4091433d8a4a10bc2d740b1a376010c9ad805d056e025c1ea85550162041422c94070c5601c41ae86030cb2197432d80fd245214c4900870b0dfe14941b488870ae6034c2d7814f095221a426f85470b8e0cf48be85490465171e7d1851f0465151e8b1916920c2151c8b3433d8c0e18c419e8865207623b4499906289bf44dc2998232829f053c26f91648b8b00c415f40b185ca02c415d91d08b8705ac09043cb87960c1c2e143cb87962b4a2e1cb9107de2ad22d3c901060e15322cad0e121b6123486e4585a1ee43fc24691088a9b0e945c743cb87f60fbc8148c7081630b9c17291d1012e048c2aa83d526b601742a688c100d21a743c7878d0f761f0c1f291bb26b6230402e8043056e025c1728459280e09c41c980b101a623941b583690796434c9148b750a4a4c442d684fb0066466428890f28a9b0b948e88097024646ec17291d1012e048c783804326b6017415b83d50aaa0b9c14380c108b2501c315835d0c06197432d80fd07ca48a4298852b0a4a14dc11b82710ae61f143bd80d309520f2c45490f321f6121c88145198f2e1e3439f44e18062014c27044fb98aa0fec56644eb92fa0fec4f144e98a4a48a2271c03708d90cbe197802889c301fc49687db0bc236b2189c45d0626129a26fc14f22ea12348b844ad8eee062a255c44b21c912a661c83071729121618784798c96280a188c4a1012e0c42238c5f70bf2006c3e0446d8c0e234222ec0530c260acc018860708b911ae30984618c0e3ba4210433f80320cfa22ec7d70c720c143ec442d8a6e110a212c0530c2614620e0c1c103960142209c7192009103e24386070bc6128c20988da87ef1e644278a3501d50f5e4d9830517150ee6172830e82b304fc014415182a20ee44b1815912bd0ee60a9815712ed05464b589b902a226021d8c07b0add0e0e43080ed0145049611e824f02490cfe067833e8703038c2b8437986122e6a1b9c1250c6a052c44541e383c600a219ec1af055e118219dc12b27310c9613a86768243222c090431584764c82178c40503260142170c75b02910b761d88ef2822300c424a811085af130423642c98c124b2215fc51110c6492420b42ab804605ea154c2a90556422c2859072855713fc280907885530c948474271875e2232129c48108fe19942b7406ba3aa2c12003c00700d509460039362849b001c4794247800e0b8211fc00709c108de00388928453001c27d421b800e2372103c0070e71050e003814283e3001c26f41bd800e06f20d2c00710f9062e003875080db001c036415d800e1caa099c0070be904ae003854c823f001c2f74107800e1f8a067c0070d79018600380608177001c93e40a3800e2112039c0070e49015600387aa80a3001c129404f8c92069437e885e80674e942ca40139f9e0ae47b2400f8bf21adc1cb82bd25f9001e0078073000d003e0398f370026014401b81f1009e4dec43787f100660a8420c800f00aa4a4c958842505ca028408980ce80ab014401b81f1009e4dec43787f100660a8400980510832003c01e9293096210943138e32809f014401982a1002612542438f3725263632019c051006e004c485821b0b861714019807303e2181c9bd84210846121c93b85110b5a2a2c3be8f26806701cc43387cd002601440f8804f0c0e138a009c051002600cc38780a31e56497c8f293a91e7601546e940a380661c3c007845703e2013c02880a31e760e043d98e950556498c470800710da141c3f640a380661c3c007845700a2004c35183fd000d00ce028800f08ae07c430385c30b8e062c6e98e670065020603282bf25ed014616e8081001e11347678ed91e6e3b5425185c30b9201440518cbc80a33b64007844d1d9e3cdc76a84a3010201446c080bb0b92133426589fb012e4a4a05dc5c9001e31f4051c69508ae07c2028c00f1216086c05f845700a208a2040c00f0f4a1e4c9b4407388ae003a02ac92f07f901460a68a4e8067004c2c28f2b24be4ea479d80d11cc9003e019800f0676011c14180510026094432592c310710146007833b0066011c14185c30b8e19342a1400f806601540098251049a08fc0e78081250a191c32682830086048400789b917ca0c54583400f801e0154028893b0b8e17140198081047e09340e792850c9a0a0c00c84f70c8e1144299851f00e606bc2828dc480a3171c2e28033010208fc1268055039e4a143268283003213dc3238451001e004c524805100e614ca040c00f00aa028a019c055049a170c2e3823f010200cc0e7854280670204485821b0b8617140199284810302041b4879300aa242c10d91e50f42003c3cd86c10e7e011c2e185c50c9a190c14088b90b59020600787a100aa1e4c39f890b043619349498a4e80e73d2c6ec8edd1a963cac0d78511145100ce0b785ae801f003c0f880550026094411f80331262490c32581271071014600985c70b8a292452684db149500ce00781f100aa0dd4498400f80aa)) (q (ReplayFast.packedGroup 6 0x3ec8dd82c1058602c422c40e185ca0ef40cf802b06c60dbc1d7827905820b0c33c822d121a17dc1ea826501a60b9403480130ad246ec16d82ed04e6014434582e7056a34c40708ec285db093c445821b0bb2052a16dc24b033a1c3410d427380a21a2c15a8e4101c2349a0cfc2e506c6067a0eaced111ad06b622c85250a85056e10182df00ff056c17682e921da0384871403185b60752015c2e500561214172802b0b9e2154172802b0b9e048c01582790c9a192c16182a10061013e1f2875903a900c617285cf035a4ba402e80e90cf249ac1e5845105ca12a402e85cf0026020c02780311f3a3e7c2438fa0809f0be487190e7090e43a2018c2e50b9e02ac254810505ca01a4472814f25fe049c2ba8b5504aa09ac018912d035e30b4830403180a600c403f87db0fbe478c41e804f0635020e85690b1090e42ca017c30705f2311487490e7094612aa015c2e5005e4d64041802f05420b94025801326b60a1400b802b11b2080c0ad82df0b9a09cc1828ab705db400c0708ffc84e7014c03f87db23c609cc17c88f712f909ce4ba835b0192400a101c2e705da3f2c7f08f6101c23f6a09bc3b91ffd0386189830708b9020e04b802f0aa1013e1838b9f172e0d6c09b402f80260b94041802f058e025c04c80e1009e1534460810700d24ff41b5869d0f760fec20982e90bc1041e2ae82e5118201a49fe869d074a1e3c1c88106809f00bc04182e50cbe013c19240e1802600bc1638097129902b681d90ed21c6184c27140a1a12a42b485990b92162103c857402f810609e4150801305ca0e641de836f07760dc41b182c1033e02840d693fd0aba0f74139802f015a03820d6c4651da10286172801301060d8c1de819f05820dc41dd836f07320a840d693fd0aba0f7413980e7005f0b7c34882e50f8219740ad85b904060bfc017805300fe1f6c8f180a105d20be427e900281433f6487380a102590bfe1dc83f685bf42541748fce84e70b941fd826f8cd21f020d6c2e501060d8c1de8069033e0b041b8836f0d2209e4150810502461a74974878d0f861eec3b6826f27323d6494481ac840741ac81d906d05f2080a0d6c01308b2110c2db85252622053c2e3854704e606b417c84e084e742c485b943f216909be1dd808305ca0ef4034869d0f860dfc13c82c102464ba43b687bb0f1a04140098363033e0f7c1b8836f07321a4415082e7180a434c3a480e927320c947ac809d0ca209cc16f826f064604b47be8f8b1f0a0c447c6412d84de014c017807f0fb61f94471812d21fa43542068a32825b478c017805304de184c27e873b0c72100417f85e7025a1f1a191c26f208a40dc823903f0623184c3528605081a10ca16fd09d1eee40ac84f802f0c0a11145a8909884e70b9c22c84430b6e149498881a309f600cc28f854908ba43ca0d6c053035a00bc03f87e510de238c139910b23fe43d2139c61308ba18e430290f6835b411422e903c8347425c7bb902b213e424c84d803105bd067e32f88d9265a02dc93986768107004c0418311058d020e25080830582048a0adcf8105d23d92041c4a125120b941de806904f24ba407e836300ba0b04232808308b203a49cc822d095202ac2fb814f024e110c135833c81630d8c1b783870e2e110a041c3df0795004e17281ad01620b9418782b701620b94501808302b6004a083c5c91d89020e0d182b70572067c05882e507ae4cdc14282e905da005c46c854d09be11a2009c287018209cc0418013064a17f432c838c8027067c17282b70162280c15c81070a9a004c17490ef21da137c2054013833e02c414380131f7a104c0d78322810709cc17282b70162280c0cf84dd020e153404182e921de43b438c88c127f9020e0cf82b705ca02c450181070a9a020c139c2e503460adc0588a030572067c17382ed04e61374083854d1f723d840d7846990961572139c2ed05ce0b9415b80b114060ae40cf8273020e15347dc8f611fc23f8c0d7840b8e320c8e2ae854127f909ce17682e705ca068c15b80b114060a840cf816f06d21574083854d1fc23f547f182730d4a0c8c38c93fd0f7e1c0439f432385ce0bb47f08fe30c0a0b945018691280e3f74234840b0c220c8c9fe88db0f7e1cfc40d865110c10ee6089810f1f41068e05881a307710b7e0fe82be8347068c05885cd05be0f5e058819f05ca4cdc142801711b20adc2a683d7050e03040098fbd035e15742a0806927fa104c37584ad0ddd0f5e17382ed1f720d4c1eb43f7822e3ffa16fc0c7019225f20d1c2e50162280c2e681a3033e0adc17281070a9a23043e0865d0cd2020c17490e90916439a083c8d90cbe0b7c00e80b70cee0fdc08341a385ca280c15b83fb02b719a4027c04f0f81041e33488d905be007405b8107185618a414f408391820adc05893fd05ca01a434e878f068a0a840cf828700263ffc209811709ba0dac7de8fe7035e00bc098855d0106384498587db0fc21b9c0d181290e5e1a7c193815b0ca6278a1fdc4eb060a2e941fd8ab48347230434882a100263ffc08b8ec50346020c3ef883d0635104e20990028a9b153417382ed1fad067e05882e5033e0c3a2f0d0ed0e3243ba2e4c305171d11ee81e9043091a40fa1c6c65b047e1b9a100c2870182033c1c682370c05067e94482e5008602c4072935b01ce280c46087c108f6) (q (ReplayFast.packedGroup 6 0x24e17f82990f120e3414380c101260a6c04b829305221554091876b017e4d6c021832b065a0ca4138854d109e06f442e8255070d0a7e7508b6085370e3414f81231eb20a6a14fc38d1eb24bf214cc38d050e030414c80970aaa048c1ea8f5906760a7a14ccf5905310e36049854900263d4457e41b98372015217fc64b23a1024e17f838d23a2024c2a8438d85fe0eec8e842ff85fe192c1c6892b05fd0e362a48013071a0bfc32589ac85ff0bfc2ae85510a92004c1c6c3af15f90bfe2ae82ff02460e349ad42ff8aba048c1ea82ef017e017417f825504d609941f28387802612940ca87ad070e2dc45c38ab127622d4a1c3cb67155a2d3c12dc3f304b50bfe2ae812300fe15541ea9303024e06f407d82ff26b60d8c1c3836f02963d6494484590a4a110a17fc12701f64c0c09183c70f7e0bfa2aec09723a1153606980d90051152e9498122814f004c053454985424742296c0a70d390bfe17f869c8a373394869417f8d6605fa27ec74f00a913ee5a681b689d705ac0b9802889c7168c5b244e196ca0eb451b41cf839e1e4447344dfa7a2113431644ab8d0a1a1c478863c89530a1c14c84a1818202ea156c605055912268c59185201911ee1988337078111c612080bd1029087628d821c87df0fbc55c43a98b220ea2236c405102a00a40288145072d02160148e87010911a60118e86887310e433f44658f624b62183ced1244e48dc183445d962a12fc58e4433987e12fc6274425892e122424990068827103c64b8c870b062b82207c8a91231102e00e844287f7062c37343a98b3a2a9a0e8c1d107f60ea453443fb87f62f220d5c70703550fee1d68a4487ef20348aa84951fed01ae8ea806a87e3001c17443dd8aee2bda1ebc395072e0d8c1e443cb902a063c1e342ad855a1092190c5f90dcd02a632b80a909460c842a543b9880a180c07280cf033501ae035871f179105a6134816925510e9660583f118790e363dd80ed0d390d76072839286b703949854343a31e4bc4838433d810e4c220b8c18b0dd105a60b88168864708dc33a430380820c0a18dc54f15a10c4e2439014862306f40744307800e110a182c1a524e10bfe8dd82e885df1e3433e42ed81ca0152174c4590a6e2d02173cc6d187a31249db8c66853b015405d80e505390b7e4cc86c9132d0b6e6268c310af2313a139c50d055109be15485112331093e0a58028840724dc53241b98bb61c1c30141ab887a18b20d0c25f0da5067e50389b9140a27140f789ce82b724a42bb857b140d04b628385112045041e7df8fc90a0a3f12072c7090e0a180a070d0c3099a1f3a058c65f0c0502b60ab81b88143430c4de408381da3d7203fc23d049e049a034c2630431013e01a846c807f19dc3a586028063218439f402f837e070c028401380260b94015d1d1061d004e172802b005e00c400985cf090a4cdc0ea4013805e01fc00982e526b20b1a018d35b005f00ac1728279005e00c42e7848504ca170c0ea4031805601fc00982c7012e0b9413c802f09421a4404c803f011622dc15088c100d24ff434e844d0f1e18b4018854d05be041c1b583690826114c17490e3015a1254874403f805601fc00982c7012e128413c808b116e0b9446080690d3a11343c787bb0c5a00c402780e102b500c646c8031265900be17280a1090a00ac01f807f03560284325801305ca2d5413280b10b9e09e4093888b03ca004c172864d0c9600ac03f84a904ca4c5402e92152376020c017835d225a44c4243913281630b940508485005600fc03f81ab0142192c00982e50c9a2d54254826505ce173c13c812711160794058805d242a114407240b18b4e243a050c02b00fe004c16380970b9a0b9413c805d103a1284058808b116e23043e0847100d24ff4334804f0d3a11343d687c308a6004c03f82c70132025c2ae80bf0542053c05085751c12097c2ea88c5106223bc17782f917224f3c5d240b1802601fc163845300fe004c163809705ca09e402e8099103a0b9c058836b025a17320adc9cd07e2278a096c4a1020e039686e90db090e437a058c2e5002601fc163805d012e00fc1bb88ab005601fc00982c7012e128413c808b116e026417288c10f8211c403485fd009e1a741a187c3015f08242a1403f84f200ac172821102d602c494480af005605ac10b807f00260b1c04b808b007e053c2e640af805605ac10882e504f202bc058c5cf090a222c09340af805646ec173816b06d205bc10b807f00260b1c04b808b007e0e1c05784a10b9a041c2ca407f80260b9416182c100fe012c0588285002e23640ad40b1a6b601fe16082c3005607b41b7837106c6067c05892890026080c03f81a081630b9413c802b016204b40ee80e4825b46ec17283bd00d202c4250827905820b0c09680e504de0074472869d08e211643ca84430a5a06f2137c02b05ca09e405885cd103a08540a741a19ef642b4850902d0b8a42ea096c01305ca067c05883bb075e09e416082c305ce0394455801d015604b413981a1034714b422c412d80260b941de819f01620a8416182c106de0dc41b184a10b9a09e407282e7103a4ff41cc802b04aa08540d1858508f609bc1738691013a1d2416d812d060a210a16dcf891f06124c7c340e1860a2e441f88ba481630b04161802b05ca034c132931501c215541ea812708e2) (ReplayFast.packedGroup 6 0x2ce0598b1c81372244427862c803f009c14c838d05ce1cdc01385370a76113422987bf0c8e1a7400d80db0d120a243fb87a70cd60bbc430870f073219bc046803d25c20bcc04d836306de0d1411a804d003e1b0426c84f7029e07b411081e10aea094412a8389163a1a2434f80270d2202cc03285d307c6231c45281d308360f2c319862311b6478c14783fd8e462c621e5d12321060afc8d741d3a1e2144c8c0918d231e446432b840d0c6618141e681d287131a7c1fe8389079627721fec3e3054e463484183fd235d0f8e86090d107fa40c21e5c389075f12fc4ea414f8b6e053c1b593a318090e3601382e708ae1e241e380db007a4a3c1e583d687130c242668b9e8677119434b8aea85cf114c335802701b6115c3c4803d25c24a3c04d88b319e6120417388fb0b0a1b8400d42e783ae0a664658b1284b31f748a2411d875a278206dc017246503562708afc812742b485f90c1012642f205dcbf70746314a049c4a30ed1023640f8b1680cb45e48b2851120c9018e89f90590a224562013c0930cde009c1358531067a018c42e86891682019481c812280cb024c013806310ba1a24177826b067a4f343e1808d00ca037406a85b5010a0652032c02704d6018c42e8097279a0234049868905de0cf43e1827d01f24b840ca807d010a16d2031c02704d60cf49e680930c82113c22b812301ba16d404980270246036c2aa807f04d622440718298804f009c05d870100ca168c12c8063024615541cb81e72071018e05d87bf04b21a74013870100ca168c0498063011a0b9c3fb80d5023a046c23642e7804e02ec38087bf00ca168c34e83d30fee0e5a12cc647017504666368259186d03d640a83928177152c09180bb012619ac0138065039a0d6a05dc9f300ca168c0138405012600f431a83d30f1219bc17792e107260e5c03e80f5095e10e405d87ad073201d4229833b07c604642db857105cd046622d8118870f125c2498ffc82330e24602811910fe0e1a1c4c5b706fe119496a88c311120e1c3b484bf2676210c8d643878b6e04648ba431b8052222c40340ef893603bc2eb42e786d600cc18d82e686770cec61b411986fe10cc1c38a6518262b44636859902a604621c3c4bf070d0dae18991a12036123c8c54313884a0c4a18ec369050509ce28182732329042e34c869b0c420ee2032c54b00ca0ebc33f40659c02024c013866b01ca0e2408580650b0a1ad400d410b812619ac07284050d321a6c06783d3112218841ca40658126009c2e1832d1122182c194832b071219ac072866f063a168c34883d3024601f40ca839506fe1eb4032808d110e222c1b484b106d6201c22d838d0912042c22e851d097e17149d185d71186222499d8b91174a0fcc55a44898246024c33787570b8e30142448ff31d1e455c82c915903f21da45128ad515ae2ad43418a730e221d8492e4489812619bc24445c7a1b2414c89d913322723fb430285c7083b1254288841d26e6189a1c6c74d071a44cc89c8fed08c2171e229912c8b8b0ac48bb451d98922b2c606851d14b9117653283ad18d50e365918b1d02160ea422e85d1071a230c3a18889161e4cec57f4389804e0e241d985c38b464b8409145a798aa0fe4566438b9f460acc8be4389804e024c20283890d321a6c06782fe8713009c1c4838b012619ac07285a30aca2244427862d075f1134091438d871a0eba2d1c54b2609167693a85728abb0eac629452d87ee157424b8fee804f024c17b93050a5a009a2bccf95054a42a2013c09305ee009a1e0c0c1054a34b2198cf91054a429217ac33107c1009e0138122828b0a8c060402788ae009c2bc814501260bd417783c0828b024c17a82ef07c20f940a28087110916567cb82b322bd0cfe19f82828af315e401345858f7e1cfa2bcc09305e60bbc31a83e48ac72b541d18ac088f744e41598f90804f024c17b812325c2048c04982f30ac64f4423d802700261a440828a81089a19fc2bc874d214a436403b912e8af315e42c18489891230122c1d0a5054e44e22bcc7b722ad158e03e80928abb0fdc8a145519fee122c8a7447b81260bdc3df80270d3a048c25592e0804f024c337802687d72b445e283eb18250f061ea83e4804f024c17b802685ff1904448423588f60f82013d305004e048c0e6853b078d009e7009305078e1cf43df869d0d0e048c0498635046a0f0417f88910b6e158c602802714ca31b45688c37189e16740a99068846b08d42a5c2f70125117e22f8bb28a93499442d42358246025c11a852d8cde024a244c769097e302c56483f3187901668b78fa3216e0164875426fa33209bc8c882a888cb172c9d18464846b152c0e68235078d1196119858d0b1e2b921d7c465112e097c513438d8f624b5c701429b8f622a5c2eb42358a9614dc3df86470d3a1a240438b41011a01d411a839905fe0a6a189c489230a0c4a14dc5cb012616dc8f3868711221a2417780130d220414515838706760e3406a829a867730f452d8ac9067630c214dc29b0b22162c62a429b897e174c9c7829a871b12fc2e58289010a0b9c9db87b114c629bc5fd4387989230fc52e8acb06771ec496542ff812601f41e0429ba356467480d90cd231618cc02f848f054e4cec18c4299920e0212049c2ff01250a466aa8b648127024c138c0130f7614b203bc2f900ed))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c03580df05de0ee216fc0cf09410a964d480c515610a8e06784a2831f34ec8dc417182e20d5c1a5904a82e341b41a49116828b0f940c740cf8c96033a09bc1370226045c7b240cf800e4a4c067814f074601ac337818f05e6190444882dd01be0c12067d293000e009c136814f07461a6434d866f028a033c91d833f02e2212c10283311012262a067d293029e19bc1368027019e490c14c82a5011a0b7c24d40cf804e051434d8699019e0bfa06fc0df055e0a8c7bd43e582de02ba1dcc3e507c20da494843a3a6021c1430e8890864703949804305804e14f42db8b13131e2a7c58e80c50b26133480d41d1a1e22b0c883418f82de212a06fc3ff0746158c5118c02815f037c06b818f24f5001e057853b06460b1c00380af0f861e240ca88fb1d3e0742144c0190609001e19183b9015e1f0c00381d70d3a1a1c34482890a62102c22c4007864602bc3e180270d3a1e9c34386890a6211642218d8304ce001c997449ba2b23fec24a91468773126c191c64b0c8e02bc19188fb0d321f0c0138641077219ac1874323804e4a4c191414584da05142798990896f13e4299411d823a263a24fc10f1f5104260098a36815f02bc3df849f058e12dc337866b006212ac262831b02121ad437644c5815e127c255935b096112ae3df84ab0d3912de24f84a088231ec454b8410893f191c057c49f096e0b1c05744b78c96127c057c0af11f512be32580d4893f127c25784b194320b1c013826d131d12be24f84a3858e4a4a250c2c7029d127e013864b093e0c8e1368299131e0a9619182a5092a15e2152cf63054a3f3212dc99512e2266412d898c893f192c949449d8c96053a24dc2c709350816102897c8937009c14c44838b220a6a05ac0b509050e3e1c8838f01ca092432e8470892f2c9c5948aa104b62c32248c24908e1062e05a8050819f033c0c58376809f457c027914889132dc45b484c7134511de0d18542875b0d3c1ac9048874b0e945ab432f8a2e0cbc1f04313962e297c1d68c52823b04744b341e186260782191cf93054a429a18dc31b064511762718afc889f113c06480c71301113e56d80c313cd111e10b80e6841f03941ca4007841e001a220c55122a90e86072839086370c6c52283a1175d10e616680fc87ef14b41fb913e884b133c26589bc881b0b3425b43dd893e16341ee43ff95aa305c1f98c7283c732940f183de87f3169c5df43af959a359c62a437398260fb4636436b899e4832189c313099a0eba189c81113b9095e189836b06e6095a1e9c487092a04b47e043cb8c022baa1d3c4cb09822f721cdd1a922064684012912087132eec61e83f915910dce24c87b484830904220434180f615ca191d3db06e628c20f8c341044e07c2007d293001d0aa625f8b7a833b0674226852e84e70c8c33c41ab835620da137c26f0552143c1394317907a0c5a1bfc7a30f2a1cfa185c30b16090dce1d38894846f08dc3b9867286370e9c1cd8a52809f1844027400f801e4b82185cbc706162e2a176c7b90e7d08be1178438857f157c27b427da34a123c80f4257a01212448c0422fa18627bc2638c7c825f2f345eb84c517a90286543812f0141024e8c68093234507ce5f784bf17bd079635c867083a307445188d65164103de223867481a310143808236814b2f5c4da84d117a9003e229800e810f0ea4591407d8f721dfa00fc40505d9003e00f92b105e610c42128087089a00f4007812500fa02941e580d10a7612741bf858901ee19746918f2310c21ee427e40f7881a164c2dd801f03ae095c22e93d101b60a8c58f8b15045e2c045188b09119e0be407b83ff1fbe07cc87440d1803e103495882f3086201f41e58425089a029409283d3007a034432e8d231d0e3c8c0118389093a16242c981e511f603941ae846d06d245d480d81f9210107968998ff303f205dc82c40d1881a075c18d825711f6079422788868127123c80e400f803e003c1d9840d256210c429d8425093a1cf439684df00fa04940518476810316bc1b588a90c022b42007c3c706c60dbc42c844d003e00f421883d3010218d446b840d25620bcc1ef83cb084a029415f826b0a6209f41b980f9001e13d474383890ce217dc97e809301b6034458b874d00c9034642882a700ca40740fc908281270f2c0498b170e9a2c7c068869522d5024e42880d101260a9c8b5900f03f241da068c487092a3fa47e0901702a6034215fc49d11ae0f2c2c984050b1211dc15f866d01ca11b21e5c3cb15a50afe8ba901b231642048d682bf224111de69193a30b6e0daa06dc0db1fa6123c864446d81da086a22ec701110d113e38492fc887327b463d84c919390f5e5b984b916e10afe0fc82be8103111c04080e507ad10ce3938731046e19c2212c0ed23e101de89791392266429486c85830d2a01da206c01f08ed0f2e54f830b15690c8e3bb8322878306d42a1438d8d5220b49eb425781f2201a128c25704a102b61d580ac8107009c04142bf806e0afa007c6bf001d0c762c9857c862f004c18b42f5808e0c720a2c14507810b763aa82f48327064c16e43898f7a23e218cc091011600a2173c2870941077e0ef859684a30624290423580260c620aec65902b907864e98c2f186d007e00f814e83a7004c5ab414f804e0c3a06dd0c1217e122c7e840d58026035200fc2f7003d) (ReplayFast.packedGroup 6 0x2f1c18682a282c714f42988381099209d417b928904f623ec007806b02ee050426b813d02c614fc128406b80d610aa128c26d03ae279c4e189eb12fe25a44f8825113d1132629e84c58702495c0bc84c190720b6693c884d05b23bfa128c4db0dee09421a8c54f06a102a68b7917321d602a485b40bd83ba02f225ec5b70b5a0b7c71c44b7998627d2258c64d0861124e1fc82cd826e275a0f1c2dd03c60a54301410182020b344124381a51200b20d0c84d10720ee416a81a11485056e0ad8380881b511c691840d01c111be5d2933b1891071628784d08077071401d885327b204fc3604461820212f221dca4324f20b549d08e8c80f701ec067402d805a10960e682c1001d025e04b8095001d103e3de93ca878349e441c86cb07733b2c4f143519942161c6774337866e06d2016c2f7024610c4161802c845f08bc832917906a2444a012d0652082413483d802520fd0e061c08a00872f0e2c7af82b308490e0650e858114250a9e45c86b30d5e43e206dc0db054e024a1b5c36b124241a41a7904e83df28744e381ef13a10dae490835906a244520dbc13709b102b680d810f1f5900b6016853d0159050e7b9810f1f8d045628f810f020d02b617b8123086209d40a1802d02460e6429d853108b210a441c82d5109a49e46da82d90dea062429188af114e201447a80ad036e29d408a89e2866705e441c823105b221344ad9278846320e411882048597079c22c4143828600b4165853b07910b2e0a1802d0f7a14ec1e3840508b20ccc3b982ca8667116429887bd06664f2c21843338cda039420287bd0bba1dd410d84930666091c0d9832d0991050e17b802d0f7a19b429d8275056e29b4072814327d617b479a8396828700b413b827514da0adc33680e5096e0bcc29d812306d6050c137884c86d719b407284050022086a1b3c01100a900b6179802c867f11b43bd82fe84c33ec40878260866309bc1d481490e990b2e3718330805b0bdc01642ad977e0a361e083a88427103c1b383b8805b048c0164161859e40ec830906b1eda183c8164135a89a348c2db8380805b00b41b8802d0e6e17b437793eb0dd619b43b987770d5e1acc10982210962290c0088459095a04d40b0856f01c2103c79642138392504c26241e9a80e1162016c4b500590636286850b23dd00b60c6833f035611640f4884d1016041c28f81bb205e00b408780530c2623243ed91e3051a0be40e88695055a118487b41e9856e48c20d5c1c90ccd063622c81ab01c205862148399086e213441c8431148636d415b84e11d1a063498788af114e201447a81e905aa150493c86cf02c106ae0d584cb042508be117904d06b24492117c34d069e4212109c459073219c426f91eb08be0dcc1108625093639742d682d508e2213441c81570a4a13020d5c45909964a9c26f884d03560fac110877508de084c070c22f01c20daa109c429073210ec41c8431148636d413b82b7116e13841098e8d05aa0634987920503d106ae22c8429073220e42188a43056e138474681ab059636d20d5c1ab08dd0b2e165818d261e150445782d5100a07a2270c3b5076e131226fc13709b2367452144d980ca45e4889906506a226e2269c3f908be052413744d18a164182265c399029a072491e9413098a290c16a8537076e097c6da8e8d03121be40db87fd114e148c214845889630a0c1e1801501ca007c2a984b0899322e441b86c0898b22ec2a144b584ea10c20dacdef03690fae1f58a7d099612d2260ca4305aa24746da423b848608ec10c42cb9d1a20e46da927914861bdc0c68523115e229c42b88c3059647844e644b7855605ec40a813f072d117e22f85490d19117e22f868c86d70dac4fc84c10f9d040607f8100896b0fac53e84d113a50d863c783608963200c1e144a38d8a3c8a234c4f524e211a45ed44a185ce22e224dc5b71cba084e0e48068841b105c304939e80a3084c106805089271dd410d82470d1d0cce29a866d0b4a007c25a83328557005c1554471a89a348c067446f8a56149421e86c111710e8e08f864e849320dc3bf42398746162c49241b5902a0e5a0a1c33f078a10140728397036a08e412484710a86050c2b3846e884b42340fc902483571e640d5414f829e0e1c24c91648827069493a440ba36e465c28291b0880f101c8bf43ff8cc23e9c2808faa87cb2f9c2bd8be087c320cc62a43cb8aee16345f6437386e62f121dcc40f0796104a0a4c75b02920ee21e0c3c10b16163c55d43c1957e16645ea43b987c20f7c35d8b0287531b1c83443a3970230da1b3c4130afe166457a43578996371a1a5c3c1078d0cee57d858115e908ce19d8232869300544a9433f82921d6c8fa4331848e22e2182c15d0ce10bfe3cb879f0f4606e2170c65d09a50b7e1708d62814b0b7c05240818a7e020216fc42510f10a8e5c58ba307562902027cff7009e450a017c8b7005d06ee1b391932112141483b412d8b5a09ba067c0e30ae501ae25b8376800f001c2a0800700d60b7c0a280cf058e04b40b68282825b0b7c0358007015f02bc4254107820e04b42f49010817702ec58b414f9ffa3ffc249900080d7033c163806b01bf19bc0a7406b800e14f403580cf058e001c15180270f124c0425881bb131e2c8c58e8a9f0752133406285b7203501ae16f80cf058e001c50c82f30cd6)) (q (ReplayFast.packedGroup 6 0x3d60e4849b044102862db84d3023a0ab2029c2930401005600a801d079201ac325801d02c201ac3258015151a4a2400e82f3056e1164177878905ee09dc15086910a8610f4292843711221b040d583c5066e02840f0805307c204dc8bb91651f4243a430790b280a706ec28f902f022a0744029861305f208d200ac06b01ea003c33592890506001c00a829702160d3207ac06b0c96007413b82f305ee4a240a8844d05721e2404d8161089a150c10480f50332495c18c80bd0b6e058c1fb84ef227502f61108241283a02f20a8c06b003a001c3c482ef08b201c43158891033a05ec0bc85b702a20c4c09b8f14833b2174298877882f7330c2a185250d824f540bd8bbf07c204dc78a8a051c5e44ea0bdc533022a3c520b0c01110b903d615593d9033901ae00e8032809b043c800401d803a01ac01dc66f07010076944803b01ea19ac3df86470a82003c026869d0d120ba400e84812526095c14c40db84de2c5a049c4f904de0232026c17b007603d433587bf0c8e1504007853b0a6e1a4403583990e1e15d472e85b703420d141d981950d3a11640b0868905d2476412a8215009a007424081e10d3e0f8c14c809301b6184c31188db163a478c2e9828f07fa231a0d0c0f50f7e191c01d8541001e1a7434492bf05d105ee035803b247905863df86470d3a116434482f081eb0e04035403ba5120bdc01d806b070219ac32687bf0a764c1c29b8691077a0efc1db82a107321c3c17982b7151a1e1c0ca82ef05d2013400e848101ea095c1108389026e058207ac5750b5a39742db84b7097a151410c825501ea078411740f581ea051c4da8bcd098e2f520a3c14717ba130c4de4147899a26ca07ac69f05ca06dc1f183730ba6231c07a91a3220a024c31b838c81eb188c30988db23c60a3c3918bc081432efc08a89b2807701ac1c092cf0df61efc98383bd077e19343c3819505de00ec1748277285901ae07a806b09620d42035c0f5096a05ec050806b01ea150429d82f32526493c0a3417b814201ac07a864d0a82146429b853b288e0bcc94482f71a4608845ed82570626084c27a854722fe41a48ba900105b643aa0a3c22106260682050c0a101ea10c2050c5410a7614dc326863d0a3201ac07a82ab02f2511c93a85b30a7e09dc17982f702f6471409f882501c2471c050406b80d603d6335864701c721842c2406b8a7616b472e81471a4601ac238944d01c6511c3fc864d0a6e15046fa87290896081c27c8019004603d42068e9106ee0c6a035c1471a4616dc2d685190a6e38e427c837726b608ec03580e1045e20e20a3ce5d0b5a5134a238d230a6e0b82050c2d90142051a0bbc421092a05da1a8c519006201f21a6c45903ce001a19dc465180902f611d80bc866710cca24431d8be2066437542d985b20f2c5f8858117d50c4e0bc84d2861b21dc1f6839d17e500c6336877b00610bfe18e835083570d940d542f18f4e0fc2171c66d05c50b86071859c85b7182420e421d84ca087211cc61b0b05077611c82da828f45d480d910305d60e6a079c0f307ba0cea052c219028e212c0ee80a485b30f945f142d58c8a180a107c491041d0a8e226928f0c59094624f900c840b0fd41f48ac482a309b40a8820520a508c608b81131ecd07c68e1914683d307a41634077a2663fb4089807683d712441c941db80260f620ecc0c5134d055632f8155265904f609e83d68387004c148418b97660fbc5a2418185c2062c29f40f18b1603c209ec13d097213344d5413d9352133c5c24033940612d401940458bf21c140cd403387020114a23803305ee0bcc3388d230cb6330c09e81350a72059c65a9271251238e429e85ad238a01ac0708257238e2eea09ec839008a00cc17986710cb6330c12883b9078244ec82e83ed229a0c344e640458702011209ac263015e43140a380a5811e02240144045806619b40c092f501c20bdc1799345008a0294057923b008e059c09a835b00221184a03844b058d029604c92e0808b00cc0c092f5014a0384336813d2476011c97a80110a864f64022818f8f1e0bfa0c0c03305ee0604133853d0b56087c11081db0ab1060641c8033086209dc179934505ee19b40c08099109604d48e34181827a0534521927904a20b541c281d903d63a340c0817b027e0d720bbc03508e504f612882d8826b059c0b68263196a4e2c331840503ba087c178877b01fe07c2099c75b05c249aa019c431070209d40c7803302f205dc16c406ba3e2348c412403385e614e404c806b070204f413a813325220044426928914860e040e18231026a16dc01983a883871014336926b06b603948fa821b04dd04ce2028381259e070c48b82770266477c0be8243004604fc30a930b06b60f7c3cb866d0cba117c2ce85b7109a084c203418f84ea20e209ec275098a09d41c0813d05e64a2441c884d24f23a34367839f2276417c299834d05be444209ec09904ea01ac1c092cf031e0bcc13b817d23be04fc09e83df1072471c1f58137150a44d4896913b0a0a21320b8c3ff1f61058e22f83f9029214ca035c4310a7a09d40358332823b05c4404406b82c614f4298838105460c4c08e8275251201aa189c66d01ca14f426b834904f6221a08ec37704ea0bdc94484f9001e0c4c08a811c85470e0429e8179098205de78a817704a349e41d582d482ef) (q (ReplayFast.packedGroup 6 0x7401d804d009e0114337827525121bac359877d002220e442692791d1a12b41cf94330569013e3bb87730cda0d6c19186b509410136944801d0076011413a82f7002a1ddc3b9866d0cde1df4026864d10f61b7c430853705ce14ec20a804f0546228423480e10946095c61884b322aa44fc27f9152809b007401d804504ea0bdc00a866d0efa013416a82c505761ad41d0925707ee09b44e9404f84ee09d417b82f30cda03946378391041e065c0998a3e809b011413a8015003a0bcc17b803b009a03343bb87730cda1df42268223009e177c11e8366809f19b437586b50742495c92985f900ea19bc1728543054e10ec18e824107d601da026c7770cda1df437586b503d248041ae8f350a8500ee01d801c808b0074014c66f086100760148015003a0792017c69514a900a625a801d802a00bc00e864b0c8e1a6c34c83fb2512101430b8457000d0076017866b0d22005401482a1008a223c37786ed2862088c3df85410a761ad4983801d259e05e4155806f03be0c64240808b0122113403c807b0b5a0bdc12b891f04ae013c5dd81e1187a0c348ba401d802a19ac02286ef0dda1ac401780290f7e4c1c35a853b0a821c3c111888f05421a4436182e505e60bdc944827724a601bc045844d019a1e1c1c8867b009a024c02c847d003a117c12b80a922e901362ba85b70b5a07b41f38e39010a095422d809d010201340358c37187a023c208406b80d6080c043878125aa230c462888911de0224266846f061a155a044c9d703c203bc078841b01961f9c3f488270f9a188c882917711aa448a043c203010e104426685d311862224237406b9366051c5e5806b0e861e045db882f177101ae14d8bc4809b01ac1b980891776096431188db0252051c0268bcb221e416409886aa811321dc1f0815703c24162026c14700990206040808d011230dc61e808f84561d0c1868bb4811b022461b84111879022604481e120620d4c8594089977e051c818855b2181021e4d989dd082225bc1ce89ca810342ac8538fcd2152181c0bb406f8dde1efc983853703ee0b1a022c275005300bc00a80290dde1bb43df85410d621ad4007804509524a240034029805e4a240378029038e0d32014c015005e4a2403785410dce0cd43588ded064214e429e866b069a072c226808f25020bcc94980a505ba16dc049801d010e125c014808101fe48e2043c239075e0d7c602830906f22e745d28745156901be007802f069901660458059044101ae89c912d22663fb423590a480b3240c45b80d702960c62026c29b179500be0178c29002900be1b8801480531d340599174803b0bfc0794015803a00543378032802b00a403580150a7a003c00e845702c10056035802908ae0bbc22980150cd60bcc192929304f6003c29c81c7039a022409a8377065e16dc27c826f04660ebc4eb9001022645d2014c01500d619ac00e82e505e60c9401486410d36114434c889105ba00bc29e804d080a039400f832d034a1d4c0cd9293068a0dbc02c932f04de0ebc16640598b6a17741208181011a016408a898e80b3207c14c810700b2122c1e99183230e1424837405986860094288827c809b185c1e38006805f01ac014864111221a64225869b002a19ac192929305e600740178405066a0694390402f85ba1144225869105ca185c00383c7093620ac017804d067604da017c35f00b2053c14c4029802a01ac335832525260bcc00e802900de00bc16e875b11224a240a485ad010e263c04d882b0426028405691ce81430dbc06d409b8a8623ec1e3818f087a14bc8e791cb0425021e00e806b0cd60054192802900de0bcc017875b0b5a052494492930136021c415821301421654056c261017502861b7826f103d021e0ee8086813716b4944815b13ae05c4159840a810f23ec1e3859480df14f41e39289069900be014806b0cd600541929293003a01bc2db802f010e4a241198465180a1c5423d836f038a06348b6402f8b6e00ba037c01500d600a4335832525260074944806f078e001c8ec845880df03d40a24029802a09ec179806b0cd60394014832903c606d2014c01500d619ac192929305e60074014806e812715bc1d8856b017233cc2404087871601341af402f805e021c24b402f84b61d34017406fa512024c3e1853d0a62217422c81950d122d0403781e70ac9024e94485b70136024c050839707162b341af89210286144412840a186622c5a04dc36f06d248041ad854280530054035801d032619ac072827b064a4a4c179928901360d8c17a832d0656001c448884f052a18ac42e8029017a150a04dc66b064a4a4c04d853110ba099c2f585b10bfe13da04dd289032619ac1928b3d05960d2a049c465023101e640a82bd06722244149809a809b08c4056402f809a3e8a00ad289005e4b8401780150a7a01e40e482f32526126c07a849309a601941d4838708ca30da03cc0150a7200bc29e8079015e16dc1798093014101e691d802fa5120bdc00a806b0a7a026429c802f02160ed400e849b01ea124c13784f905e6134c0a48078821702bc17982f70b6e134c050813709f209bc4eb402f8132192c22c85390f1207240df8277058e502491480710c5622440f489150c2a0ce407f802f02f901e62db810b051a0ea403c8465038a3e940f7410b8b6e2efc119836b033d) (ReplayFast.packedGroup 6 0x186321838280bf01a4054405b8cba1f02020c2f900262cfa01cc039103900be90082010411000617b80e705ee000423c845480030104484800105ee4d6c10b821102de00bc5019289037a48b499788c108ed00be10582f726b60da40b5816f0422085c1b784dd0002093415c806108a606f4501932f1182016c2a18529005e013202dc78911820e440ed402f805e07c48b0402f805e456c2829142805f470c2809140801f0bdc61640018002085c020800f00d2135c17b80e8801f016c007400180b60004007c2f7140500064bd80bf23761fd402d8a2f01820a1c0828069001e0004017839906fe3d44052402f856a03040178e711c963864307923d058234a2017c2b50f3a1e543bf805f005e1d94751836f005a4cda02fc0c11c423b0c73e860f247a0b04698402f805e391470e834f06de2f2a017c0c1080600ba000c00f12f602fc8dd87f5145e03043ce84030f2a18fc3bf80011d4639f470e8e4b0eca00be17c83cd172500064bd80c1080a00041bd802f05f239147108765180500060008e4f1c321d9468c8355179500be2028b8e801f25ec05f91bb0fea0ad402d8a2f0182100c71d8e6b05f2003c31f8e9b1d7a0d1c1e68d191711003e060897b1c760be40348105080a3d342538d4d001e0b047968e9b06fe00ba02dc7a70f2a1a7432580c1050e101422b8451063e001a02bc48900ae26a425f89a480af130c2668b7880a301a40139257044e007a01fc02700ed00663be8225094a3d6432c8e13003208fa01ec28923cd006632d803e802f1444164400b8e020bb2000c001222e006400b911100262d141a9933720a100060008feb00324d6a000c001020a0052000c019007a3e3c340912b002e44441588019007a3e3c340912b0002014415c90a30c26024c0054051807a3e3c04b898e80170bcc86b400185e600040058019007a3e3c340912b05ca445c00b91111cf239d486b92e10572428c02f861905f2184c02d8057223a20ec41f88410892209c8f187ef11c6446c16982d10516032c93187470caa0f3c1be81f50e36492a01ec0bf00ea028200cc01700323fac02182f706ee00f4013881d223e46ec88d8051222e39dc18188ab088e04341ef9129074a1eec8e492e5045250fc8934051891a111c894403d80323fac94982f7007a0aec895801316c61a54892403d80323fac17b90a3010e435c6b691168033004c00c803d016e280a00cc09f007a02dc041801921ae02fc00b91111cee39e473a911706ee02345b18b3f05f20bec17e90a305760ae48958f8f1da2239c34981a903620f7c0288b4f155a0f3c1e883f303fe492c5b391290de2086a00cc0b7002e006205bc275016e02f60078069002902de00b9111222e0ddc13a809f017e39dc7c7810f055e263c0348ed111ce0f7c0288a9f0e9a07fc33680ed22520d7410d886111f500f60138015013e02fc00b80b7017a00f495882b9071d02f601393fb1f1d02de05b8027002e0c3c32480e30cba447c0e9848f2512446a05bc027013e435c00b911108ba26840878f8f05722674851409f802e197c04f832511b202dc17992732659027e179801988aa0dda00bc01722560b0c94984250246005c05e912a802f445c2128f8f00324a4c7f580cd2236181c06d8281002e236486b82eb013e044489240db819a026a06bc0270029033600c9293084a02849234019803210947c78e77004a09d48928013022e268200cce770032493c0258025002900662128e77019a009400c40cd84fe026e04d802c804b0b0401240bd88a201aa05dc11d075a20d482f40b994be15745df40b3802a037405540af83b22daa056c5990b262df2055c069260a02a60078122814b101447d408f809a02340a9808e8143048c00a409d812e4c0a04dc02700d50096012812280a3099410f816b02e60142012d35b06de0b0c012409580262d82049cf4705f20c5c410409184d64c0a03bc6750cba10e2012c12326b60bdc1b18083077a0f542aa8345008601a401391bb004a034c2b486790b560242012d2e901fa46ec2aa805d062209ac034802700260134046808f00ee054c0d68024812311642a181ad087e093a047c013155902360098069146d01be03788c28117086c2d78527085d01a603481c700fe0232034c08d011e091403480dd23a2023c046824500d2092c0458186811b0254046405191160142046c08f04d2026c048808f01ba47440478269011a024c04dc16d02ce166c0908191025603741814093811e09a40e7409183aa023a037c8b100dd023e04a85fb011d00c63be8030811f02548e8812304d20234093855501f203ec18a81691bcd0236091808b87764d6a044d13522761414896406d850e0304409929100d9021e0aa8d88810b18243e840818f2e1e3411b407b840a062a03cc12f074e07ca03bc7ff05ae0aa45c2406f969e2d643af8b5e80d70074160801880b3004c5b240198032013e00a8a028033005400e80190f7e4c1c1de864b02ca119c1744019803a004400e80190f764c5a00cc015003a192c027878d0f86116402c84a5249a19dc142865d003201ac12b81d280d716b472e8e590a4a37d202cc459003a0eec2a1843f0a4a007400a8f5906e20dbc19282790cba01ec096804c809f0054252801d0c960652026c01316b50116129856c807702ac081401d861e00560268541002a)))) (q (q (ReplayFast.packedGroup 6 0x75a02bc78302f2006a02ac1790f060a4400d4045a376114c09140398026015a014c00d0cf1006e82c801b00523eec0438043090e415c17b80388053125404340218eee015200dd28920a9000e06b801b00520084013800d008a004c4d0805d00b2042459f840116ce2d3c3d7874300224cb43e18b6116ae133424181a70e321c4c461910505fa000a029c20900a6480202ec25d146d0116022801b00420bbc7a981c2808b076c00dc00d003617f406b86768037008400d4029804e00541cc80290f7e008400684ab0636034433b402981ae0352010c64701ae12ba00eca39018a258200cd1bb00d9003600e8019004200343be84dd04424d6c37287770022280a001c00311a50086010800d00660074325866f04e1008600e80b30f72029c98b800d0166280a00ec01d001a0c3a00ec00d005100660068014802f146403e400d8156006408d80fb0486036400b888b001a034c23f85a9008a050410e400d81ba006408d80fb0602003426e877d0439003606e91d10026006408d80fb001a034c06c8025003a056427591c71689007604980dd00324bd404a808d04be021c00993450486005c00685690aea01bc2e9401984ca025c093401784ca0272006c265013a4bd405580dd0225000e001844b003a1a82001c05d001a005c00182f70031000e03980b10ede00843ab85b90ece021400140b1801a28bc00b40858c0e06bc1a9850d03fa057a039c771003a113435040398cba032a010c0b700190076039878b003a025c00b808700421d9c00a80188043025c006848d0e3a005401c401d802e008436c86b300e610a43b88459022a1ccc43a8ded1102005c3998e130eee1dcc072801d01621c7423a8748804301cc010878a80e746ec006402180e613fc28380b5010a008205ac003001a005c3b1876706da0332039c0b510ca1f2403940b58b7a16fc04284e709ca00142f28422810b226c43980739222045c22b876e80470a945b8400d801a02d436c400d801a021400b877d00061acc9ee80231bda1584039876e816b003404285b9002e000c0ba87630b7a16fc09c86ad09da228c42480b506ea4faa05ac0170e6e1d5c1a38327079a2a643a4408580ba106408f8086801b005c04286d90d6600343b780b50e66384a05ac74100ba00d420c85bd0b76047c3b3850d03f6168445f886b083d003604286d900ba10643a085bd0b76181c011811f0ece14340fd800d0f95008e02e8607002e1d0401184d50e39008e32e860d00461b32042c74100ba005c042877d010e123c38e8d230cba009c00a8224810b017428388fd113a22f420c87410b7a16ec08f88ff0ecd01ce3fc807281071df407886e680bb4a243c540218d5a04e401040178da2017404192890f161d0401a813b0db2182426a871d0cba03bc3b780170006047428587670abe3754042847d016a48e448640ef8cea19dc32087bb10d21a640774017806a04ec36c860909aa1c7400b851110ca1f2408e876f08ae112c08c411d806a04746d486a10eba02140908766815f0094057410d81de043494385270ac20152090c5bd0b76109c24c850b0fe5020e02e8082823f1d043b384990f15047620b9203122104663508117822a1dc202ec2f700ba045c90a405da3761c743c5811900d21b4402e850b0a0a14443b386d909e2000a02ec05d0e9211d44388865110622fc44f86d1022e19e43ae811900d2246c36c811d0ece13c400b8002823b16f42dd848d0b3d04665018117822e1f0c06b80a7262e4a4a08bc027002a004c2dd8b60822b17042df88de8227004c14f406da59e0882020c06d000d00460089316803b010400e40618082018201ec04100790066020801881170104045411180820cca087c0410745043602084128217010419f410780820c12040c0410101028e02080a2820b01042364103808209ca07fc041037103f6020831081f301040e040f5808212b2079c041048d03c6020823e81df01040d240e980820572072c041023d01ce020807280ab010402a40e380820a72070c041040d036e32f8093002a19da066c13f27d9032e949935b103a009c11640af80be09fa031c44f015e2ab2026c0630099030602f8376809f01043be833280834a240278041016f017c9ad4041808218bc05b80c1289e280a060c2f7009d02de02782f7004e013c4bd8013008218bc06080cb1c3a0be474886951685013e05b80cd012e013a065c0690026030420280cb07b20dfc59f8d5d05f23862027c04f008218bca2740bd817a00aa066c0410c5e030414382c7000e489c21840b7884a489c0354041816e0bdc02040b78082049400a404180823b0c06680bf0fea393c05b80cb1cf90106201932d008203843fa80da81c302fc06640418806030499680411c81036e05b8da31c32032c70e40cd824a1212065c013018210141bd8b4a816f0b0c202805f0e7a0f0a054c5110c12372a042c5250109029601b851100fd021615f80230975017e02f808505824ac2042d289010a0094035408580be4744035405f84ea0bdc02f407f810a105a012c07f0049017e02f8014805b193c016896c81431b6c95c840880f70b9403d4093804e024a00ec01d023e197433a867108ae005409183d52806180c0bf877e803b009c325801c813f005433a409385e63a5a043c07703a5020e055801480ef005403ac0970bf5) (ReplayFast.packedGroup 5 0x43c02985428053009c33c802184ea4a4c055401f800a0d8200ec43f0a99000601380e7003a4d6c02f91bb014e010c01380010d3a1eec3e18027103a0bbc45589051eb2129408088b7007600e4043801f000644fc8a5848d22aa020c026401f84c603e4020401d8c9648b200dc027005100563b98020801f003c002877b0efa00540688032802b003c002809e801f1dec3ba866f0cd2029c00f400b80d2076a002c00b012e01a4002877b0eea003c336801b0062150c94481a301fe063c0858015035a259402881b28037002c007866d00d2009c22580150a86193403080ab119a0c2a00ac0930eea002c25b866d00d2001429b810b0306495a007c00b00d2009c002877b0eea003c0728f0701c2150c01781da801f002c04b8027001a1dec2d7896d001e46ec90a8f071da2033c045803c801f025c091809708b2009c48680930eea002c25b8069000a00343bd877d185a233400788ad0a5600fc082807900aa02e403d8064801f009c006939912da243401f84428017002c336826b012e00340558555008603f2005c02700ea19d2002c77b0eea003c0058097000a0f6c135809701e6024419e89c8800b003c002866d0062002c03480b30a86042c036400b802a001600692890efa002c01a8ffb001e3fe4302805d0eba3fbc01b8ff5003a1a8c282801b00ae00cc387853b0daa08342d788eb000a151436b40578c0a01a404b81791ec60d140504037806a002c7f7805d001e1dec3be803700ae00ca01bcfed1ff618f4456810d09f2006c7f280bb006e02a202bc77b00d2004c01580a700ae0434037403581ce008e03485151d72008a00ecffb1fda3fbc7fa83590d460292005c00d0efa01743bd800f001622b4019801d0047023c00d401d8eea14c42d780690ef605e41a484d701da1c0c0868e87008e0d02005c00d00e6002c2a0801300ad002e039877d001e18f43bd875d068a01f4967810d001644ec89a8089225a1a8c01a807e80171df4007807300fa05341a2800b00ba15d402c80630a7615040428aad027a008c0fa85d3118e200427d801c810b021404380c7130e26144bc835712bd021606180c913d227bc4b489ed0312118a03ec3450efa1c3c3ae801b01824a2427c853300fa07e4566407da2761b748964073817e01743be803300ba25b400780690a86025c2ee830707b5017633780a7001e1dec34e400f801e192c06f400f8efa017401980690ef61dd4072805d0c9e0034055806d001a01a4007806f801a006c171808e80bb1dd4070854100ba01bc00a8f0680df03b4036c179059e006a02ec0b31e0d01660068069004e004c0158b45010e4b3c1168c2d0cba)) (q (ReplayFast.packedGroup 4 0x11c9ce865d03d6501a006c44b2435002e00487bb0cd211140058689089a001c0388435260e038a005c4450012002c22680068017111433786690f76009c0048071086a48a427480ff001a03ac073800f0029002603b800b001100562518257010d00260358005808a0014004809700d2009c22c804f002a04443bb87730cda103c07988b910f6061407a4015800a009c0228009012e013c22c8069010219e40818f0701e2103c2958542800b01dc0048015004e006433c8005002d006600c801500d2006c0098054803300540138679121a0014207803f0b12009c33c8015000a103c03485430012004c0e98019155a02b48ba9155235646b41ec87190a350066004809704ca00642f988e9003a116200ac015012e02ba005c05f009500260048097004e002c01280e9003e0184228802c803f00240138097004a041a00ad28901350026004800ba6b602aa004c021005203b4004864301c21e5c0514009805200142078097005e005430e801f001a1b8c00580870046019c76884410012084a00fc029003e0056015802901da00540178005081e024c04b80690896150c034800d0aaa14bc13c82df16ee0302017c02701ee00a4002840f00d200bc3c78ec705760e52017c645005e00a40028248805f00a4002840f01da01a401387770ee6) (q (ReplayFast.packedGroup 2 0x1f049a887bb0cba095c0eb80030b6d001e9448077093a116403b800d00160024226844b088a3d64003807109d22724216800f05de016c72c400f8016111433b865d010e000412b400d889a003c00687bf0f86002421b8077001619dc32e8049062a150a007c00d0f1e0024222800700ee002c06d86770002) (ReplayFast.packedGroup 1 0xee00140098913000e114c05e864b00ee00240009359118202640538011010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33107 : (runProg 6 (evenMask 217) (s33107,get4 s33107 0) p33107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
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
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h82 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R Z6988 u94 94),(R u1 Z3 1)⟩,⟨Z692,(R Z4885 u106 106),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5606 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),Z6260,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3665,(R Z7154 u104 104),(R Z165 u36 36)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R Z5037 u106 106),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨(R Z1920 u102 102),(R Z5795 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z6454,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,(R Z7468 u104 104),(R u79 Z344 79)⟩,⟨Z1155,(R (R (R Z5211 u32 32) u87 87) u96 96),Z1155,Z1155⟩,⟨Z2142,Z5903,Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z6588,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R Z4761 u106 106),(R Z7741 u104 104),Z512⟩,⟨Z1363,(R Z5402 u106 106),Z1363,Z1363⟩,⟨Z2354,Z6064,Z2354,Z2354⟩,⟨(R u63 Z3232 63),(R Z6782 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,Z7023,(R u65 Z27 65)⟩,⟨(R Z722 u94 94),Z4905,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1735 u36 36),Z5683,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6306 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,(R Z7321 u94 94),(R u1 Z201 1)⟩,⟨Z970,(R Z5064 u102 102),Z970,Z970⟩,⟨Z1977,(R Z5813 u102 102),Z1977,Z1977⟩,⟨(R u49 Z2914 49),Z6484,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4037,(R Z7614 u104 104),(R Z401 u104 104)⟩,⟨Z1247,(R (R Z5266 u32 32) u96 96),Z1247,Z1247⟩,⟨(R Z2212 u44 44),Z5960,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),Z6620,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z562,(R (R Z4788 u32 32) u96 96),(R Z7799 u104 104),Z562⟩,⟨Z1402,(R (R (R Z5461 u32 32) u87 87) u96 96),Z1402,Z1402⟩,⟨Z2370,Z6092,Z2370,Z2370⟩,⟨(R u127 Z3258 127),(R (R Z6832 u94 94) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3551,(R Z7075 u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z747 79),(R (R (R Z4955 u32 32) u87 87) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R (R Z5726 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u100 Z2679 100),Z6338,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z256,Z3756,(R Z7355 u104 104),Z256⟩,⟨(R u82 Z1010 82),(R (R Z5116 u32 32) u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2033,Z5834,Z2033,Z2033⟩,⟨Z2961,(R Z6520 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4520 u32 32) u96 96) u102 102),Z7646,(R u65 Z441 65)⟩,⟨(R Z1286 u81 81),(R (R Z5320 u87 87) u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5999,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3127 63),Z6662,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4827 u32 32) u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1441 u96 96),(R (R Z5536 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6130,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),Z6893,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7118 u94 94),(R u65 Z115 65)⟩,⟨(R u15 Z767 15),(R (R Z5006 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1875,(R (R Z5743 u32 32) u96 96),Z1875,Z1875⟩,⟨(R u113 Z2738 113),Z6420,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z294,Z3799,Z7430,Z294⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z5161 u102 102),(R (R Z1072 u81 81) u87 87),(R (R Z1072 u81 81) u87 87)⟩,⟨Z2096,Z5856,Z2096,Z2096⟩,⟨Z2995,Z6556,Z2995,Z2995⟩⟩,⟨⟨Z483,Z4735,Z7684,Z483⟩,⟨(R Z1314 u18 18),(R (R Z5369 u32 32) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2327,Z6032,Z2327,Z2327⟩,⟨Z3184,Z6716,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4857 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1495 u94 94),(R Z5567 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2509 49),Z6158,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,Z6943,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R Z6994 u104 104),(R u1 Z7 1)⟩,⟨Z697,Z4889,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5643,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6272,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3680,Z7160,(R u100 Z176 100)⟩,⟨Z922,Z5042,Z922,Z922⟩,⟨Z1926,(R (R Z5800 u102 102) u106 106),Z1926,Z1926⟩,⟨(R u127 Z2840 127),Z6460,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3878,Z7485,(R u24 Z356 24)⟩,⟨(R u24 Z1188 24),(R (R Z5236 u32 32) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2146,Z5918,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z6598,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4766,(R Z7748 u104 104),(R u15 Z519 15)⟩,⟨Z1369,(R Z5419 u87 87),Z1369,Z1369⟩,⟨Z2358,Z6070,Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z6789,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3519,Z7035,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z728 15),Z4913,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5701,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6312,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3718,(R Z7336 u104 104),(R u1 Z213 1)⟩,⟨Z978,Z5070,Z978,Z978⟩,⟨Z1989,(R Z5818 u106 106),Z1989,Z1989⟩,⟨(R u49 Z2929 49),(R Z6494 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4148 u32 32) u96 96),Z7629,(R (R Z405 u88 88) u104 104)⟩,⟨Z1262,(R Z5284 u102 102),Z1262,Z1262⟩,⟨(R u108 Z2219 108),Z5978,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3105 108),(R Z6631 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z573,Z4795,(R Z7819 u104 104),Z573⟩,⟨Z1409,(R Z5486 u87 87),Z1409,Z1409⟩,⟨Z2384,Z6106,Z2384,Z2384⟩,⟨(R u127 Z3262 127),Z6844,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,Z7095,(R u65 Z70 65)⟩,⟨(R u79 Z751 79),(R Z4972 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1848 100),(R (R Z5731 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2691,Z6348,Z2691,Z2691⟩⟩,⟨⟨Z267,Z3761,(R Z7370 u104 104),Z267⟩,⟨Z1023,(R (R (R Z5139 u32 32) u96 96) u102 102),Z1023,Z1023⟩,⟨Z2040,(R Z5840 u106 106),Z2040,Z2040⟩,⟨Z2977,(R Z6532 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4536 u32 32) u96 96),Z7656,(R u65 Z452 65)⟩,⟨Z1291,Z5339,Z1291,Z1291⟩,⟨Z2301,Z6007,Z2301,Z2301⟩,⟨(R u63 Z3140 63),Z6671,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4836,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1446 u96 96),(R (R Z5540 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6136,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,Z6900,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z7124 u94 94),(R u65 Z126 65)⟩,⟨(R u79 Z789 79),(R (R Z5010 u32 32) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1886,(R (R Z5747 u32 32) u96 96),Z1886,Z1886⟩,⟨(R u118 Z2781 118),Z6428,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3830,(R (R Z7437 u94 94) u104 104),(R Z298 u102 102)⟩,⟨(R u24 Z1079 24),(R Z5173 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2107,Z5860,Z2107,Z2107⟩,⟨(R Z3013 u114 114),Z6566,(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨Z488,(R Z4742 u102 102),(R Z7693 u94 94),Z488⟩,⟨(R u82 Z1322 82),(R Z5382 u102 102),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2339,Z6043,Z2339,Z2339⟩,⟨(R Z3199 u54 54),Z6730,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4870 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,Z5572,Z1505,Z1505⟩,⟨(R u49 Z2514 49),Z6167,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3373,Z6963,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,Z7000,(R u1 Z15 1)⟩,⟨Z708,Z4893,Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5658 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6284,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3689,Z7171,(R u100 Z183 100)⟩,⟨Z951,Z5046,Z951,Z951⟩,⟨Z1933,(R Z5804 u102 102),Z1933,Z1933⟩,⟨Z2859,(R Z6466 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z366,Z3882,Z7577,Z366⟩,⟨(R u24 Z1195 24),Z5253,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2156,Z5931,Z2156,Z2156⟩,⟨Z3073,(R Z6604 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z543 79),(R Z4775 u102 102),Z7755,(R u79 Z543 79)⟩,⟨Z1389,(R (R (R Z5443 u32 32) u87 87) u96 96),Z1389,Z1389⟩,⟨Z2362,(R Z6076 u104 104),Z2362,Z2362⟩,⟨(R u127 Z3250 127),(R Z6818 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R Z7061 u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z735 15),(R (R Z4926 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2654,Z6319,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R Z7345 u94 94),(R u65 Z227 65)⟩,⟨(R u24 Z988 24),Z5084,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2015,Z5823,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z6500 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4260,(R Z7635 u94 94),(R u1 Z414 1)⟩,⟨Z1268,(R Z5292 u106 106),Z1268,Z1268⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5986 u94 94),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3109 108),(R Z6640 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z582,Z4813,Z7837,Z582⟩,⟨Z1423,(R Z5514 u106 106),Z1423,Z1423⟩,⟨(R Z2397 u106 106),Z6118,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3267 63),Z6870,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,Z7106,(R u1 Z90 1)⟩,⟨(R u79 Z755 79),Z4978,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z5735 u32 32) u96 96) u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2700,(R Z6408 u94 94),Z2700,Z2700⟩⟩,⟨⟨Z272,Z3765,(R Z7382 u104 104),Z272⟩,⟨Z1044,(R (R Z5144 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2050,(R Z5845 u106 106),Z2050,Z2050⟩,⟨Z2982,Z6538,Z2982,Z2982⟩⟩,⟨⟨Z471,(R (R Z4541 u32 32) u96 96),Z7666,Z471⟩,⟨Z1298,Z5358,Z1298,Z1298⟩,⟨Z2312,Z6018,Z2312,Z2312⟩,⟨(R u127 Z3154 127),Z6692,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4845,Z618,Z618⟩,⟨Z1456,(R Z5553 u102 102),Z1456,Z1456⟩,⟨(R Z2475 u44 44),(R Z6143 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,Z6922,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R Z7130 u104 104),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5023 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1894,(R (R Z5751 u32 32) u96 96),Z1894,Z1894⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6438,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3848,(R Z7446 u104 104),(R u15 Z309 15)⟩,⟨(R u82 Z1108 82),Z5179,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2125,Z5868,Z2125,Z2125⟩,⟨Z3018,Z6571,Z3018,Z3018⟩⟩,⟨⟨Z499,Z4751,(R (R Z7705 u94 94) u104 104),Z499⟩,⟨(R u82 Z1329 82),(R Z5386 u102 102),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2345,Z6052,Z2345,Z2345⟩,⟨(R Z3203 u54 54),Z6742,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z678,(R Z4874 u102 102),Z678,Z678⟩,⟨Z1509,Z5583,Z1509,Z1509⟩,⟨(R u49 Z2518 49),Z6244,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,Z6974,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z7016 u104 104),(R u65 Z21 65)⟩,⟨(R Z718 u94 94),Z4898,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1712,(R (R Z5662 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6298,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3697,Z7298,(R u100 Z187 100)⟩,⟨(R (R Z965 u81 81) u87 87),Z5050,(R (R Z965 u81 81) u87 87),(R (R Z965 u81 81) u87 87)⟩,⟨Z1942,(R Z5808 u102 102),Z1942,Z1942⟩,⟨(R u118 Z2886 118),Z6472,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z375,(R (R Z3930 u32 32) u96 96),(R Z7590 u104 104),Z375⟩,⟨(R u24 Z1205 24),(R (R Z5262 u32 32) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨Z3086,Z6615,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),Z4783,Z7765,(R u79 Z551 79)⟩,⟨Z1394,(R (R (R (R Z5457 u32 32) u87 87) u96 96) u106 106),Z1394,Z1394⟩,⟨Z2366,Z6087,Z2366,Z2366⟩,⟨(R u127 Z3254 127),Z6826,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3543,Z7070,(R u65 Z62 65)⟩,⟨(R u79 Z743 79),(R Z4943 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5722 u32 32) u96 96) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2670 u36 36),Z6326,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R Z7350 u94 94),(R u65 Z238 65)⟩,⟨(R u82 Z999 82),(R (R Z5104 u32 32) u96 96),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2025 u104 104),Z5827,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6508 u94 94) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4328 u32 32) u87 87) u96 96),(R Z7640 u94 94),(R u1 Z426 1)⟩,⟨Z1277,Z5302,Z1277,Z1277⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5992,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3114 108),(R Z6651 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4819 u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1430,Z5528,Z1430,Z1430⟩,⟨Z2401,Z6123,Z2401,Z2401⟩,⟨(R u127 Z3291 127),Z6886,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R Z7111 u104 104),(R u1 Z101 1)⟩,⟨(R u15 Z760 15),(R Z4995 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5739 u32 32) u96 96),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6414,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z284,Z3774,(R Z7423 u94 94),Z284⟩,⟨Z1058,(R Z5157 u102 102),Z1058,Z1058⟩,⟨Z2083,(R Z5852 u106 106),Z2083,Z2083⟩,⟨Z2989,(R Z6544 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z478,(R (R Z4552 u32 32) u96 96),(R Z7672 u104 104),Z478⟩,⟨Z1307,(R (R Z5365 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2318,Z6027,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6706,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z643,(R (R Z4853 u32 32) u96 96),Z643,Z643⟩,⟨Z1469,(R Z5558 u102 102),Z1469,Z1469⟩,⟨(R Z2479 u44 44),Z6148,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3328,(R Z6935 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z152,Z3649,Z7136,Z152⟩,⟨(R u82 Z904 82),Z5030,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1912,(R Z5791 u102 102),Z1912,Z1912⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),Z6447,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3860,(R Z7461 u104 104),(R u79 Z328 79)⟩,⟨(R u24 Z1130 24),Z5188,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2133 u106 106),Z5879,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),Z6578,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4755,(R (R Z7717 u94 94) u104 104),(R Z508 u106 106)⟩,⟨Z1341,Z5393,Z1341,Z1341⟩,⟨Z2350,(R Z6059 u94 94),Z2350,Z2350⟩,⟨Z3215,Z6767,Z3215,Z3215⟩⟩,⟨⟨Z688,Z4879,Z688,Z688⟩,⟨Z1519,(R (R Z5602 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2531 113),(R Z6252 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z6979,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z6989 u94 94),(R u1 Z4 1)⟩,⟨Z693,(R Z4886 u106 106),Z693,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5607 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6264,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩⟩,⟨⟨(R Z166 u36 36),Z3666,(R Z7155 u104 104),(R Z166 u36 36)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u114 114),(R Z5038 u106 106),(R (R u82 (R Z914 u81 81) 82) u114 114),(R (R u82 (R Z914 u81 81) 82) u114 114)⟩,⟨(R Z1922 u102 102),(R (R Z5796 u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6455,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z349 u87 87),Z3873,(R Z7470 u104 104),(R Z349 u87 87)⟩,⟨(R u24 Z1183 24),Z5222,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2143,(R Z5911 u94 94),Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z6590,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4763,Z7742,(R u15 Z513 15)⟩,⟨Z1364,Z5404,Z1364,Z1364⟩,⟨Z2355,Z6066,Z2355,Z2355⟩,⟨(R u63 Z3233 63),Z6783,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z7026,(R u65 Z28 65)⟩,⟨(R Z723 u94 94),Z4909,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1736 u36 36),(R Z5687 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6308 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3706,Z7331,(R u1 Z206 1)⟩,⟨(R u24 Z975 24),Z5065,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1978,(R Z5814 u102 102),Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6490,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4039,(R Z7615 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1254,(R (R Z5267 u32 32) u96 96),Z1254,Z1254⟩,⟨(R Z2214 u44 44),Z5966,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),Z6626,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z565,(R Z4790 u102 102),(R Z7800 u104 104),Z565⟩,⟨Z1403,(R (R (R Z5462 u32 32) u87 87) u96 96),Z1403,Z1403⟩,⟨Z2373,Z6098,Z2373,Z2373⟩,⟨(R u127 Z3259 127),(R Z6835 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3553,Z7078,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z748 79),(R Z4964 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R (R Z5728 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u100 Z2681 100),Z6339,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z261,Z3758,Z7356,Z261⟩,⟨(R u82 Z1011 82),(R Z5120 u106 106),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2034,Z5835,Z2034,Z2034⟩,⟨Z2965,(R Z6522 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4524 u32 32) u96 96),Z7648,(R u65 Z447 65)⟩,⟨(R Z1287 u81 81),(R Z5324 u87 87),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6000,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3128 63),Z6663,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4829 u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1442 u96 96),(R (R Z5537 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6131,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6894 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R Z7120 u94 94),(R u65 Z116 65)⟩,⟨(R u79 Z785 79),(R (R Z5007 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1879,(R (R Z5744 u32 32) u96 96),Z1879,Z1879⟩,⟨(R u113 Z2739 113),(R Z6423 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3800,(R Z7434 u94 94),(R Z295 u102 102)⟩,⟨(R (R Z1075 u81 81) u87 87),(R Z5163 u102 102),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨Z2099,Z5857,Z2099,Z2099⟩,⟨Z2998,Z6558,Z2998,Z2998⟩⟩,⟨⟨Z484,Z4737,(R Z7689 u94 94),Z484⟩,⟨(R u82 Z1316 82),(R (R Z5370 u32 32) u96 96),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2329,Z6038,Z2329,Z2329⟩,⟨Z3189,Z6719,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4858 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1496 u94 94),(R Z5568 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2510 49),Z6159,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,Z6945,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z6995,(R u1 Z8 1)⟩,⟨Z702,Z4890,Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6278,Z2594,Z2594⟩⟩,⟨⟨(R u100 Z177 100),Z3682,Z7162,(R u100 Z177 100)⟩,⟨Z939,Z5043,Z939,Z939⟩,⟨Z1928,(R (R Z5801 u102 102) u106 106),Z1928,Z1928⟩,⟨(R u127 Z2846 127),Z6462,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3879,Z7487,(R u24 Z359 24)⟩,⟨(R u24 Z1189 24),(R (R Z5247 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2153,Z5922,Z2153,Z2153⟩,⟨(R u127 Z3063 127),Z6599,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4770,(R Z7750 u104 104),(R u15 Z525 15)⟩,⟨Z1370,(R (R (R Z5420 u32 32) u87 87) u96 96),Z1370,Z1370⟩,⟨Z2359,Z6071,Z2359,Z2359⟩,⟨(R u63 Z3247 63),Z6790,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z7053,Z35⟩,⟨(R u15 Z730 15),Z4916,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1782,Z5704,Z1782,Z1782⟩,⟨(R u113 Z2636 113),Z6314,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z7340,(R u65 Z221 65)⟩,⟨Z979,Z5074,Z979,Z979⟩,⟨Z2001,(R Z5819 u106 106),Z2001,Z2001⟩,⟨(R u49 Z2930 49),(R Z6495 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,(R (R Z4212 u32 32) u96 96),Z7631,Z406⟩,⟨Z1264,(R Z5285 u106 106),Z1264,Z1264⟩,⟨(R u108 Z2223 108),Z5980,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3106,(R Z6632 u104 104),Z3106,Z3106⟩⟩,⟨⟨Z576,Z4796,(R Z7827 u104 104),Z576⟩,⟨Z1410,(R Z5495 u87 87),Z1410,Z1410⟩,⟨Z2390,Z6108,Z2390,Z2390⟩,⟨(R u127 Z3263 127),Z6847,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3564,(R Z7096 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z752 79),Z4973,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5732 u32 32) u96 96) u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2692 100),Z6402,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z268,Z3762,(R Z7377 u104 104),Z268⟩,⟨Z1025,(R (R Z5140 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2044,(R Z5841 u106 106),Z2044,Z2044⟩,⟨Z2978,Z6534,Z2978,Z2978⟩⟩,⟨⟨Z455,(R (R Z4537 u32 32) u96 96),(R Z7660 u104 104),Z455⟩,⟨Z1292,(R (R Z5341 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2302,Z6008,Z2302,Z2302⟩,⟨(R u127 Z3151 127),Z6672,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4837,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1447,(R (R Z5541 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2454,Z6138,Z2454,Z2454⟩,⟨Z3319,Z6917,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R Z7125 u94 94),(R u65 Z127 65)⟩,⟨(R u79 Z793 79),(R (R Z5011 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1891,(R (R Z5748 u32 32) u96 96),Z1891,Z1891⟩,⟨(R u118 Z2783 118),Z6434,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R Z299 u102 102),Z3842,(R Z7440 u94 94),(R Z299 u102 102)⟩,⟨Z1084,(R Z5174 u106 106),Z1084,Z1084⟩,⟨Z2108,Z5863,Z2108,Z2108⟩,⟨(R (R Z3015 u106 106) u114 114),Z6567,(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨Z491,(R Z4744 u106 106),(R Z7694 u94 94),Z491⟩,⟨(R u82 Z1323 82),(R (R Z5383 u102 102) u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2342,Z6044,Z2342,Z2342⟩,⟨Z3200,Z6736,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),(R Z4871 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,Z5577,Z1506,Z1506⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,Z6970,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z7009 u104 104),(R u1 Z18 1)⟩,⟨Z710,Z4894,Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5659 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6290,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z184,Z3690,Z7294,Z184⟩,⟨Z952,Z5047,Z952,Z952⟩,⟨Z1935,(R Z5805 u102 102),Z1935,Z1935⟩,⟨(R u24 Z2877 24),(R Z6467 u104 104),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z369 24),Z3883,(R (R Z7581 u94 94) u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1198 24),(R (R (R Z5259 u32 32) u96 96) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2158 u44 44),Z5939,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3075,Z6607,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z544 79),Z4776,Z7756,(R u79 Z544 79)⟩,⟨Z1390,(R Z5453 u87 87),Z1390,Z1390⟩,⟨Z2363,Z6078,Z2363,Z2363⟩,⟨(R u127 Z3251 127),Z6819,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7062,(R u1 Z40 1)⟩,⟨(R u15 Z737 15),(R Z4930 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5719 u32 32) u96 96) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z6320,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R (R Z7346 u94 94) u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z989 24),(R Z5090 u87 87),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2016,Z5824,Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z6503 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4272 u32 32) u96 96),(R (R Z7636 u94 94) u104 104),(R u1 Z415 1)⟩,⟨Z1271,Z5299,Z1271,Z1271⟩,⟨(R u108 Z2274 108),(R Z5988 u94 94),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3111 108),(R Z6643 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z586,(R (R Z4815 u32 32) u96 96),Z7839,Z586⟩,⟨Z1424,(R (R Z5521 u32 32) u96 96),Z1424,Z1424⟩,⟨(R Z2398 u102 102),Z6120,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3269 63),Z6873,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R Z7107 u94 94),(R u1 Z91 1)⟩,⟨(R u79 Z757 79),(R (R Z4980 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z5736 u32 32) u96 96) u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2712 49),Z6410,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z275,Z3767,Z7387,Z275⟩,⟨Z1046,(R (R Z5145 u32 32) u96 96),Z1046,Z1046⟩,⟨(R Z2051 u36 36),(R Z5847 u106 106),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2984,Z6539,Z2984,Z2984⟩⟩,⟨⟨Z472,(R (R Z4543 u32 32) u96 96),(R Z7667 u104 104),Z472⟩,⟨Z1300,Z5359,Z1300,Z1300⟩,⟨Z2313,Z6019,Z2313,Z2313⟩,⟨(R u127 Z3162 127),Z6698,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1466,(R Z5554 u102 102),Z1466,Z1466⟩,⟨(R Z2476 u44 44),(R Z6144 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,(R Z6925 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3644,Z7131,Z139⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5024 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1896,(R (R Z5752 u32 32) u96 96),Z1896,Z1896⟩,⟨(R u118 (R Z2801 u114 114) 118),Z6440,(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,Z7449,(R u15 Z315 15)⟩,⟨(R u118 (R u82 Z1109 82) 118),Z5181,(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨Z2128,Z5869,Z2128,Z2128⟩,⟨(R u63 Z3023 63),Z6572,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z502,Z4752,(R Z7708 u94 94),Z502⟩,⟨Z1330,(R Z5387 u102 102),Z1330,Z1330⟩,⟨Z2347,Z6054,Z2347,Z2347⟩,⟨(R u118 Z3208 118),Z6744,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z679,(R Z4876 u106 106),Z679,Z679⟩,⟨Z1510,(R (R Z5587 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2520 49),Z6246,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3395,(R Z6975 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7018 u104 104),(R u65 Z23 65)⟩,⟨Z719,Z4899,Z719,Z719⟩,⟨Z1730,(R Z5674 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2621 113),Z6300,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z188,Z3699,Z7303,Z188⟩,⟨(R (R Z966 u81 81) u87 87),Z5053,(R (R Z966 u81 81) u87 87),(R (R Z966 u81 81) u87 87)⟩,⟨(R Z1945 u54 54),(R Z5810 u102 102),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2896 118),Z6478,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z380,(R (R Z4005 u32 32) u96 96),Z7596,Z380⟩,⟨(R (R u24 Z1207 24) u32 32),(R (R Z5263 u32 32) u96 96),(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨Z2203,Z5955,Z2203,Z2203⟩,⟨Z3089,Z6616,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z555 79),(R Z4784 u87 87),Z7767,(R u79 Z555 79)⟩,⟨Z1396,(R (R (R Z5458 u32 32) u87 87) u96 96),Z1396,Z1396⟩,⟨Z2367,Z6088,Z2367,Z2367⟩,⟨(R u127 Z3255 127),Z6828,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R Z7071 u94 94),(R u65 Z63 65)⟩,⟨(R u79 Z744 79),(R Z4945 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1798 100),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2671 u36 36),Z6334,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R Z7352 u94 94),(R u65 Z239 65)⟩,⟨(R u82 Z1000 82),(R Z5106 u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2027 u104 104),Z5828,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6512 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4380 u32 32) u96 96),(R Z7642 u94 94),(R u65 Z434 65)⟩,⟨(R Z1282 u81 81),Z5303,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5994,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3115,(R Z6652 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R Z590 u44 44),Z4821,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1434,(R (R (R Z5533 u32 32) u96 96) u102 102),Z1434,Z1434⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6124,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z6889,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,Z7112,(R u1 Z102 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5003 u32 32) u96 96) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R (R Z5740 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6416,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z285,Z3793,Z7424,Z285⟩,⟨Z1069,(R (R Z5158 u102 102) u106 106),Z1069,Z1069⟩,⟨Z2084,Z5853,Z2084,Z2084⟩,⟨Z2990,Z6547,Z2990,Z2990⟩⟩,⟨⟨Z480,(R (R Z4593 u102 102) u106 106),Z7674,Z480⟩,⟨(R Z1309 u18 18),(R (R (R Z5366 u32 32) u96 96) u106 106),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2319,Z6028,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6707,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4854 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,(R Z5559 u106 106),Z1470,Z1470⟩,⟨(R u108 Z2492 108),Z6154,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3351,Z6936,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z158,Z3651,(R Z7145 u104 104),Z158⟩,⟨(R u82 Z907 82),Z5031,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1913,(R Z5792 u102 102),Z1913,Z1913⟩,⟨Z2806,Z6448,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3861,Z7464,(R u79 Z331 79)⟩,⟨(R u24 Z1132 24),Z5189,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2134 u106 106),Z5882,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),Z6579,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z509 u106 106),Z4756,(R Z7719 u94 94),(R Z509 u106 106)⟩,⟨Z1343,Z5394,Z1343,Z1343⟩,⟨Z2351,(R Z6060 u94 94),Z2351,Z2351⟩,⟨(R u118 Z3217 118),(R Z6768 u94 94),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z689,Z4880,Z689,Z689⟩,⟨Z1520,(R (R Z5603 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u113 Z2532 113),Z6254,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z6981,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R Z6991 u94 94),(R u1 Z5 1)⟩,⟨Z694,(R Z4887 u106 106),Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5625 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6266 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3668,(R Z7157 u104 104),(R Z167 u36 36)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u114 114),(R Z5039 u106 106),(R (R u82 (R Z915 u81 81) 82) u114 114),(R (R u82 (R Z915 u81 81) 82) u114 114)⟩,⟨Z1923,(R (R Z5797 u102 102) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6456,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z3874,(R Z7471 u104 104),Z353⟩,⟨(R u24 Z1185 24),(R (R Z5224 u32 32) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2144,Z5914,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z6591,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4764,Z7744,(R u15 Z517 15)⟩,⟨Z1366,Z5412,Z1366,Z1366⟩,⟨Z2356,Z6067,Z2356,Z2356⟩,⟨(R u63 Z3235 63),Z6785,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z7031,(R u65 Z30 65)⟩,⟨(R u15 Z726 15),(R (R Z4910 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1737,(R Z5689 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2633 113),Z6310,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3710,(R Z7332 u94 94),(R u1 Z207 1)⟩,⟨(R u24 Z976 24),(R Z5066 u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1983,(R Z5816 u102 102),Z1983,Z1983⟩,⟨(R u49 Z2921 49),Z6491,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4080 u32 32) u96 96),(R Z7617 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1259,(R Z5277 u102 102),Z1259,Z1259⟩,⟨(R u108 Z2217 108),Z5968,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3099,Z6627,Z3099,Z3099⟩⟩,⟨⟨Z567,Z4791,(R Z7802 u104 104),Z567⟩,⟨Z1404,(R (R (R Z5463 u32 32) u87 87) u96 96),Z1404,Z1404⟩,⟨Z2377,Z6099,Z2377,Z2377⟩,⟨(R u127 Z3260 127),(R Z6838 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,Z7079,(R u65 Z68 65)⟩,⟨(R u79 Z749 79),(R (R Z4968 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5729 u32 32) u96 96),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u100 Z2683 100),Z6346,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z262,Z3759,Z7361,Z262⟩,⟨(R u82 Z1012 82),(R (R Z5127 u32 32) u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2038,(R Z5838 u106 106),Z2038,Z2038⟩,⟨Z2968,(R Z6524 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4528 u32 32) u96 96) u106 106),Z7649,(R u65 Z449 65)⟩,⟨Z1288,(R (R Z5329 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2295,(R Z6003 u104 104),Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z6664,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z605,(R Z4831 u106 106),Z605,Z605⟩,⟨(R Z1443 u96 96),(R (R Z5538 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6132,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3316 u96 96),Z6895,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R (R Z7121 u94 94) u104 104),(R u65 Z117 65)⟩,⟨(R u79 Z786 79),(R (R Z5008 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1880,(R (R Z5745 u32 32) u96 96),Z1880,Z1880⟩,⟨(R u113 Z2743 113),(R Z6424 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3823,(R Z7435 u94 94),(R Z296 u102 102)⟩,⟨Z1076,(R Z5164 u102 102),Z1076,Z1076⟩,⟨Z2104,Z5858,Z2104,Z2104⟩,⟨Z3004,Z6559,Z3004,Z3004⟩⟩,⟨⟨Z485,Z4738,(R (R Z7690 u94 94) u104 104),Z485⟩,⟨Z1317,(R (R Z5371 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2330,Z6040,Z2330,Z2330⟩,⟨Z3196,(R Z6720 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),(R Z4868 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1497 u94 94),(R Z5569 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2511 49),Z6160,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,Z6959,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,Z6997,(R u1 Z9 1)⟩,⟨Z704,Z4891,Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5655 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z6280,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3684,Z7167,(R u100 Z180 100)⟩,⟨Z940,Z5044,Z940,Z940⟩,⟨Z1929,(R Z5802 u102 102),Z1929,Z1929⟩,⟨(R u127 Z2849 127),Z6464,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z364,Z3880,(R Z7567 u94 94),Z364⟩,⟨(R u24 Z1192 24),(R Z5249 u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2154,Z5923,Z2154,Z2154⟩,⟨Z3068,Z6600,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),Z4772,(R Z7751 u104 104),(R u15 Z531 15)⟩,⟨Z1382,(R Z5431 u87 87),Z1382,Z1382⟩,⟨Z2360,Z6072,Z2360,Z2360⟩,⟨(R u127 Z3248 127),Z6792,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R Z7057 u94 94),(R u1 Z36 1)⟩,⟨(R u15 Z731 15),Z4917,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,Z5707,Z1783,Z1783⟩,⟨Z2645,Z6316,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3722,(R Z7343 u94 94),(R u65 Z225 65)⟩,⟨Z980,(R (R Z5077 u32 32) u96 96),Z980,Z980⟩,⟨Z2002,(R Z5820 u106 106),Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R Z6496 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4225 u106 106),(R Z7633 u94 94),(R u1 Z408 1)⟩,⟨Z1265,Z5286,Z1265,Z1265⟩,⟨(R u108 Z2224 108),Z5982,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),(R Z6638 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z577,Z4797,(R Z7829 u104 104),Z577⟩,⟨Z1414,(R Z5499 u87 87),Z1414,Z1414⟩,⟨(R (R Z2395 u102 102) u106 106),Z6110,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3264,(R Z6865 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z7100 u104 104),Z88⟩,⟨(R u79 Z753 79),Z4974,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z5733 u32 32) u96 96) u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2693 100),Z6404,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z269,Z3763,(R Z7379 u104 104),Z269⟩,⟨Z1037,(R (R (R Z5141 u32 32) u96 96) u106 106),Z1037,Z1037⟩,⟨Z2045,(R Z5842 u106 106),Z2045,Z2045⟩,⟨Z2979,Z6535,Z2979,Z2979⟩⟩,⟨⟨Z459,(R (R Z4539 u32 32) u96 96),Z7661,Z459⟩,⟨Z1294,Z5346,Z1294,Z1294⟩,⟨Z2303,Z6014,Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z6690,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4838 u32 32) u96 96),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1452,(R Z5551 u102 102),Z1452,Z1452⟩,⟨Z2468,Z6139,Z2468,Z2468⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R Z7127 u94 94),(R u65 Z128 65)⟩,⟨(R Z810 u96 96),(R Z5021 u102 102),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1892,(R (R Z5749 u32 32) u96 96),Z1892,Z1892⟩,⟨(R u118 Z2788 118),Z6435,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z300,Z3843,(R Z7441 u94 94),Z300⟩,⟨(R u24 Z1090 24),(R Z5177 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2109,Z5864,Z2109,Z2109⟩,⟨(R (R Z3016 u106 106) u114 114),Z6568,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨Z496,Z4749,(R Z7696 u94 94),Z496⟩,⟨Z1324,(R Z5384 u102 102),Z1324,Z1324⟩,⟨Z2343,Z6050,Z2343,Z2343⟩,⟨(R Z3201 u54 54),(R Z6737 u94 94),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z671,(R Z4872 u102 102),Z671,Z671⟩,⟨Z1507,Z5580,Z1507,Z1507⟩,⟨(R u49 Z2516 49),Z6234,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3376,(R Z6971 u94 94),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7012,(R u65 Z19 65)⟩,⟨Z712,Z4895,Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5660 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),Z6291,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3691,(R Z7296 u94 94),(R u100 Z185 100)⟩,⟨Z963,Z5048,Z963,Z963⟩,⟨Z1937,(R Z5806 u102 102),Z1937,Z1937⟩,⟨(R u24 Z2878 24),(R Z6468 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z370 24),Z3885,(R Z7584 u94 94),(R u24 Z370 24)⟩,⟨(R u24 Z1201 24),(R (R Z5260 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2159 u44 44),Z5942,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3080,Z6608,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z545 79),Z4780,Z7758,(R u79 Z545 79)⟩,⟨Z1392,(R (R (R (R Z5455 u32 32) u87 87) u96 96) u102 102),Z1392,Z1392⟩,⟨Z2364,Z6079,Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z6822 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,Z7067,(R u1 Z42 1)⟩,⟨(R u15 Z741 15),Z4938,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R (R (R Z5720 u32 32) u96 96) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6322 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R Z7347 u94 94),(R u65 Z233 65)⟩,⟨Z990,(R (R (R Z5091 u32 32) u87 87) u96 96),Z990,Z990⟩,⟨Z2022,Z5825,Z2022,Z2022⟩,⟨(R u113 Z2947 113),(R Z6504 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4284,(R Z7637 u94 94),(R u1 Z421 1)⟩,⟨Z1273,Z5300,Z1273,Z1273⟩,⟨(R u108 Z2275 108),Z5990,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3112,(R Z6644 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R Z587 u44 44),(R Z4817 u102 102),Z7841,(R Z587 u44 44)⟩,⟨Z1428,(R Z5523 u102 102),Z1428,Z1428⟩,⟨(R (R Z2399 u102 102) u106 106),Z6121,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),Z6880,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z7108,(R u1 Z92 1)⟩,⟨Z758,(R Z4984 u106 106),Z758,Z758⟩,⟨(R u100 Z1860 100),(R (R (R Z5737 u32 32) u96 96) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2713 49),Z6411,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z276,Z3769,Z7420,Z276⟩,⟨Z1048,(R (R Z5146 u32 32) u96 96),Z1048,Z1048⟩,⟨(R Z2052 u36 36),(R Z5848 u106 106),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2986,Z6540,Z2986,Z2986⟩⟩,⟨⟨Z473,(R (R Z4544 u32 32) u96 96),(R Z7669 u104 104),Z473⟩,⟨Z1301,Z5361,Z1301,Z1301⟩,⟨Z2315,Z6020,Z2315,Z2315⟩,⟨(R u127 Z3163 127),Z6699,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4851 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1467,(R Z5555 u102 102),Z1467,Z1467⟩,⟨(R Z2477 u44 44),Z6146,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,Z6933,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3645,Z7133,Z141⟩,⟨(R u82 Z901 82),(R Z5028 u102 102),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1897,(R (R Z5789 u102 102) u106 106),Z1897,Z1897⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6445,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3858,Z7450,(R u15 Z318 15)⟩,⟨(R u118 Z1112 118),Z5183,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2130 u106 106),Z5871,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6575 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z506,(R Z4753 u87 87),(R (R Z7714 u94 94) u104 104),Z506⟩,⟨(R u82 Z1334 82),(R Z5388 u102 102),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2348,Z6056,Z2348,Z2348⟩,⟨(R u118 Z3211 118),Z6747,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z685,Z4877,Z685,Z685⟩,⟨Z1517,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1517,Z1517⟩,⟨(R u49 Z2524 49),Z6248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7019 u104 104),(R u65 Z24 65)⟩,⟨(R Z720 u94 94),Z4900,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1733 u36 36),(R Z5678 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2622 113),Z6302,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3701,Z7304,Z194⟩,⟨(R Z967 u81 81),Z5054,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1948 u54 54),(R Z5811 u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6480,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z390,(R (R Z4007 u32 32) u96 96),Z7604,Z390⟩,⟨Z1235,(R (R Z5264 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2204,Z5956,Z2204,Z2204⟩,⟨(R Z3094 u44 44),Z6618,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4785,(R Z7778 u104 104),(R u79 Z556 79)⟩,⟨Z1397,(R (R (R Z5459 u32 32) u87 87) u96 96),Z1397,Z1397⟩,⟨Z2368,Z6090,Z2368,Z2368⟩,⟨(R u127 Z3256 127),(R Z6829 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3547,Z7072,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z745 79),Z4947,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1799 100),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2672 u36 36),Z6335,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z244,Z3745,Z7353,Z244⟩,⟨Z1004,(R Z5108 u106 106),Z1004,Z1004⟩,⟨(R Z2028 u104 104),Z5832,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6518 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4428 u32 32) u96 96),Z7644,(R u65 Z437 65)⟩,⟨(R Z1283 u81 81),(R Z5314 u87 87),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5995,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3117 108),Z6659,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4822,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1435,(R (R Z5534 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6126 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6890 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,Z7115,(R u1 Z103 1)⟩,⟨(R u15 Z763 15),(R (R Z5004 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,(R (R Z5741 u32 32) u96 96),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6418,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z287,Z3794,Z7426,Z287⟩,⟨(R (R Z1070 u81 81) u87 87),(R Z5159 u102 102),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨Z2086,Z5854,Z2086,Z2086⟩,⟨Z2991,Z6548,Z2991,Z2991⟩⟩,⟨⟨Z481,(R Z4660 u106 106),Z7677,Z481⟩,⟨Z1311,(R (R Z5367 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2321,Z6030,Z2321,Z2321⟩,⟨Z3177,Z6708,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4855 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,Z5562,Z1471,Z1471⟩,⟨(R u108 Z2493 108),Z6155,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3352,Z6937,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3661,Z7146,(R Z163 u36 36)⟩,⟨(R u82 (R Z911 u81 81) 82),Z5035,(R u82 (R Z911 u81 81) 82),(R u82 (R Z911 u81 81) 82)⟩,⟨(R Z1918 u102 102),(R Z5793 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6450 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,Z7465,(R u79 Z335 79)⟩,⟨(R u24 Z1133 24),(R (R Z5197 u32 32) u96 96),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2135,Z5890,Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6580,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4757 u32 32) u96 96),(R Z7727 u94 94),(R Z510 u106 106)⟩,⟨Z1350,(R Z5399 u106 106),Z1350,Z1350⟩,⟨Z2352,Z6062,Z2352,Z2352⟩,⟨(R u118 Z3220 118),Z6780,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z690,(R Z4883 u106 106),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5604 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6255,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z6982 u94 94),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,Z6993,(R u1 Z6 1)⟩,⟨Z695,(R Z4888 u106 106),Z695,Z695⟩,⟨Z1659,(R Z5634 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R Z6268 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3672,Z7159,(R u100 Z174 100)⟩,⟨Z917,(R Z5041 u106 106),Z917,Z917⟩,⟨Z1925,(R (R Z5798 u102 102) u106 106),Z1925,Z1925⟩,⟨(R u127 Z2837 127),Z6458,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z354,Z3875,(R Z7473 u104 104),Z354⟩,⟨(R u24 Z1186 24),(R Z5228 u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2145,Z5915,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z6592,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4765,Z7747,(R u15 Z518 15)⟩,⟨Z1367,Z5414,Z1367,Z1367⟩,⟨Z2357,Z6068,Z2357,Z2357⟩,⟨(R u63 Z3237 63),(R Z6786 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,Z7033,(R u65 Z32 65)⟩,⟨(R u15 Z727 15),(R Z4912 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z5694,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u113 Z2634 113),Z6311,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3716,Z7333,(R u1 Z212 1)⟩,⟨(R u24 Z977 24),Z5069,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1984,(R Z5817 u106 106),Z1984,Z1984⟩,⟨(R u49 Z2927 49),Z6492,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4121,Z7622,(R (R Z404 u88 88) u104 104)⟩,⟨Z1260,(R Z5281 u102 102),Z1260,Z1260⟩,⟨(R u108 Z2218 108),Z5970,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),Z6628,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z568,(R Z4792 u106 106),Z7807,Z568⟩,⟨Z1408,(R Z5484 u87 87),Z1408,Z1408⟩,⟨Z2378,Z6100,Z2378,Z2378⟩,⟨(R u127 Z3261 127),Z6842,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3560,Z7081,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z750 79),(R Z4970 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1847 100),(R (R Z5730 u32 32) u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2690 100),Z6347,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z263,Z3760,(R Z7363 u104 104),Z263⟩,⟨(R Z1021 u88 88),Z5137,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2039,(R Z5839 u106 106),Z2039,Z2039⟩,⟨Z2976,(R Z6530 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4532 u32 32) u96 96),Z7651,(R u65 Z450 65)⟩,⟨Z1289,(R Z5333 u106 106),Z1289,Z1289⟩,⟨Z2300,(R Z6004 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3139 63),Z6670,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4834,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1445 u96 96),(R (R Z5539 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6134,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,Z6897,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R Z7122 u94 94),(R u65 Z118 65)⟩,⟨(R u79 Z788 79),(R (R Z5009 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1885,(R (R Z5746 u32 32) u96 96),Z1885,Z1885⟩,⟨(R u113 Z2745 113),Z6426,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3829,(R Z7436 u94 94),(R Z297 u102 102)⟩,⟨(R u24 Z1078 24),Z5166,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2105,Z5859,Z2105,Z2105⟩,⟨(R (R Z3012 u106 106) u114 114),Z6560,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨Z486,(R (R Z4740 u32 32) u96 96),(R Z7691 u94 94),Z486⟩,⟨Z1318,(R (R Z5372 u32 32) u96 96),Z1318,Z1318⟩,⟨Z2338,Z6042,Z2338,Z2338⟩,⟨(R Z3198 u54 54),Z6727,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4869 u102 102) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z5571 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2512 49),Z6166,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3372,(R Z6960 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,Z6998,(R u1 Z12 1)⟩,⟨Z706,Z4892,Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z6282,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3686,Z7169,(R u100 Z182 100)⟩,⟨Z941,Z5045,Z941,Z941⟩,⟨Z1931,(R Z5803 u102 102),Z1931,Z1931⟩,⟨(R Z2855 u87 87),(R Z6465 u104 104),(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u24 Z365 24),Z3881,(R Z7571 u104 104),(R u24 Z365 24)⟩,⟨(R u24 Z1194 24),Z5250,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2155,Z5930,Z2155,Z2155⟩,⟨Z3071,(R Z6603 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4773 u32 32) u96 96),(R Z7753 u104 104),(R u79 Z539 79)⟩,⟨Z1388,(R (R (R Z5432 u32 32) u87 87) u96 96),Z1388,Z1388⟩,⟨Z2361,(R Z6075 u104 104),Z2361,Z2361⟩,⟨(R u127 Z3249 127),Z6817,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,Z7058,(R u1 Z37 1)⟩,⟨(R u15 Z734 15),Z4920,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z5717 u32 32) u96 96) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,Z6318,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R Z7344 u94 94),(R u65 Z226 65)⟩,⟨(R u24 Z987 24),(R Z5081 u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2003,(R Z5821 u106 106),Z2003,Z2003⟩,⟨(R u113 Z2940 113),(R Z6498 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4256 u87 87),(R Z7634 u94 94),(R u1 Z411 1)⟩,⟨Z1267,Z5287,Z1267,Z1267⟩,⟨Z2241,Z5984,Z2241,Z2241⟩,⟨Z3108,(R Z6639 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z579,(R (R (R Z4802 u32 32) u87 87) u96 96),(R Z7831 u104 104),Z579⟩,⟨Z1422,(R (R Z5510 u32 32) u96 96),Z1422,Z1422⟩,⟨(R (R Z2396 u102 102) u106 106),Z6112,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),(R Z6868 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3569,Z7103,(R u1 Z89 1)⟩,⟨(R u79 Z754 79),Z4975,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1854 100),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2695 u114 114),(R Z6406 u94 94),(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨Z270,Z3764,(R Z7380 u104 104),Z270⟩,⟨Z1038,(R (R Z5142 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2046,(R Z5843 u106 106),Z2046,Z2046⟩,⟨Z2981,Z6536,Z2981,Z2981⟩⟩,⟨⟨Z462,(R (R Z4540 u32 32) u96 96),Z7663,Z462⟩,⟨Z1295,(R (R Z5352 u32 32) u96 96),Z1295,Z1295⟩,⟨Z2304,Z6016,Z2304,Z2304⟩,⟨(R u127 Z3153 127),Z6691,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z612,(R Z4842 u106 106),Z612,Z612⟩,⟨Z1455,(R (R Z5552 u102 102) u106 106),Z1455,Z1455⟩,⟨Z2469,Z6140,Z2469,Z2469⟩,⟨Z3321,(R Z6921 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,Z7129,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5022 u102 102) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1893,(R (R Z5750 u32 32) u96 96),Z1893,Z1893⟩,⟨(R u118 Z2794 118),Z6436,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3847,(R Z7443 u94 94),(R u15 Z308 15)⟩,⟨(R (R Z1101 u18 18) u54 54),Z5178,(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨Z2121,Z5865,Z2121,Z2121⟩,⟨(R (R Z3017 u106 106) u114 114),Z6570,(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩⟩,⟨⟨Z497,Z4750,(R Z7701 u94 94),Z497⟩,⟨(R u82 Z1328 82),(R Z5385 u102 102),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2344,Z6051,Z2344,Z2344⟩,⟨(R Z3202 u54 54),Z6738,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z677,(R Z4873 u102 102),Z677,Z677⟩,⟨Z1508,Z5581,Z1508,Z1508⟩,⟨(R u49 Z2517 49),Z6242,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3378,Z6972,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z7015,(R u65 Z20 65)⟩,⟨Z715,Z4897,Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5661 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),Z6292,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3696,Z7297,(R u100 Z186 100)⟩,⟨(R (R Z964 u81 81) u87 87),Z5049,(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨Z1939,(R Z5807 u102 102),Z1939,Z1939⟩,⟨(R Z2880 u54 54),Z6470,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u24 Z372 24),Z3886,(R Z7587 u94 94),(R u24 Z372 24)⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R (R Z5261 u32 32) u96 96) u106 106),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R Z2162 u44 44),Z5943,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3082,Z6614,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),Z4782,Z7763,(R u79 Z550 79)⟩,⟨Z1393,(R (R (R Z5456 u32 32) u87 87) u96 96),Z1393,Z1393⟩,⟨Z2365,Z6080,Z2365,Z2365⟩,⟨(R u127 Z3253 127),Z6825,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,Z7069,(R u1 Z44 1)⟩,⟨(R u79 Z742 79),(R (R Z4941 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z5721 u32 32) u96 96) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2669,(R Z6323 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3738,(R Z7349 u94 94),(R u65 Z237 65)⟩,⟨(R u82 Z998 82),(R (R Z5093 u87 87) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2024 u104 104),Z5826,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4312,(R Z7639 u94 94),(R u1 Z424 1)⟩,⟨Z1274,Z5301,Z1274,Z1274⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5991,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3113 108),(R Z6650 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4818,Z7850,(R Z588 u44 44)⟩,⟨Z1429,Z5524,Z1429,Z1429⟩,⟨(R (R Z2400 u102 102) u106 106),Z6122,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),Z6882,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,Z7110,(R u1 Z100 1)⟩,⟨(R u15 Z759 15),(R (R Z4991 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5738 u32 32) u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2719 49),Z6412,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z281,Z3773,Z7422,Z281⟩,⟨Z1057,(R (R Z5147 u32 32) u96 96),Z1057,Z1057⟩,⟨(R Z2055 u36 36),(R Z5850 u106 106),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2987,(R Z6543 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z475,(R (R Z4548 u32 32) u96 96),(R Z7670 u104 104),Z475⟩,⟨Z1304,(R (R (R Z5364 u32 32) u96 96) u102 102),Z1304,Z1304⟩,⟨Z2317,Z6026,Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6700,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,(R Z5556 u102 102),Z1468,Z1468⟩,⟨Z2478,Z6147,Z2478,Z2478⟩,⟨Z3327,Z6934,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z146,Z3647,Z7134,Z146⟩,⟨(R u82 Z902 82),(R Z5029 u106 106),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1911,(R Z5790 u102 102),Z1911,Z1911⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),Z6446,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3859,Z7452,(R u15 Z320 15)⟩,⟨(R u118 (R u82 Z1121 82) 118),Z5186,(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨(R Z2131 u106 106),Z5874,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6576 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4754,(R (R Z7715 u94 94) u104 104),(R Z507 u106 106)⟩,⟨(R Z1337 u94 94),(R Z5389 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2349,(R Z6058 u94 94),Z2349,Z2349⟩,⟨(R u118 Z3214 118),Z6764,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z686,Z4878,Z686,Z686⟩,⟨Z1518,(R (R (R Z5601 u32 32) u96 96) u106 106),Z1518,Z1518⟩,⟨(R u113 Z2530 113),(R Z6250 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z6978,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7021 u104 104),(R u65 Z25 65)⟩,⟨(R Z721 u94 94),Z4901,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1734 u36 36),Z5682,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2623 113),Z6304,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3703,Z7306,(R u1 Z200 1)⟩,⟨(R (R Z969 u81 81) u87 87),(R (R Z5062 u32 32) u96 96),(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨(R Z1950 u54 54),(R Z5812 u102 102),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2912,Z6482,Z2912,Z2912⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4008 u32 32) u96 96),Z7611,(R Z400 u88 88)⟩,⟨Z1236,(R (R Z5265 u32 32) u96 96),Z1236,Z1236⟩,⟨(R Z2210 u44 44),Z5958,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3095 u44 44),Z6619,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4787,(R Z7797 u104 104),(R u79 Z557 79)⟩,⟨Z1398,(R (R (R Z5460 u32 32) u87 87) u96 96),Z1398,Z1398⟩,⟨Z2369,Z6091,Z2369,Z2369⟩,⟨(R u127 Z3257 127),(R Z6831 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,Z7074,(R u65 Z65 65)⟩,⟨(R u79 Z746 79),Z4948,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1800 100),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2673 u36 36),Z6336,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z247,Z3746,Z7354,Z247⟩,⟨Z1006,Z5111,Z1006,Z1006⟩,⟨Z2032,Z5833,Z2032,Z2032⟩,⟨(R u113 Z2958 113),(R Z6519 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4472 u32 32) u96 96),(R Z7645 u104 104),(R u65 Z440 65)⟩,⟨(R Z1285 u81 81),(R (R (R Z5316 u32 32) u87 87) u96 96),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 Z2287 108),Z5996,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3119,Z6660,Z3119,Z3119⟩⟩,⟨⟨(R u108 Z595 108),Z4823,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1440,(R (R (R Z5535 u32 32) u96 96) u106 106),Z1440,Z1440⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6128 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),Z6891,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z7117,(R u1 Z104 1)⟩,⟨(R u15 Z765 15),(R (R (R Z5005 u32 32) u96 96) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1874,(R (R Z5742 u32 32) u96 96),Z1874,Z1874⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6419,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z290,Z3795,(R Z7427 u104 104),Z290⟩,⟨(R (R Z1071 u81 81) u87 87),(R Z5160 u102 102),(R (R Z1071 u81 81) u87 87),(R (R Z1071 u81 81) u87 87)⟩,⟨Z2095,Z5855,Z2095,Z2095⟩,⟨Z2992,Z6555,Z2992,Z2992⟩⟩,⟨⟨Z482,Z4733,Z7682,Z482⟩,⟨(R Z1312 u18 18),(R (R Z5368 u32 32) u96 96),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2326,Z6031,Z2326,Z2326⟩,⟨Z3183,Z6713,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4856 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1494 u94 94),Z5563,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2504 u104 104),Z6156,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3353,(R Z6939 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3663,(R Z7152 u104 104),(R Z164 u36 36)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u114 114),(R Z5036 u106 106),(R (R u82 (R Z912 u81 81) 82) u114 114),(R (R u82 (R Z912 u81 81) 82) u114 114)⟩,⟨(R Z1919 u102 102),(R Z5794 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6452 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,Z7467,(R u79 Z341 79)⟩,⟨(R u24 Z1135 24),(R Z5210 u87 87),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2141,Z5895,Z2141,Z2141⟩,⟨(R u127 Z3050 127),Z6586,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4759 u102 102),(R Z7729 u94 94),(R Z511 u106 106)⟩,⟨Z1356,(R Z5401 u106 106),Z1356,Z1356⟩,⟨Z2353,Z6063,Z2353,Z2353⟩,⟨(R Z3226 u94 94),Z6781,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z691,(R Z4884 u106 106),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5605 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,(R (R Z6985 u94 94) u104 104),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33107 ok33107)
