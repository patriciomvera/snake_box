import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s31445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 7969885260326791331908) (lf 57349)) (node (lf 1368227) (lf 1135039055815114776) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 909804096918732812) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315731) (lf 765688906225369100) (lf 16846315731) (lf 16846315731))) (node (node (lf 40133852274697) (lf 1080971123422527516) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071952929991475342) (lf 1135017065582231592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164759) (lf 882798991828877354) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298289549712696230074) (lf 801722101290909716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7600842263877932630150) (lf 1080977173353726030) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308765289750364184) (lf 9298122882434240004148) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1135030266232520860) (lf 122610311200848) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326229) (lf 90167201693732) (lf 3326229) (lf 3326229))) (node (node (lf 84628054252196339615170568) (lf 900805692213133336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8486466154191170060422) (lf 119860592590926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081637) (lf 7453250292487068925960) (lf 16712081637) (lf 16712081637)) (node (lf 3178821) (lf 93465736577066) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3506557) (lf 108858899562566) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 112160655638556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 1004400583371014164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641320629) (lf 76973062160396) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 109960827576452) (lf 119859854393384) (lf 109960827576452) (lf 109960827576452)) (node (lf 8929061901273753084066) (lf 123159932780584) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 136904298930391) (lf 1004423675128807474) (lf 136904298930391) (lf 136904298930391)) (node (lf 1056887) (lf 882786896194338836) (lf 1056887) (lf 1056887))) (node (node (lf 5570453523) (lf 1080983770423492698) (lf 5570453523) (lf 5570453523)) (node (lf 1532061) (lf 15033876534) (lf 1532061) (lf 1532061)) (node (lf 942181) (lf 1099000919389798492) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 945846088949710884) (lf 3490079) (lf 3490079))) (node (node (lf 14698373275) (lf 136347495235608) (lf 14698373275) (lf 14698373275)) (node (lf 14564270279) (lf 131955757547606) (lf 14564270279) (lf 14564270279)) (node (lf 16040943787) (lf 1098953083654176776) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 945849387484594218) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 10939924496) (lf 4630814725) (lf 4630814725)) (node (lf 1333088032240467976) (lf 9150666010240467468316) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388905489) (lf 1099000914557960212) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130775) (lf 990868890010124300) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 963877534721294388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170901) (lf 113261375242286) (lf 12148170901) (lf 12148170901)) (node (lf 138003542139083) (lf 891820484734795844) (lf 138003542139083) (lf 138003542139083)) (node (lf 137455464202462) (lf 7231871364596804927524) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 10182836929063844724740) (lf 9664004112) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1614019) (lf 112163608428616) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 6272559592575707807752) (lf 1925283) (lf 1925283)) (node (lf 3506473) (lf 882796790993584166) (lf 3506473) (lf 3506473))) (node (node (lf 10537312397) (lf 1080963973643681816) (lf 10537312397) (lf 10537312397)) (node (lf 129206509478091) (lf 1117024664016584816) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 1098953083654373384) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 9002956961756329164850) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 112161125400600) (lf 9597689991) (lf 9597689991)) (node (lf 164933992218636) (lf 918834384642424872) (lf 164933992218636) (lf 164933992218636)) (node (lf 981902380672499858) (lf 1004418176631062564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554777) (lf 8117306064141126238228) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 918813498284261508) (lf 918844288233209928) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617260679318) (lf 8043681235024925491252) (lf 100617260679318) (lf 100617260679318)) (node (lf 1567320846287716428) (lf 990900776048754758) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3391755) (lf 765702103854563364) (lf 3391755) (lf 3391755))) (node (node (lf 14429642899) (lf 113259361976336) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 9298239987019668127816) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 7748371176069194350600) (lf 15369543845) (lf 15369543845)) (node (lf 3326259) (lf 91266713518118) (lf 3326259) (lf 3326259))) (node (node (lf 86441664369572614215221262) (lf 1135019264605519896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535388921869) (lf 945830694914506760) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657395039200723024) (lf 7231862344203410636812) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3162467) (lf 111056043720760) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155655) (lf 3424633) (lf 8117477227315245695044) (lf 155655)) (node (lf 3557105701) (lf 1134992876326158364) (lf 3557105701) (lf 3557105701)) (node (lf 121509793800333) (lf 1004418175020449804) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 7969759128750899150860) (lf 2007157) (lf 2007157))) (node (node (lf 79791760533807327459983364) (lf 107214463729704) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1974417) (lf 1117004865827602472) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571222) (lf 945849386612178986) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 7969795161945964691476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907356971112272592904) (lf 1835171) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11585104751532957909034) (lf 7527109351664846848054) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 972892974609006674) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 7969876235535350530084) (lf 3473689) (lf 3473689))) (node (node (lf 1946378251) (lf 1134992876326060056) (lf 1946378251) (lf 1946378251)) (node (lf 48933166964805) (lf 138552290541646) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664420122824) (lf 801715504221143048) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3293509) (lf 7969876238833885413418) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 3408255) (lf 990902974870585418) (lf 1597587)) (node (lf 127005875364007) (lf 1008919576698273820) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 1004411578487455764) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863588) (lf 7969876222341210996748) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033287691) (lf 131954482479144) (lf 5033287691) (lf 5033287691)) (node (lf 1482805) (lf 1117024657037197352) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 122608834625592) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007727) (lf 9002902902068126203924) (lf 1007727) (lf 1007727))) (node (node (lf 12013707411) (lf 138553499082876) (lf 12013707411) (lf 12013707411)) (node (lf 1482909) (lf 1117015865104990262) (lf 1482909) (lf 1482909)) (node (lf 106994141370981130044981282) (lf 6051162634893771505672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 990882085223497764) (lf 3260709) (lf 3260709))) (node (node (lf 51129237020685) (lf 123156979630104) (lf 51129237020685) (lf 51129237020685)) (node (lf 119310502109321) (lf 131956025983066) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498567338) (lf 7969876220142187741192) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3178833) (lf 882803388063350834) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 123158389719056) (lf 13221568645) (lf 13221568645)) (node (lf 3959808043) (lf 11677319208) (lf 3959808043) (lf 3959808043)) (node (lf 12396576851988690042896) (lf 801730900001177636) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781975) (lf 972854492574449676) (lf 16577781975) (lf 16577781975))) (node (node (lf 42333143965709) (lf 1135014320561684532) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443154597) (lf 119858445107246) (lf 16443154597) (lf 16443154597)) (node (lf 120410684874907) (lf 1004418178778546244) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 8117315080136474017828) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 1008901983706660880) (lf 99516339626117) (lf 99516339626117)) (node (lf 1613893) (lf 113263120072776) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 666607517010395144) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 945847186716295206) (lf 3440941) (lf 3440941))) (node (node (lf 990878240020267148) (lf 12482723864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129206375243915) (lf 630578720997998600) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194287) (lf 1098953083654602760) (lf 16175194287) (lf 16175194287)) (node (lf 3277145) (lf 1098976173398786098) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208351879) (lf 1597464) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 1080963973643681832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1004423674189283364) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 747678907372978196) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 123158725419080) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 112162266251316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890977997) (lf 111057050402890) (lf 123709890977997) (lf 123709890977997)) (node (lf 3408145) (lf 7305712384087305895972) (lf 3408145) (lf 3408145))) (node (node (lf 963870385950048390) (lf 15033565200) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217785703672605851654) (lf 119860458373196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958119) (lf 9002749773083725561864) (lf 1958119) (lf 1958119)) (node (lf 3506487) (lf 9002983976757023670310) (lf 3506487) (lf 3506487))) (node (node (lf 1237135) (lf 1135020364117164056) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 1004423672310235144) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986913395) (lf 7969732107153134878732) (lf 7986913395) (lf 7986913395)) (node (lf 3506535) (lf 115454224498744) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 990899676335702084) (lf 1138821)) (node (lf 125355399856260) (lf 1008905283046899740) (lf 125355399856260) (lf 125355399856260)) (node (lf 120960038027404) (lf 76973062479884) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867061) (lf 801717704855011340) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79791760605869320014209028) (lf 109962102112296) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92487031319406406334308386) (lf 123159127375912) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106505241) (lf 93465736896554) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020102025499227553884) (lf 891794094777892884) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10035389081661512712200) (lf 16107724912) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12550824091) (lf 7600977392753112088630) (lf 12550824091) (lf 12550824091)) (node (lf 1843423) (lf 1098993765584724050) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 7969885242734605287460) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 102258474024984) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964745) (lf 9150566958536455831630) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355549855944) (lf 9002812823478508863496) (lf 136355549855944) (lf 136355549855944)) (node (lf 3227975) (lf 891806191956049962) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 107212047581200) (lf 115455969345616) (lf 1409359877)) (node (lf 1035927981061849222) (lf 131951865233436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 945837291984273428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980596) (lf 891789697402585100) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10403029131) (lf 878300895061114926) (lf 10403029131) (lf 10403029131)) (node (lf 29140480991253) (lf 7527091332868290822190) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354476007624) (lf 6375997496) (lf 136354476007624) (lf 136354476007624)) (node (lf 909407) (lf 81371108868116) (lf 909407) (lf 909407))) (node (node (lf 12013756563) (lf 9663873040) (lf 12013756563) (lf 12013756563)) (node (lf 138550948823196) (lf 109963645616186) (lf 138550948823196) (lf 138550948823196)) (node (lf 1876163) (lf 7231754255613330292744) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 765703199876530214) (lf 3211559) (lf 3211559))) (node (node (lf 10478164980977407000588) (lf 12080021528) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 16913268860) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 7969885227341442498568) (lf 7584194637) (lf 7584194637)) (node (lf 3342673) (lf 1098976173398360114) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 10939072536) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578863022218) (lf 900818886352863272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512453668972421186) (lf 1004410480049553444) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 6272631656766815633428) (lf 2039929) (lf 2039929))) (node (node (lf 112709673787531) (lf 1080971125167358006) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 107759388057668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 765702100364902436) (lf 3318163) (lf 3318163))) (node (node (lf 98966046916740) (lf 100065222246416) (lf 98966046916740) (lf 98966046916740)) (node (lf 11953940559313576148996) (lf 119860189937736) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 6125057697579801018376) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 1098969576328593446) (lf 3359023) (lf 3359023))) (node (node (lf 778273) (lf 13422362648) (lf 778273) (lf 778273)) (node (lf 8043708269824413548682) (lf 1004392885984198664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023)) (node (lf 3490139) (lf 945863679390810168) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 138551552344088) (lf 13356032135) (lf 13356032135)) (node (lf 16040452267) (lf 12482723880) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215052822) (lf 1099000915631702052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 6567806583544469602324) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301985295) (lf 981896882039767116) (lf 5301985295) (lf 5301985295)) (node (lf 31339772715033) (lf 113261777895476) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733389981) (lf 1004423676739420234) (lf 121510733389981) (lf 121510733389981)) (node (lf 3522833) (lf 9002812838871671652388) (lf 3522833) (lf 3522833))) (node (node (lf 31338296188949) (lf 8043744265628499492880) (lf 31338296188949) (lf 31338296188949)) (node (lf 113812943986823) (lf 138552156323916) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 747672310303211528) (lf 16040911047) (lf 16040911047)) (node (lf 3326265) (lf 9002812842170206535722) (lf 3326265) (lf 3326265))) (node (node (lf 2214830105) (lf 16107044888) (lf 2214830105) (lf 2214830105)) (node (lf 59928820162629) (lf 666609717040283660) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255332435) (lf 6272640659568023879692) (lf 8255332435) (lf 8255332435)) (node (lf 3408241) (lf 134148203872312) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 990899677409542212) (lf 1138823)) (node (lf 30239724216359) (lf 7527172387765978988572) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139599) (lf 1004392886789505044) (lf 44535523139599) (lf 44535523139599)) (node (lf 13724918087124272316468) (lf 909804095509299212) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 900799099506311300) (lf 113262784528424) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 16107044904) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549287205854838808) (lf 122607492333618) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16980599005) (lf 972858889278521364) (lf 16980599005) (lf 16980599005))) (node (node (lf 79724123619464) (lf 123159664943190) (lf 79724123619464) (lf 79724123619464)) (node (lf 16845856923) (lf 9150503894947532996662) (lf 16845856923) (lf 16845856923)) (node (lf 123709958095064) (lf 1098997064119607384) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522845) (lf 945846087204864036) (lf 3522845) (lf 3522845))) (node (node (lf 14698127515) (lf 327704) (lf 14698127515) (lf 14698127515)) (node (lf 48933703852041) (lf 9150666037728258162766) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742795) (lf 74772159856648) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 9002920928561263624234) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 837759150552727568) (lf 1098997064119713880) (lf 2483134469)) (node (lf 31338833174537) (lf 1008926173768138780) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434569) (lf 1004423673115541524) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 8117477196528920117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624270987) (lf 1135014320159031342) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 109962840309806) (lf 64325255864357) (lf 64325255864357)) (node (lf 104575551798932480008470554) (lf 122610311200824) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056415) (lf 990873289130475540) (lf 2056415) (lf 2056415))) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 131953878499386) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 630578721870413832) (lf 1892547) (lf 1892547)) (node (lf 3375401) (lf 801731996895559718) (lf 3375401) (lf 3375401))) (node (node (lf 121506572230805) (lf 900819985864507416) (lf 121506572230805) (lf 121506572230805)) (node (lf 99739700883462732043010058) (lf 1008926177660452950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 909801898767892488) (lf 7584211047) (lf 7584211047)) (node (lf 3277139) (lf 891810588123512882) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1105927) (lf 100066497314840) (lf 1105927) (lf 1105927)) (node (lf 7315218445) (lf 123157382332456) (lf 7315218445) (lf 7315218445)) (node (lf 102158438020456222074355730) (lf 1004413778584485924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872496543863466033208) (lf 7305649324896429572116) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 112710479126669) (lf 13087752250) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407757334) (lf 7896026217641687826484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 909835982755938374) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 765702101975515172) (lf 3211529) (lf 3211529))) (node (node (lf 3691192343) (lf 1008916277358034960) (lf 3691192343) (lf 3691192343)) (node (lf 918844288368394372) (lf 8043744296414825070664) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876165) (lf 7231862342004387381256) (lf 1876165) (lf 1876165)) (node (lf 3522863) (lf 891803991053746214) (lf 3522863) (lf 3522863))) (node (node (lf 188431) (lf 13690830872) (lf 188431) (lf 188431)) (node (lf 1679437) (lf 882780300131205128) (lf 1679437) (lf 1679437)) (node (lf 70926084186193) (lf 9002677717688710758412) (lf 70926084186193) (lf 70926084186193)) (node (lf 3293533) (lf 1098986069003108408) (lf 3293533) (lf 3293533)))) (node (node (node (lf 22541666164743) (lf 878304192388087836) (lf 22541666164743) (lf 22541666164743)) (node (lf 96218744414351) (lf 981894675969933352) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 91265841102886) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315707) (lf 7969759133148945661972) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892722831) (lf 1080976073842098252) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119913) (lf 15033860148) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 1099000918181838922) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522835) (lf 90165322645540) (lf 3522835) (lf 3522835))) (node (node (lf 31338296188937) (lf 1117015862554853392) (lf 31338296188937) (lf 31338296188937)) (node (lf 118211393151111) (lf 1080987069562355788) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 9002758780282980319240) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 93463857528874) (lf 3473723) (lf 3473723))) (node (node (lf 319523) (lf 123159932780568) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 1004396184787566604) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 747674509326467084) (lf 16443662547) (lf 16443662547)) (node (lf 3506545) (lf 1098997064119550008) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 90117) (lf 3342709) (lf 9002902928456405270596) (lf 90117)) (node (lf 1400995) (lf 1135043453861691416) (lf 1400995) (lf 1400995)) (node (lf 121509793849541) (lf 1004413776973873164) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315699) (lf 7231889365801174908940) (lf 16846315699) (lf 16846315699))) (node (node (lf 40134926016521) (lf 1135014318951071772) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433745) (lf 13690830888) (lf 1433745) (lf 1433745)) (node (lf 135804116066455) (lf 909820589593149482) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 7231925398996240449556) (lf 2072701) (lf 2072701))) (node (node (lf 1187857) (lf 1135020368882270286) (lf 1187857) (lf 1187857)) (node (lf 11511308765289616048152) (lf 1080987067951743028) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9298167940976811278492) (lf 7248535632) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3375385) (lf 1098968476816965668) (lf 3375385) (lf 3375385))) (node (node (lf 84628054252200188107210760) (lf 10469212184) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8486466157489704943750) (lf 15034073166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175112393) (lf 765686708812726280) (lf 16175112393) (lf 16175112393)) (node (lf 3195205) (lf 1098971775351849002) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3539325) (lf 1098987168514834502) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 7896125283639350624284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 81370236256276) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028069) (lf 1098955282677432332) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1138699) (lf 15033720872) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 131956428636200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136903762043081) (lf 97863783407666) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056879) (lf 7969876226739257507860) (lf 1056879) (lf 1056879))) (node (node (lf 82814444134824463330082835) (lf 131956429054064) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2072763) (lf 136351656640566) (lf 2072763) (lf 2072763)) (node (lf 876647) (lf 134148204101727) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 8117540260117842952228) (lf 3522847) (lf 3522847))) (node (node (lf 8043618171440365453450) (lf 138546786926616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 119310502125705) (lf 136353804124246) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846250187) (lf 7305793433487435923464) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 972870985248866346) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (node (lf 1333096278779019272) (lf 9298275991627431346204) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 62127843418129) (lf 1004393987374891044) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130743) (lf 76973062357004) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 981891933230809140) (lf 1155085) (lf 1155085)) (node (lf 16443154611) (lf 1008919577906233390) (lf 16443154611) (lf 16443154611)) (node (lf 121510733373595) (lf 909834883244310596) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067577) (lf 7305658340891777351716) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182836931262867980292) (lf 123154966315024) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1630403) (lf 1008918480139419720) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 6567707497755597504520) (lf 1990851) (lf 1990851)) (node (lf 3522857) (lf 891803990382542886) (lf 3522857) (lf 3522857))) (node (node (lf 121506572181645) (lf 1116992771199516696) (lf 121506572181645) (lf 121506572181645)) (node (lf 113813212455051) (lf 1135039062526099568) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 972852293551194120) (lf 16175194347) (lf 16175194347)) (node (lf 3490135) (lf 972875383295377458) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134560903) (lf 112163272884248) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 12214255656) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 972867685841567780) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130777) (lf 738671709997269012) (lf 16712130777) (lf 16712130777))) (node (node (lf 918820095555379338) (lf 927851487487967304) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135252212596902) (lf 1008916279773954100) (lf 135252212596902) (lf 135252212596902)) (node (lf 1567303803656044572) (lf 1004423676470984774) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3440907) (lf 9002776810074652622884) (lf 3440907) (lf 3440907))) (node (node (lf 12282159239) (lf 1008919575892967440) (lf 12282159239) (lf 12282159239)) (node (lf 47834058006599) (lf 113263388508236) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 7969732104954111623176) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 1098969576328790054) (lf 3359031) (lf 3359031))) (node (node (lf 1269911) (lf 13825064984) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 972852292678778888) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200706640) (lf 7305649320498383061004) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3195235) (lf 972888576092618808) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 909834884116725828) (lf 155659)) (node (lf 88255274414891845003001860) (lf 95667980976156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120960038027460) (lf 972854491702034444) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727597867123) (lf 8117333081340843999244) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79791760605864921497911300) (lf 100066497314856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16107552912) (lf 1135019264605519912) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061472918) (lf 1004418177033715754) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419804) (lf 801722104780570644) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10035389073414974177288) (lf 1835203) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11585104751532957909018) (lf 102266795671606) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778331) (lf 1004423677276291154) (lf 778331) (lf 778331)) (node (lf 3490073) (lf 882795694166409252) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 95660598951960) (lf 3959660571) (lf 3959660571)) (node (lf 40136939708425) (lf 8043744299713359953998) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549855972) (lf 801715505831755784) (lf 136355549855972) (lf 136355549855972)) (node (lf 3342661) (lf 882798992701292586) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 111057922818122) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 117658213859356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 999912930287337614) (lf 909808494965243924) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298276040563618513076) (lf 8117450174931155845132) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5033517067) (lf 136350381572136) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579237) (lf 1135039055815114792) (lf 31339638579237) (lf 31339638579237)) (node (lf 136354476007638) (lf 111055640977464) (lf 136354476007638) (lf 136354476007638)) (node (lf 1007711) (lf 9002920916466635718676) (lf 1007711) (lf 1007711))) (node (node (lf 14161191059) (lf 1135039058432458864) (lf 14161191059) (lf 14161191059)) (node (lf 2072757) (lf 1135030263614505014) (lf 2072757) (lf 2072757)) (node (lf 1892581) (lf 6272523563778688778248) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 9003001990056021557284) (lf 3309861) (lf 3309861))) (node (node (lf 10477894764999764770828) (lf 819754091852234776) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13490495625) (lf 136354072559706) (lf 13490495625) (lf 13490495625)) (node (lf 7584194667) (lf 882780301003620360) (lf 7584194667) (lf 7584194667)) (node (lf 3211601) (lf 97861904039986) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 1080971122617221136) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 123156979630120) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553901283135817486237712) (lf 1004400584444756004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577781943) (lf 990868891083964428) (lf 16577781943) (lf 16577781943))) (node (node (lf 5167521805) (lf 837769597188259894) (lf 5167521805) (lf 5167521805)) (node (lf 16443154581) (lf 15033810990) (lf 16443154581) (lf 16443154581)) (node (lf 138003407855771) (lf 972885278027612228) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 747687705345048612) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 7379508356586416799760) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11953940561512800755778) (lf 8043708267617806041160) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852630117) (lf 7969660047360073564168) (lf 7852630117) (lf 7852630117)) (node (lf 3457325) (lf 972868784883171366) (lf 3457325) (lf 3457325))) (node (node (lf 270363) (lf 123157785034776) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 666607518017028104) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 6051198665889813790732) (lf 16040943823) (lf 16040943823)) (node (lf 3293529) (lf 891820483057057848) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13355835527) (lf 15033720856) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1116992771199516712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 90167202013220) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 7969741118750436147220) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154255887) (lf 927853686511222860) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813353) (lf 1008918478797242420) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 122609103142986) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440913) (lf 801730898994544676) (lf 3440913) (lf 3440913))) (node (node (lf 13745439023113) (lf 131951059927056) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821732469624815622) (lf 15034056780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023655) (lf 6272640657369000624136) (lf 2023655) (lf 2023655)) (node (lf 3211577) (lf 801734195918815274) (lf 3211577) (lf 3211577))) (node (node (lf 1826967) (lf 14362001432) (lf 1826967) (lf 1826967)) (node (lf 51132458688525) (lf 74774039224328) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255348851) (lf 8117306059743079727116) (lf 8255348851) (lf 8255348851)) (node (lf 3539303) (lf 118753162035256) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 107759387934788) (lf 1204357)) (node (lf 1026919682161262724) (lf 100066027552796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120960037978252) (lf 122604942622732) (lf 120960037978252) (lf 120960037978252)) (node (lf 13724936103172250681444) (lf 9002812825677532119052) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 110510650499207) (lf 109964249595944) (lf 110510650499207) (lf 110510650499207)) (node (lf 92487031301390908245950482) (lf 14362001448) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882073) (lf 122606955888682) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025498824900700) (lf 909808493555810324) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 9731956877) (lf 16644595832) (lf 9731956877) (lf 9731956877)) (node (lf 16845856947) (lf 112162400469046) (lf 16845856947) (lf 16845856947)) (node (lf 1827035) (lf 1099000918718709842) (lf 1827035) (lf 1827035)) (node (lf 3440925) (lf 891802893421166628) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 109955994943512) (lf 10537361555) (lf 10537361555)) (node (lf 48933703852101) (lf 1080987069696573518) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355549839560) (lf 882780298319167496) (lf 136355549839560) (lf 136355549839560)) (node (lf 3260743) (lf 909820588586516522) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 89619861667856) (lf 118754504278096) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 136349911810076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523156041) (lf 1004418175557320724) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135043461982748852) (lf 891789699281633292) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11476770955) (lf 918841538044854318) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 100067235512366) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 122609640030264) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 1098959680724140052) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 123154966183952) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 112162668904506) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 7305541231908302716936) (lf 1876131) (lf 1876131)) (node (lf 3260711) (lf 7453250308979743342630) (lf 3260711) (lf 3260711))) (node (node (lf 10478164982626875768844) (lf 123157382332440) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 50033081294923) (lf 136355548954736) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501005) (lf 9002902895471056437256) (lf 8389501005) (lf 8389501005)) (node (lf 3162451) (lf 882803388868755506) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221666949) (lf 13086556184) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 918833285130780712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470404365078690807826) (lf 891802892548751396) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528305946681) (lf 6567779561946705330196) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 112710479093899) (lf 1135007172595253302) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 1117015864568119342) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 122608700719172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 7231889378995314442276) (lf 3326211) (lf 3326211))) (node (node (lf 810733704834072708) (lf 102264245534736) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11953940561512599404548) (lf 15034024008) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 6272631650169745866760) (lf 7852564517) (lf 7852564517)) (node (lf 3408175) (lf 882796791798988838) (lf 3408175) (lf 3408175))) (node (node (lf 221207) (lf 123158724673560) (lf 221207) (lf 221207)) (node (lf 8634004080183119200394) (lf 801715506838388744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 666609716033650700) (lf 16040714415) (lf 16040714415)) (node (lf 3178845) (lf 972885277557686328) (lf 3178845) (lf 3178845)))) (node (node (node (lf 7305658333200028598407) (lf 89620666974236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 123157785034792) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748167) (lf 91263693422630) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 765693304271880212) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956875) (lf 123158993854540) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136297) (lf 1008919578308886580) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 111057922941002) (lf 139103053766813) (lf 139103053766813)) (node (lf 3358995) (lf 882795691481956388) (lf 3358995) (lf 3358995))) (node (node (lf 31337759285257) (lf 1008923973939544080) (lf 31337759285257) (lf 31337759285257)) (node (lf 127008023060679) (lf 8043744298613848326220) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 7969741112153366380552) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 882798990016839722) (lf 3359035) (lf 3359035))) (node (node (lf 2214830097) (lf 16643981336) (lf 2214830097) (lf 2214830097)) (node (lf 44535388872717) (lf 738667311078342668) (lf 44535388872717) (lf 44535388872717)) (node (lf 7718199347) (lf 6567788564747913576460) (lf 7718199347) (lf 7718199347)) (node (lf 3441009) (lf 115455969345592) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1098986069003436100) (lf 1204359)) (node (lf 56628540153895) (lf 109961632350236) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535523106831) (lf 747678908379611156) (lf 44535523106831) (lf 44535523106831)) (node (lf 13724936101522781798452) (lf 76971183112204) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 900799099506311300) (lf 1597480) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133602945179827) (lf 16643981352) (lf 133602945179827) (lf 133602945179827)) (node (lf 1549304248486510616) (lf 882803389875388466) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16980549853) (lf 990873288056438804) (lf 16980549853) (lf 16980549853))) (node (node (lf 1204243) (lf 123159665205334) (lf 1204243) (lf 1204243)) (node (lf 138001260109995) (lf 9298077847537477845046) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101313244) (lf 120953527591004) (lf 15101313244) (lf 15101313244)) (node (lf 3359007) (lf 972867685371740196) (lf 3359007) (lf 3359007))) (node (node (lf 14698111123) (lf 117653515862040) (lf 14698111123) (lf 14698111123)) (node (lf 119310502125765) (lf 9298276019115222040654) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742763) (lf 972852292208754696) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 972870983906623530) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 918841536031588368) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 1080987066341130268) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523123217) (lf 81371108990996) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 909804097791148044) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 819754099167117364) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 1008916279371300910) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 7248535608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 1098959680724369428) (lf 2023663) (lf 2023663))) (node (node (lf 15944596496403) (lf 1008892088101863440) (lf 15944596496403) (lf 15944596496403)) (node (lf 581699) (lf 136351925076026) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 9002641686692668473352) (lf 1892515) (lf 1892515)) (node (lf 3408169) (lf 7969795171841569341478) (lf 3408169) (lf 3408169))) (node (node (lf 10537361549) (lf 918834384642424856) (lf 10537361549) (lf 10537361549)) (node (lf 99740291179273090748661770) (lf 1080987070233444438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 972852292208951304) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 9002902918560800620594) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2617319431) (lf 102265520603160) (lf 2617319431) (lf 2617319431)) (node (lf 7315169293) (lf 1080962874132037672) (lf 7315169293) (lf 7315169293)) (node (lf 133605361377491) (lf 90165322702884) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259286072) (lf 7453223277486374420500) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 112710479093893) (lf 123158390063162) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617327796375) (lf 1008906384169156660) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 108858027147334) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 7748398213060121411620) (lf 3260681) (lf 3260681))) (node (node (lf 5838675991) (lf 9298059812248247402512) (lf 5838675991) (lf 5838675991)) (node (lf 8412634141899923931268) (lf 1008923977697640520) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876133) (lf 7305649318299359805448) (lf 1876133) (lf 1876133)) (node (lf 3162419) (lf 891803992932794406) (lf 3162419) (lf 3162419))) (node (node (lf 778263) (lf 123158993141784) (lf 778263) (lf 778263)) (node (lf 44535388921925) (lf 891787499385962504) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657395039200723052) (lf 6125057699778824273932) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342685) (lf 108857020432440) (lf 3342685) (lf 3342685)))) (node (node (node (lf 40133852209159) (lf 927848736091652124) (lf 40133852209159) (lf 40133852209159)) (node (lf 131403384971431) (lf 123158724673576) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 1004423674323501094) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 8117333085738890510356) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706443) (lf 13826023502) (lf 13892706443) (lf 13892706443)) (node (lf 66524279119897) (lf 131953475846196) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053652125) (lf 115455096930384) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178773) (lf 945846087204667428) (lf 3178773) (lf 3178773))) (node (node (lf 48932092846089) (lf 1135030261064368144) (lf 48932092846089) (lf 48932092846089)) (node (lf 8486466157489772093634) (lf 1117015866581385292) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712081639) (lf 765686707202113544) (lf 16712081639) (lf 16712081639)) (node (lf 3506491) (lf 945849385739550762) (lf 3506491) (lf 3506491))) (node (node (lf 352291) (lf 131956428636184) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 882782499154460684) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662515) (lf 7748380185467472363532) (lf 16443662515) (lf 16443662515)) (node (lf 3539313) (lf 120953527566392) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 909834882237677636) (lf 155653)) (node (lf 1466531) (lf 10469310492) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 76972189941772) (lf 112713566560397) (lf 112713566560397)) (node (lf 16309182643) (lf 7305676342096147333132) (lf 16309182643) (lf 16309182643))) (node (node (lf 40134926082057) (lf 107214061027368) (lf 40134926082057) (lf 40134926082057)) (node (lf 1974447) (lf 123158993141800) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571270) (lf 1004413778987139114) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084845) (lf 7305712375291212873748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 44531361882121) (lf 14362894422) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 1135030263480287284) (lf 1531963) (lf 1531963)) (node (lf 1135028616763637916) (lf 14966161488) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3408153) (lf 7305793448880598712356) (lf 3408153) (lf 3408153))) (node (node (lf 84628054252200188107194376) (lf 123155771523096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1646665) (lf 131955220676686) (lf 1646665) (lf 1646665)) (node (lf 16711983305) (lf 7969759126551875895304) (lf 16711983305) (lf 16711983305)) (node (lf 3227973) (lf 7453367404769078444074) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3359103) (lf 972886378411655238) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1008918477186629660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813078204559) (lf 122605479067668) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028021) (lf 7453367388276404027404) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1006739467) (lf 15033983016) (lf 1006739467) (lf 1006739467)) (node (lf 8929061900174174208146) (lf 136354475212840) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 136904298930377) (lf 1099000916571226162) (lf 136904298930377) (lf 136904298930377)) (node (lf 1056863) (lf 9002893894868871446548) (lf 1056863) (lf 1056863))) (node (node (lf 10134659219) (lf 131956429316208) (lf 10134659219) (lf 10134659219)) (node (lf 16980074677) (lf 138550679928886) (lf 16980074677) (lf 16980074677)) (node (lf 942183) (lf 134155384815724) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 972867686713983012) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 900815587817930776) (lf 1286173) (lf 1286173)) (node (lf 13490512009) (lf 138552827412566) (lf 13490512009) (lf 13490512009)) (node (lf 16846250155) (lf 7453367386077380771848) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 990885383758381098) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000343173) (lf 981891930814890000) (lf 10000343173) (lf 10000343173)) (node (lf 1333096278779002888) (lf 810743593928343592) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 62127843385361) (lf 765702102982148132) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880279) (lf 1098955282677628940) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140957195) (lf 123157383241780) (lf 1140957195) (lf 1140957195)) (node (lf 134702322573461) (lf 9150512897748741242926) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139035) (lf 107758515519556) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067569) (lf 747687703466000420) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182836931263069331460) (lf 1116971880478474256) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1663171) (lf 8855355999663247949896) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 666607515399782408) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 909818389160460326) (lf 3375405) (lf 3375405))) (node (node (lf 14832345237) (lf 1135007169977434136) (lf 14832345237) (lf 14832345237)) (node (lf 129207314784459) (lf 1135043460572610680) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 9002983960264349253640) (lf 16175194343) (lf 16175194343)) (node (lf 3178841) (lf 9002983983354093436978) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208302727) (lf 113262784528408) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 963870381587218472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 1004421475165995044) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114393) (lf 9002749779680795328532) (lf 16712114393) (lf 16712114393))) (node (node (lf 918820095354028164) (lf 13423108168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135252212596886) (lf 8855337974269622157364) (lf 135252212596886) (lf 135252212596886)) (node (lf 12839492372788972978204) (lf 108858899685446) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3490059) (lf 801730897383931940) (lf 3490059) (lf 3490059))) (node (node (lf 14429642887) (lf 117657408552976) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821735768226848834) (lf 1008919579919499340) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 8117306057544056471560) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 945847188461338662) (lf 3424567) (lf 3424567))) (node (node (lf 1269903) (lf 981897974504865816) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 1004421473286946824) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974511) (lf 738667310071709708) (lf 1974511) (lf 1974511)) (node (lf 3309923) (lf 990902974870536248) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 945863679390908484) (lf 77978150488493595035746308)) (node (lf 98967120789636) (lf 1008901984511967260) (lf 98967120789636) (lf 98967120789636)) (node (lf 990904631520952460) (lf 990868890211549196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528306159669) (lf 9002776796880513089548) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 79791760605869319544422404) (lf 102265520603176) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 13825065000) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 990885382885965866) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619436) (lf 9002812830075578630164) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10035389081661512728588) (lf 16107044899) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11585104751532957843482) (lf 7527172402059630149686) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778327) (lf 115455969452114) (lf 778327) (lf 778327)) (node (lf 3522841) (lf 9002893903664964468772) (lf 3522841) (lf 3522841))) (node (node (lf 6107144219) (lf 98959536488472) (lf 6107144219) (lf 6107144219)) (node (lf 48933703852103) (lf 1008923978100293710) (lf 48933703852103) (lf 48933703852103)) (node (lf 131956832239816) (lf 7969795155348894924808) (lf 131956832239816) (lf 131956832239816)) (node (lf 3162439) (lf 7453376411968333201450) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3506559) (lf 972888577434910794) (lf 1089541)) (node (lf 1035927981531652258) (lf 119857237147676) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998050958) (lf 1004413777510744084) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863540) (lf 882782500026875916) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 80396297311661228071944203) (lf 138549404860456) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339638579221) (lf 1135043453861691432) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006221000) (lf 122609103093816) (lf 136354006221000) (lf 136354006221000)) (node (lf 974959) (lf 945837291111841812) (lf 974959) (lf 974959))) (node (node (lf 12013723795) (lf 702640708586242064) (lf 12013723795) (lf 12013723795)) (node (lf 2072733) (lf 9298276005921082507318) (lf 2072733) (lf 2072733)) (node (lf 1925349) (lf 6567671468958578475016) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 1098968476817391652) (lf 3326245) (lf 3326245))) (node (node (lf 10478164982626875818004) (lf 900818886352863256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14564270217) (lf 16107962480) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930637) (lf 9002893888271801679880) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244369) (lf 972875381952938034) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 1135014318145765392) (lf 11074117765) (lf 11074117765)) (node (lf 1053944579064422562) (lf 819754091852234792) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396716465226540187664) (lf 122606552809508) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577650871) (lf 1098955282677858316) (lf 16577650871) (lf 16577650871))) (node (node (lf 5167620109) (lf 13087719478) (lf 5167620109) (lf 5167620109)) (node (lf 134702322458773) (lf 131953073193006) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003407790235) (lf 990899676537126980) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 9002758795676143108132) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 98965710602256) (lf 85771907383428) (lf 85771907383428)) (node (lf 11953832472922519257092) (lf 1008919579651063880) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693637) (lf 666607518889443336) (lf 7315693637) (lf 7315693637)) (node (lf 3506477) (lf 990883183661088806) (lf 3506477) (lf 3506477))) (node (node (lf 270359) (lf 918844280247222296) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 1004384089891045384) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 6272559594774731063308) (lf 16040943791) (lf 16040943791)) (node (lf 3359067) (lf 909834881834975288) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 15033983000) (lf 11208417415) (lf 11208417415)) (node (lf 11745452199) (lf 1135007169977434152) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 122606553235492) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 747678909252026388) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301739535) (lf 13691543628) (lf 5301739535) (lf 5301739535)) (node (lf 31339772813337) (lf 8855355988668131672116) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 972888576562495562) (lf 123709890977949) (lf 123709890977949)) (node (lf 3457297) (lf 7969795170742057713700) (lf 3457297) (lf 3457297))) (node (node (lf 31337759301653) (lf 136349106503696) (lf 31337759301653) (lf 31337759301653)) (node (lf 98531217821735768159698950) (lf 131955086458956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892551) (lf 747672308692598792) (lf 1892551) (lf 1892551)) (node (lf 3277113) (lf 7453286339975785627690) (lf 3277113) (lf 3277113))) (node (node (lf 1826959) (lf 14630469656) (lf 1826959) (lf 1826959)) (node (lf 59928551710733) (lf 1098953083654496264) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 738667311950757900) (lf 7852679251) (lf 7852679251)) (node (lf 3285391) (lf 120952453726264) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1098986069003206724) (lf 1335429)) (node (lf 1026919682161262724) (lf 1008906382558543900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 1098955282677751820) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389300) (lf 882782497342423052) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 110510650499205) (lf 112161125400616) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031319405306755432466) (lf 14630469672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426767385) (lf 1098971775352168490) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067245789) (lf 81369229623316) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956873) (lf 16913031292) (lf 9731956873) (lf 9731956873)) (node (lf 12550758555) (lf 1008918478931460150) (lf 12550758555) (lf 12550758555)) (node (lf 1827031) (lf 1004423677678944344) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 9002902910864219226148) (lf 3473693) (lf 3473693))) (node (node (lf 10537361547) (lf 112155286634520) (lf 10537361547) (lf 10537361547)) (node (lf 44535120437257) (lf 1117015866715603022) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 891787497708126216) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 7969903260431649685546) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 107212047712272) (lf 120953527566416) (lf 4630585349)) (node (lf 31338833174565) (lf 138548935098396) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434573) (lf 1004421474092253204) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 909804095912099852) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 11678277678) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 102266258800686) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 122610042732600) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 972858890620960788) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 1116971880478343184) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 9150512904345811009594) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 630578719991365640) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 7969759143044550311974) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 1080962874132037656) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829174317131) (lf 138554572243056) (lf 58829174317131) (lf 58829174317131)) (node (lf 1957999) (lf 909801896888844296) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 7969876243231931924530) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221798021) (lf 98966985670680) (lf 13221798021) (lf 13221798021)) (node (lf 2885984269) (lf 12080021544) (lf 2885984269) (lf 2885984269)) (node (lf 12470512451469747699730) (lf 1004411579561197604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259515448) (lf 738671706507608084) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86321394720901) (lf 1135014320695902262) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855654) (lf 7379517383576880857140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 1098986069003329604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 7305676355290286866468) (lf 3350935) (lf 3350935))) (node (node (lf 98966516703364) (lf 7527172381168909221904) (lf 98966516703364) (lf 98966516703364)) (node (lf 112713432342661) (lf 131954818023496) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 6567779555349635563528) (lf 6778560549) (lf 6778560549)) (node (lf 3440943) (lf 7969876236634862157862) (lf 3440943) (lf 3440943))) (node (node (lf 221199) (lf 1117002666804314136) (lf 221199) (lf 221199)) (node (lf 8634058123378647646346) (lf 74771019005960) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 7969660049559096819724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244381) (lf 990899676335603768) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1122313) (lf 107212853018652) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 918844280247222312) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415315) (lf 122606687027238) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 7453250299084138692628) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956871) (lf 123158994116684) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136281) (lf 117659824472116) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218701) (lf 122609103372362) (lf 139103322218701) (lf 139103322218701)) (node (lf 3424531) (lf 891802890870915108) (lf 3424531) (lf 3424531))) (node (node (lf 48929945329673) (lf 1008926172962832400) (lf 48929945329673) (lf 48929945329673)) (node (lf 118210990497927) (lf 1008923977966075980) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 8117315064743311228936) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 891806189405798442) (lf 3391803) (lf 3391803))) (node (node (lf 2214797329) (lf 16912449560) (lf 2214797329) (lf 2214797329)) (node (lf 59929625501773) (lf 1004392886252634124) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577896691) (lf 747674507715854348) (lf 16577896691) (lf 16577896691)) (node (lf 3457393) (lf 990910671452045368) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 972886377069412422) (lf 1335431)) (node (lf 56628540137479) (lf 8043681221830785957916) (lf 56628540137479) (lf 56628540137479)) (node (lf 61028197556295) (lf 1004393986301149204) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250566708) (lf 945832893065134092) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 109960357789828) (lf 117658683621416) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816619585683) (lf 16912449576) (lf 102816619585683) (lf 102816619585683)) (node (lf 12691900403601495359512) (lf 1004413779524010034) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139105000128732) (lf 81371108671508) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3422724115) (lf 1135024766928781398) (lf 3422724115) (lf 3422724115)) (node (lf 1126002723126591642) (lf 117659958689846) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101313240) (lf 122610311331932) (lf 15101313240) (lf 15101313240)) (node (lf 3408159) (lf 90167201890340) (lf 3408159) (lf 3408159))) (node (node (lf 12550627467) (lf 15032713240) (lf 12550627467) (lf 12550627467)) (node (lf 13490512069) (lf 119861129461846) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 990866690986672136) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 93465736773674) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 927848735286345744) (lf 2483200005) (lf 2483200005)) (node (lf 10920724715757726105608) (lf 1117015863360159772) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 62127843434513) (lf 122605479493652) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130803) (lf 945832893065330700) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 837768497676632116) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 112161863598126) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357895706) (lf 134148203995192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 6272640672762163413028) (lf 2023647) (lf 2023647))) (node (node (lf 29139004497941) (lf 9150287701274697891856) (lf 29139004497941) (lf 29139004497941)) (node (lf 614467) (lf 138550948364346) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 6051198663690790535176) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 801732000385220646) (lf 3424553) (lf 3424553))) (node (node (lf 121506572230797) (lf 12214255640) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233316286277107722) (lf 1080987070501879898) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 990866690986868744) (lf 7584210991) (lf 7584210991)) (node (lf 3342675) (lf 9002920932959310135346) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4764803079) (lf 107214866432024) (lf 4764803079) (lf 4764803079)) (node (lf 164933992267812) (lf 1135006070465789992) (lf 164933992267812) (lf 164933992267812)) (node (lf 120410953375891) (lf 90166329475108) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710125068344) (lf 738671708118220820) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 702640716170477700) (lf 1080971125435793466) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418983) (lf 7527172400960118521908) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 945864779774967878) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293449) (lf 7969759141945038684196) (lf 3293449) (lf 3293449))) (node (node (lf 5838921751) (lf 112159850332176) (lf 5838921751) (lf 5838921751)) (node (lf 1026930679425286276) (lf 1008926176720928840) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 7453223270889304653832) (lf 16443547845) (lf 16443547845)) (node (lf 3277107) (lf 945847186716491814) (lf 3277107) (lf 3277107))) (node (node (lf 516111) (lf 1080976068271767576) (lf 516111) (lf 516111)) (node (lf 51132727140427) (lf 909801897895477256) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657386792662171728) (lf 6567779557548658819084) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3318163) (lf 972886377069330488) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666164741) (lf 13087506460) (lf 22541666164741) (lf 22541666164741)) (node (lf 131403384971407) (lf 1080973869248479272) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415255) (lf 91266713640998) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846250171) (lf 765693307761541140) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706439) (lf 123159128072270) (lf 13892706439) (lf 13892706439)) (node (lf 66524279021593) (lf 136351522422836) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520908) (lf 118753631862864) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3277077) (lf 972867685371543588) (lf 3277077) (lf 3277077))) (node (node (lf 84628054144109948558278664) (lf 9298239956233342550032) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7896134315035445444742) (lf 1135030265090900044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128777) (lf 7231889363602151653384) (lf 16175128777) (lf 16175128777)) (node (lf 3350935) (lf 972870983906426922) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 136354475212824) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 1004410478438940684) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 7969741114352389636108) (lf 16577880275) (lf 16577880275)) (node (lf 3178869) (lf 134148204101688) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 7969903274725300846660) (lf 90119)) (node (lf 1351717) (lf 123155771621404) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 945832893937762316) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056519836713138) (lf 765688907835981836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79790579942186610048679940) (lf 98966985670696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16174669969) (lf 1080976068271767592) (lf 16174669969) (lf 16174669969)) (node (lf 8191327264458147414166) (lf 93464864358442) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889558125) (lf 801722102901522452) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10035172900632860393480) (lf 14631329882) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11584834533905444192282) (lf 9298239976024551850036) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1135030266232406172) (lf 134148203995216) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3424537) (lf 882795692287361060) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 1116978477548142616) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 136353267253326) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081609) (lf 765686710691774472) (lf 16712081609) (lf 16712081609)) (node (lf 3260741) (lf 882798990822244394) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3383707) (lf 990900776921169990) (lf 1335443)) (node (lf 100617059360903) (lf 113260167282716) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717199) (lf 882786897200971796) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641205941) (lf 882782498147827724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5033271307) (lf 131952334995496) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 138553498501160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1117015867454570696) (lf 107758515421240) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007735) (lf 891794095449096212) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 136354475565176) (lf 10403094675) (lf 10403094675)) (node (lf 16980074653) (lf 1008926175512969270) (lf 16980074653) (lf 16980074653)) (node (lf 942187) (lf 5460866824533992112136) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 9002983975657512042532) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 11677319192) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564270277) (lf 15034171482) (lf 14564270277) (lf 14564270277)) (node (lf 15772246187) (lf 882780299124572168) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 1098971775352274986) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11074084997) (lf 123156242235408) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 918829986595848232) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540220488) (lf 1004396186398179364) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16577880247) (lf 945832894810177548) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946296333) (lf 1080971125033140276) (lf 1946296333) (lf 1946296333)) (node (lf 12148056213) (lf 117659421818926) (lf 12148056213) (lf 12148056213)) (node (lf 138003407855819) (lf 945863680263340100) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 7969741127546529169444) (lf 8658034801) (lf 8658034801))) (node (node (lf 99516339626131) (lf 95667175669776) (lf 99516339626131) (lf 99516339626131)) (node (lf 1728707) (lf 9298077857433082495048) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 7305577260705321746440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 91264834273318) (lf 3391789) (lf 3391789))) (node (node (lf 14832345229) (lf 900822184887795736) (lf 14832345229) (lf 14832345229)) (node (lf 120410282221707) (lf 122610311200831) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 990866692060708872) (lf 16175194319) (lf 16175194319)) (node (lf 3211609) (lf 9003001997752602951730) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355786375) (lf 1335320) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 123157516566568) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 990882084351082532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905708437720) (lf 747678905762365460) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 918820095555379332) (lf 13423370312) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 135252212498582) (lf 9298059832039456702516) (lf 135252212498582) (lf 135252212498582)) (node (lf 1567320846287601692) (lf 1098987168514957382) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3375377) (lf 7231925407792333471780) (lf 3375377) (lf 3375377))) (node (node (lf 14429905047) (lf 119856431841296) (lf 14429905047) (lf 14429905047)) (node (lf 98530627489893313900199942) (lf 117661435084876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012120989734) (lf 738665112927502344) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473719) (lf 972868786225610790) (lf 3473719) (lf 3473719))) (node (node (lf 1826971) (lf 123159127375896) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 990866691188293640) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 7748371178268217606156) (lf 1990771) (lf 1990771)) (node (lf 3424615) (lf 111057922768952) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 972885277557784644) (lf 1106053)) (node (lf 125356406513826) (lf 98966515908636) (lf 125356406513826) (lf 125356406513826)) (node (lf 112713499443340) (lf 1004423672578670604) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727597867109) (lf 801717703244398604) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 79791760605869320014209030) (lf 107214866432040) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32439284441139) (lf 981897974504865832) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777753) (lf 1004423674591936554) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619420) (lf 882786895388934164) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10035389081661512728584) (lf 16107044931) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12550824107) (lf 1008916279908171830) (lf 12550824107) (lf 12550824107)) (node (lf 778319) (lf 122609640243282) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 891802891542118436) (lf 3375389) (lf 3375389))) (node (node (lf 3959644179) (lf 100059182333976) (lf 3959644179) (lf 3959644179)) (node (lf 44535120453641) (lf 1008926177123582030) (lf 44535120453641) (lf 44535120453641)) (node (lf 136354878750920) (lf 801715507710803976) (lf 136354878750920) (lf 136354878750920)) (node (lf 3211591) (lf 891806190077001770) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3539327) (lf 990902975944425546) (lf 872488965)) (node (lf 1035923583015338118) (lf 15033663516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998018190) (lf 81370236452884) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1117027414004498612) (lf 9002893890470824935436) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9597722763) (lf 138551552344104) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 98967723868206) (lf 64325255864371) (lf 64325255864371)) (node (lf 1117015867454570696) (lf 5369225272) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974943) (lf 972858889278717972) (lf 974943) (lf 974943))) (node (node (lf 14161207443) (lf 810727101253746704) (lf 14161207443) (lf 14161207443)) (node (lf 16980025501) (lf 7527172404258653405242) (lf 16980025501) (lf 16980025501)) (node (lf 1990885) (lf 630578718380752904) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 6567806593440074252326) (lf 3162407) (lf 3162407))) (node (node (lf 10478164982626875817996) (lf 918833285130780696) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 972888033719779464) (lf 16644833400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8389533805) (lf 891787498379329544) (lf 8389533805) (lf 8389533805)) (node (lf 3293521) (lf 97863783088178) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221601413) (lf 107212852920344) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981793255562) (lf 837768490630152232) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396716465226405969936) (lf 882795693293994020) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9150697582724241866934) (lf 6125057704176870785044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321394720907) (lf 1080963977066709046) (lf 86321394720907) (lf 86321394720907)) (node (lf 1098977826827436180) (lf 136351119769646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 1004423676336767044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 6567806592340562624548) (lf 3285391) (lf 3285391))) (node (node (lf 98966516703378) (lf 1008905282241593360) (lf 98966516703378) (lf 98966516703378)) (node (lf 97926681079912863791333380) (lf 117661166649416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 9002677715489687502856) (lf 7315693605) (lf 7315693605)) (node (lf 3522861) (lf 91266713321510) (lf 3522861) (lf 3522861))) (node (node (lf 270351) (lf 927851479636181016) (lf 270351) (lf 270351)) (node (lf 8634058124478226456770) (lf 738665112055087112) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 666609714423037964) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 107757508788280) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 131954482479128) (lf 13355901063) (lf 13355901063)) (node (lf 11745452175) (lf 918836583665713192) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215151126) (lf 1098968476817285156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 9002758786880050085908) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154239499) (lf 13691805772) (lf 3154239499) (lf 3154239499)) (node (lf 66524279136309) (lf 9298077846437966217268) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766861) (lf 990902975072010314) (lf 139103053766861) (lf 139103053766861)) (node (lf 3490065) (lf 801730900873592868) (lf 3490065) (lf 3490065))) (node (node (lf 31337759301641) (lf 138548129792016) (lf 31337759301641) (lf 31337759301641)) (node (lf 118211393167559) (lf 136353133035596) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892519) (lf 7231871349203642138632) (lf 1892519) (lf 1892519)) (node (lf 3309881) (lf 801734197529428010) (lf 3309881) (lf 3309881))) (node (node (lf 122056126677134) (lf 1835032) (lf 122056126677134) (lf 122056126677134)) (node (lf 51132727140421) (lf 1099000913752653832) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679219) (lf 9002749775282748817420) (lf 7852679219) (lf 7852679219)) (node (lf 3375473) (lf 7248412728) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 972885278900027460) (lf 1597573)) (node (lf 1368103) (lf 102265050841116) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 738671709124853780) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681396) (lf 891789696731381772) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 79174032212100) (lf 113260637044776) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816619602099) (lf 1835048) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248486510664) (lf 1099000916034355242) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16980599029) (lf 945837291111645204) (lf 16980599029) (lf 16980599029))) (node (node (lf 9731940489) (lf 981902379597906006) (lf 9731940489) (lf 9731940489)) (node (lf 16845856939) (lf 8855355989767643299894) (lf 16845856939) (lf 16845856939)) (node (lf 1827023) (lf 118754504335448) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 7969903257133114802212) (lf 3490077) (lf 3490077))) (node (node (lf 12550643867) (lf 113254932480024) (lf 12550643867) (lf 12550643867)) (node (lf 48933166948361) (lf 1135030265225117774) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 909801896486043656) (lf 7449976939) (lf 7449976939)) (node (lf 3342663) (lf 909820590465564714) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 878300893047848976) (lf 134148204101712) (lf 1409392645)) (node (lf 22542605918217) (lf 1008923974744850460) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523155985) (lf 990873288258060308) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147479) (lf 7969903243938975268876) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 7527172397661583638574) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626072694859) (lf 120952655151160) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056431) (lf 9002983966861419020308) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 1134986279256260624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 15033909306) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 7969624018563054534664) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 765703203366191142) (lf 3326247) (lf 3326247))) (node (node (lf 10537361557) (lf 1135006070465789976) (lf 10537361557) (lf 10537361557)) (node (lf 99740291233317385855918146) (lf 138555109113976) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 7969903241739952013320) (lf 7584211051) (lf 7584211051)) (node (lf 3227987) (lf 9002893911361545863218) (lf 3227987) (lf 3227987)))) (node (node (node (lf 7231862348606289805445) (lf 107214463729688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315218469) (lf 981883680853491752) (lf 7315218469) (lf 7315218469)) (node (lf 12470512453668770955282) (lf 909817291058266148) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950812216) (lf 7231862348601457147924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 112709673787525) (lf 927848738104918074) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104730989123407855638) (lf 7527091336166825705524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1099000917779185732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 7453250307880231714852) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 1026932878649893058) (lf 138551887888456) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2007269) (lf 738665109437841416) (lf 2007269) (lf 2007269)) (node (lf 3457327) (lf 882796793678037030) (lf 3457327) (lf 3457327))) (node (node (lf 778267) (lf 1135017065582231576) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 122604673761288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 666609717912698892) (lf 1974385) (lf 1974385)) (node (lf 3277149) (lf 107759387836472) (lf 3277149) (lf 3277149)))) (node (node (node (lf 22541129293831) (lf 878300893853155356) (lf 22541129293831) (lf 22541129293831)) (node (lf 16040452239) (lf 13422362664) (lf 16040452239) (lf 16040452239)) (node (lf 119311441748119) (lf 882796792805621798) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 765693305882492948) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 1080976071694614604) (lf 11745239183) (lf 11745239183)) (node (lf 31339638497305) (lf 119858847760436) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890863261) (lf 1098989367538212938) (lf 123709890863261) (lf 123709890863261)) (node (lf 3490067) (lf 909817289648832548) (lf 3490067) (lf 3490067))) (node (node (lf 48932092846101) (lf 1080987065535823888) (lf 48932092846101) (lf 48932092846101)) (node (lf 127008023109831) (lf 1008926176989364300) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 747672312182259720) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 909820588183715882) (lf 3440955) (lf 3440955))) (node (node (lf 303139) (lf 123159664312344) (lf 303139) (lf 303139)) (node (lf 51132727140365) (lf 765688908842614796) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846332147) (lf 7231871351402665394188) (lf 16846332147) (lf 16846332147)) (node (lf 3482023) (lf 118754504278072) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 990900775847329862) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1008916278163341340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 1004396185324437524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028083) (lf 972854491232010252) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 109960827576454) (lf 119857706909736) (lf 109960827576454) (lf 109960827576454)) (node (lf 6863008549520194945170) (lf 123159664312360) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622509769) (lf 97862910869554) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056891) (lf 1098959680723943444) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 123159933378650) (lf 5570207763) (lf 5570207763)) (node (lf 1532085) (lf 119858981978166) (lf 1532085) (lf 1532085)) (node (lf 843877) (lf 1098999263142862940) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 1098968476817162276) (lf 3473695) (lf 3473695))) (node (node (lf 14698111115) (lf 131948911853592) (lf 14698111115) (lf 14698111115)) (node (lf 110514274869385) (lf 15034138710) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 74774038904840) (lf 16040943819) (lf 16040943819)) (node (lf 3260747) (lf 1098971775352045610) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630683653) (lf 9663963152) (lf 4630683653) (lf 4630683653)) (node (lf 1333096278779019300) (lf 1135030261869674524) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 62127843418185) (lf 1098959680724262932) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 972854491232206860) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 13087703092) (lf 13624500363) (lf 13624500363)) (node (lf 12148170917) (lf 1008918478394589230) (lf 12148170917) (lf 12148170917)) (node (lf 121510733439179) (lf 134155384815672) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 747687701855387684) (lf 1958111) (lf 1958111))) (node (node (lf 10182836931263069331474) (lf 810727101253877776) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 680003) (lf 1117015865373425722) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 6124985639985762959368) (lf 1925315) (lf 1925315)) (node (lf 3457321) (lf 9002812839971183280166) (lf 3457321) (lf 3457321))) (node (node (lf 14832345243) (lf 123157516566552) (lf 14832345243) (lf 14832345243)) (node (lf 120410416455883) (lf 1117015867520909402) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960527) (lf 74774039101448) (lf 7449960527) (lf 7449960527)) (node (lf 3359063) (lf 1098976173398556722) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 109964249595928) (lf 4765048839) (lf 4765048839)) (node (lf 164933992267788) (lf 900819985864507432) (lf 164933992267788) (lf 164933992267788)) (node (lf 1089990970954113218) (lf 945846088077295652) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130805) (lf 7969732111551181389844) (lf 16712130805) (lf 16712130805))) (node (node (lf 7526974222789667537028) (lf 1135014320964337722) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968320663) (lf 109963242962996) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718491165) (lf 972886377539240006) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326217) (lf 8117333094534983532580) (lf 3326217) (lf 3326217))) (node (node (lf 12282159251) (lf 1008918476381323280) (lf 12282159251) (lf 12282159251)) (node (lf 1026932878448541828) (lf 1080987069293920328) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 738665111048454152) (lf 16443547813) (lf 16443547813)) (node (lf 3309875) (lf 972868784883367974) (lf 3309875) (lf 3309875))) (node (node (lf 778255) (lf 1117004865827602456) (lf 778255) (lf 778255)) (node (lf 59928820162635) (lf 74773166686216) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577380161132323242064) (lf 738667308461096972) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3514795) (lf 108858899480632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 123156242333724) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384938639) (lf 1117002666804314152) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 1098969576328912934) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 9002776801278559600660) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892968591) (lf 123159128334414) (lf 13892968591) (lf 13892968591)) (node (lf 11511308765289750364200) (lf 138550545711156) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1008927827197264028) (lf 120952655151184) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293461) (lf 990882084149461028) (lf 3293461) (lf 3293461))) (node (node (lf 84628054252200188107210772) (lf 85764591550488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8486430125394151096454) (lf 117661569302606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999689) (lf 7305676339897124077576) (lf 16711999689) (lf 16711999689)) (node (lf 3547567) (lf 990885382684344362) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 138553498501144) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 891789698409218060) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 747674511205515276) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 891820483728162884) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p31445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121e28a848689af144c26b44d38a26134a268c51309a1135628984d48a33144428c451b8a22146a8a6c3432299449e1a39126a22f080c88b42cd8abe0b32109c1ff0425424e28a9092a1670814859516780a6418a8b2c0452256052a8b1c5570c5545860e2814e8e0f202c383515f83e6031c31981d5035545762b78230845f15e4117515b8b5e367a38ec71d03c11bfe3ee86ff02811cf6405873c8f871f7c3e1476590161d928acc61922af0d448aac7891001454e08e913aa2a309bc05b824e8e731c4439c514fa21a200213fc6c104fe07ba8a6c0710af20e0a1a8c33906a1452e00b85310421452629c801f21cd118e1a38462a28f07fc2b7905f001e08c238cc77f0e310d76024835ca28b15bc2c745c58b8a170c2a34809901620228a1c56f0b1545060228096a27f09b412651058ac2441289ec75b0f0144ee19c803f0282441c1a844638c0a04d42315139953627cc03f896ca26f0d142d38546a26b012c8405099809e4262899c04700ca025a1afc05506bd44c60958464a25f005c00f8096a25b01140a6912b8036025a894c0650461449e289851508bd44962bb85730d810a4e0fe8292a2470d1c0958462a2430d1c23146dd8fba1b7288fc045013944761a183a10ada0dfa88dc2010ade08b288cc0eb04d5445e2d380bf04a11a3e36186110d1d17462e885cd0a8d44564aa80c7143137566ea817b02ea373a6eace1f02e6375271cce39222a38ac1f28e4aa22b38e488a83e31c5944561f48e399c7638e41fd8e24a22735ec73981751ef944461f583e72031443e01d8352842b07fc10a43538a9a0d4a3c4c7dd0f11084e2b08055042544363ee86fe841b1794360404d809a0832885c2fd0c3108560268214a2131a6c31651078f161c063be8700a20b015410851038a6a14dc34050518af24142216c51101f210b2880c5bd066e03ac13450ff8d8a19ac2d684db0d22177c87ec81910361fc287bc5bd0b5e177a166c1ff059a43da87dc33907e215341a750f981ce1b023adc8130eb52df62d785b116f943de02882129e8303e408c4ec19e8208ec11c8ec09e833d0411b8ef2a1eb43d42a9854f203543d6785854b1e1943ce87990130aa240da879c54b0a9a4052878c13508cd0b5e19a82d6a1df00d41a7808921db1b643c150eb806a0d3a117c20100e209d411750e9a01e0ffc71f4b81816a0f4222ec45d17011d4628a90570056064c0f74711904e1d42338c81b0e21039e33986710a8d038e071801101cd439e100822ea1cb02d41e9505184024142802d0e32026437480250e3a1c60f9c1f28e42a1c740ac1ff8e34a1c308dc78e4db59b4e36fc1f28db4a1bf075408650dd87da0f9471350718a2e03fc83850db816a0f5286ccda71b7e0ffc69a50d7a1ae404c1fe8e42a1af0fec2008e26a1ab390481a83ff2021434e2ad90d1809a0842867c1270055433633e90cb8b861b0285bc5130cfe1b02859c605026a0a8a856c2b5023a050a854c56500be0daa851c08b20eb1c9c36cc8150db11b462ad8efd1fee1b4485690a91c3e32d412b90a320ea42dc7be8f4b046e366c02190b32157045c04b46d18ab23f4c7fb90ab0e561b443c485591fa6156c77e80410a9242e2864c129218d42b62ac8fd30ab63bf402081f70aae3fe47fb85490a6614b41058257214642b283ac5330a5a095c85190751ef9431e02581c10295431620b8feaa1871efc4138702a1831b2c3c050bf9c3e0fcc7f550bd8d12186a85bc5330a5a095c85b50bb8086045c07050b986720d4a85bc2511ef942d606e81b503dd42ce031806121630c540f750ad856642b47be50af8a6614b412750ad84a20c3c7d650ab87e23faa367c6cf0ffe186a854c25b1df9429e326816705c942967be8e1f04b23fda3ccc79910261e02851c25704b63df40598e1ea1430064008809aa13f0094008835ca13b070c0a6509b8aa200fc1a9509988120d7a84bc6030cfe0a9284ac11f0285424e32681670911424639486fd8fda1bf2847c65f0d814236027835aa117056c31b90898306421e32d90858e161f7c4075083875a027a3b1c33502b218e416c865b0ec6209c40341558ab6083a0a7c1550026053a840c0b301b902860ff82031aa5027e050800f013d1476288851ca0ff198c360507d868a169c05f83d2a0f70b2474f507986820e9c1ae5077816641d6136824ea0e7052c093c127024a07ba838c5d3085941be28b85d308610d661a083588e6f145c21646d58daa1cda3cac7dd0f2941b6136828aa0d7175c2c650698d66178441288270fdd419e40987988f1b0d041af46cb8d961e32831c34120c51ee6366879a8ee31b543b8478f8d9e1ee23aec6cf0eb91b36366878ea0cb0d041ae4731902a1cc2831c55d06bd41860948152842307fc108472f90261cba82fc1ff0ab6084282ec1ff042941660ff9058a0b704ac0a950598ab60852376c7f70dd9415e0b08165005541560b1815f0055414e33a819909a54146038823083bb07740ea866d061a1a44827c773104e205a319c0c7020d18b6319852f0c59413610082790495412e8258fe707fe3f32825c3ed07ce3f5a824c43916c9411e220843312c5411621f84351699410e034806d03dd40ee027903aa083012c0a9434d86720d3281fd03d207e00bc0198dcaa07f40f469e80391a4d40f60188037007a34a281dc40506bd) (ReplayFast.packedGroup 6 0x122a0eec24903b947d61a3834509a14406124910123ea0c323d3c6c503e616bc06390d68def1bdc3d351fd833607ba8fdc4d523f3079439b51f7904606ba8fac7750ea546be0c5866d235e06ba8f9c04b01b912f618684bd0efa1dea8f8c1e509a947be033911ea3db049c0a851eb808a43bc01551e9a1de025a1acc04906b1479e2d38736a3cb15d41c0516d831a45b28f1c671035d47860228150a3bf14b429e862ea3bb157c10750afa0b2083c00890aea3b7155c3174751a37e0d4214ec227053a00aa0cac0d50ea1064e0c98195005547660ac8182a3af17e489150d58106177486a8110a3ab07bc16d8280a3a71bb437c51d18fde177a8e7c08322b9473632286c08bff17fc36051cb8b8209a28e4c05120b9471e075810ca38b062c336830ca3870924186410f8102043a8dec0c7237947060278358a37f1cb43c551bd81d6092408691010e221b9a8ddc66f076612f28dcd05505cd46de86a810ca36b19fc26b51b38096037a8d8c6710e3946be34888238e32208a703c25b1c0d46b60c8866f06193826704825b1f4545660d79159021946ae0c884bca35315bc8d3c06521cd437e86f81aea34b15bc87351a382b6060a8d0c19909a9467e2bc8380a33b16bc2ee519b83ca04628ccc18d09ba465e33584bca32b1df441051938d52176a8c8c4f50a35463e1df9070902b19b440a85bd049245e63f787110ee645e413441dd8cda1a440ee88170e2209a28c6c4f70a35178e1b7842a8bbb178c35185dca31743ac8c0518989da146a8c3c6910d52177a8c2c4f90a35460e2ab858ea303062c0d7517f816a03928bec0cd0b6209828bdc1c70a3545e60ea830ca2ef43bc04d51758b7617828b9c56f225145c62b6858ea2df1d0c3fd516da2b206ba8aec10f21aa17828acc6ed0e2944fe3c78786897719ac25d511980a24162888c413081e0efc280510f80fe031c08850f780fe031c69350ef80c2018c0f750eb89b2146a86ec1e10fc9435e08685df21ab1bc43fd50cb8b8e10ba85ec04301ba42d600c8096a15b15448ac508b84323afa83bc0ed021d20be0239058905b04d430282a49057003c00d81529053012c8394827809642d2412c20122b9206e19c90ee9033124c84548158d8a43da3b1c2f50ec5204e2a590bc9017435c86a463383e618ca402c3ed22211ffe1ff910e8fef19cc86547f5840244fa3efc33722310d4e19c83528fbb0ce487547d187be43723bfc03f21590dae101907684d30cdc134436586760d9219ac33b06d50b6619a82d8844707e4111422183f2088210fc1f9043d08960fc822484d70cdc1354265866e09921ddc33d07750b5619a82d486130ccc1844267866e099a105c1f704150a560fe8294852307f4148434f86720d3a22ac03f06990d2e19c834a867f0cfc22a436786760d9a1b4c33b06d10db619d836c88a30cfc2284459867e1162229c33f08a512e628584b8897b142c25e441f8a1e107a37bc77f0ded1b963bf86e48eb31dfc3ac474f8efe1d3a3a1c77f0e851c363bf870c8de31dfc37841e18fbe0782091c7df024502b63ef80ac8e2f1f7c38b47a58fbe1e923bec7df0fa11bbe3ef86ee8e171f7c385400d8efa0032396c77d0e591b7e3be86de8ec31df43b047d98fba1f623e5c7dd0f951ebe3ee87ae8f771f743dd47ed8fee1fd23abc7f70ead1d2e3fb874a8e7f1fdc39f472390161c8a379c80b0de51f0640587c08da7206c36947eb903620623e7c81b0f9d1dd640d87748e8f206c3a347e1904e1f8237ac8270de91b8e41386e28f9b209c3e647bf904e1efa3d1c8270f451dce41387728fd31fb43ff47d78fda1f5a3e4c7ed0f911db63f6876c8fab20143ea47ad900a1eb23cec8050f391f1e40a87c68f5720543d5476b902a1daa38fc8130e3d1b2640986c88f67204c3d946b3905e1aca3f3c8290d651f9641686b28fc720ac35947e1904a1aca2b3c7eb0acd1c8e3f385668e431fa42b345298fc614a238fc7e10a511c6e3f2852883c31c840f046f98e3e078237bc72303c11bd638d81e082471bdc09146f38dea048a372c6f902451b8e3798122815b1b9405646e18dc602b2369c6e101590036369800c8d931b24006516b80a61e32183c333060d0c2e199830a861b0ccc18644bb8a1612ea237c50d08dd11c628684708843143c2105049887e41221dcc33d07710ef619e83bc876f0cf41db4457867e115a8a8c20322a10d761a0835ca25308048945099868242621afc34106bd44de1019136a2630d1c898404d83fe01325c0c345170143c630290f0a1b70d1486d509b8672426a84bc205212d05560ff8154a1cb0d1487250a9867642a2846c341211945a62ac9078a0a713cc829420f83fe083a218c5170861092e101824a849f080c127424d8406093281dc34520750d6e1a0835a899f144c267435786820d5a1ebc34507ad0f461a283d0879f0d141e7442b8a2e10aa214c517085110be28b842e88bf0d1c22f4231840208c2116c201045908ce100823284a3080c128504d816e413214fc205053d0a8e10282a288cf0d1c2334461868e1182115c20104550e061a18380891b1454246448b8a2a122a244c51509110a9e10282a68543081415042a5840a0a92129c20304a50e0e1a1838286ff0d0c1bf437b86860dea1bec34306f90f4e1a283d287ab0d141ea4465868e1192242c5150909)) (q (ReplayFast.packedGroup 6 0x411e823895f08762d929c3d38712ee10fc4af5387888a11045bc538581ea07ba9c1cd35270336fc12d8d5ea5bf4b7c15882bd1f7d4b7e96f8eb29d0b3a1415982b11d513a1674282bd1f754dfe2ff82a4a6fb145c07c81eea6f71f543db53798b96151a9bbc4e90a354dd635b87368bbf16bc36285dea6e702f426183d4a6e302cc128536f8d6e1a728fec51323f94db606c8f4086bf15841af47c3807a0af43e1536b99f24c6464b53698bde0a4a9b3c2bd056a312a9b2c46b24a94d8e0e09134a6c30b2c9a6535f8abe0b2410748078f7e201a9aec2b704154d6e136824aa5670c3c19845f1896a17c49595359802641929abc00106a14d5621a8a90a52700c494953318a2a145c9985353838247ca9a8c38520c94bfe023821083fb1d6c0fe871f052a165497f534f8086045c04d534d8382053a996c04926594d2e01e81408ea301043a853498166093a91fc05b247d4d1e03290ab808642aa9a2c5130a2e02d41eb5343809e4192601c5130a2e10145c04bf997f24c64601534199ea12d4687533f80a2084299ec0210022053238cc4dd174d1ace38c86b2a67717b430c53398552053a649c25b04aa324a99bc41726514cd60e285110a264c528e4c2c70ac24722999c2c720b14cc6621914d18a94cbe288851509511bde37b841ea65b019404e53078a2a144c983532b82520a92970c5fb25c11f8e40487e2a653017c2b283688f8717b48a79094883b18dc32d880f100e1f0c3f0841d08e14c9e17e8818a64b0f942cc87b70f1e1e743c383bd00060d4a991c52d04a14c862cc83e9096a0eda98fc5150a2e4c7a367c6cf0f0d4c7e033839f06f94c761f390b8a5b74b6c3c5531b8a222ec298cc5130a2e4c5e05f85a707ad4c5634d8500a627006406e53118a26145c1e883cf002214b43c642158abe0852987c51113dd43c628a851321e14c361fe90b8a29f453c30d530b930a27e426e89fea39703c48e549f78a2214544fb530989321f1e3e38782a60f04ac23353038a2a144c98153058bf2449a981c12b08c14c063808142a1e30d1c8785289857a082a8cfc071233d25e69448978a5ff0c1412852fda21a1eec0a08493067d4bee02f8220a567029c1f592b29b0f09546c34d439a860acc15a8d3c9a87350c15e8d548be3149c22b430b8be217cc18552f98ada0dfa97bc53d04a14bd61879116a5e71eec3af52f1861e0942977c4a50a394bb633a84cea5d719242a352e98a6a439a973c5a707a94b9613690e6a5c7004412752e1861e0a9296fc2b31d0d4b76053859907da0eea96dc70102814b6619f861908d2194425652d787fe0d3a90ec64d24394b56025815325a700840725131897e44c2968c1af0cb6202438952cf824217cc22b52cd8aae18c2965d2870fc949f6203927ca5930fec1a952c782560532962c52d0a7a18a2961c5570c511b5636a878aa583149414952bf87b2039295ec72f04414aee009802101c14ae600c80e0a56f016c0b98086a56b14bc29b858ea13b012c84e52b3896a0ef23dcc7b907754ac60079064a55f17e489052ad823e0502955c20b237e0d3a954c1c101c94a9e3328588a54b00d41a890ed01154a8e23491208e371e5438d5285849a4a1412552a1a10a05fa94fc7e90c314a7625f845ea53701740465299807a05cc11d923ea52f14f43155295801e006c0a847518ea2082a949c05d02e60232948c5a7017e094a946d28d16e94a3e2ce83baa51b2dec24989daa5171e3c3c95289892625ca943c50f01e207825a6d047169a10dc4ac52858a6a00641195283873e0d72940c067013949fe0bd808ca2d715648b5527d897e436a93dc47324f3019c1c05277874e164293ac55d213149ce39487e90c2949c61d38356a4df17e4314526d874e49ae2ac8356a4d304d430282a6a4cf0eac024835aa11b15641d3908ca4cb1564027878ca2d3014c8b447598eb21aca931c24d049614b40088210a4c3014482f510b8bde047493082930ebe1d6c88687fd22160502930c2f105e6497e0a0914f0c3149760e19040a4b702cc1255091807a0504848820aa4b311cc1d092578ada0e0292ac5f302420cfa929c55d07520d72928c6190fd21ca2926c3ab2499493e2f78618a49b15641ae524b8bf244c2924c5bd0bbd11be249846e8bff180c2ff52478cda1a42922ce951fe20af477c524383c6135a920c0330476154c15c923f811a41d683a820aa47b016c01a808d21da0d3291dc1a10cfe134a91cc0f301ea00aa91bc18b0cda0c2a91ac249238911be0ad863708dd48ce3b28776a463137c8d7522f934616bc4cf522d8aaa0d42915c133005548a682a802b05320b92913c7ed0e2948966cf81751d39488e26e8bb096fb2df45e185b316f148862498b9ea43f445c10184d70176066c128853f00551a4e2d78692a43b059c24650099c72201480483ff205d04ce099812f03dd486e8168e4907ce405a90cc5b114012e564bc84371729476604091d8a3cf093c2e591e697832f044bc843d1729485e2e980ff085d48562a8834f22aa184a8e8c05302a1164e3f091d08b2316442958592a1bf07cc377871721bd474e8e9810ca427010c06e521180b6088a907c081030548362978214a417169412841d383a60c32904c13d03e206b2903c66b0d21425e15290970c0a134a902c0450131480e0af82e0a40304a414f51ff82ce) (ReplayFast.packedGroup 6 0x9d487354d982ea27baa6bc035215953567a782571e61530611b94c0a9a70fc4a3e52d380264b4aa68c5ed0c35533e3cc83baa97f08dca5f54cd9b363bf411b8f4aa99710e45485045a08a2d0aa64d4c9298b532ca628d5ea99708e411d8ec4a9933d1c77c82371b31531e2e590db2915531611a8d70a987267424a8aa49a5334ac12b8d289b0f34e46c38d66a983016c8514e0984ae3822a5fc05b297b153c85154bb9cbe05cc77e50a38066428c10550ed8fba00d4876549b840a526a7adc05d00b63d6a09ac605026952e62a7820aa96f153487a54b580b651f2a59cd7b04ae355aa58cf7304ae3bcaa57c05d00b63d62a56c7790eae472aa55c01500460392a54c249239541168228b5ea94f105c4715495a92a27ba9ded3bd0bb552963f685daa9470efc215500981a2035c82a4e3983d20462411c34306820eba348c8230d211afe35f82a6900b38e4804880508020ff4805482d905a4872a50c05f0445413e82791c4a93f0dbc24651a189da46823b3c7570ecd527621b8b928d1f1a3c9f7549b8d7e00aa09ac13508c952669ee82b920474054811838b1b810db602f836ca92f010c04c5495975e12545a954879b76521c7f554458d6e1aeca22549393a610e44f3549182ce12b235fc6bf025a508aa2fc34328bd523e73182b51ddd52362fd82a2a8bf0d14a2f948b81f210aaa44c2b31d15407621a8a2880e703d40395001a00236ec807838b2039521e0b98eaea90b155ca2b548380420a92a40c57106f551fe295947ea89f510c4fa465da89e1972a3fc52d0ba951f62a693c2a8bf14e4a2f547b816202bc0f75479809e0372858c6bf28ca511c858547782620c4414f547580d60dfaa39c5a1049d51c605d81eea8df40e415c8f24a8db06d4072546b8b3e4392a34c00f00320392827d04f248d519e2d981a5019a038c72154658b420932a31c435076640aa577c5af0b622bba96fc5690b193a1696f81cb071e3a128ddc5370a7a17523e7c50f237619bc3e752a182b218e4950546185ca0b8c0b190e6a8bf14fc2ea545d8dba1d7aa2dc201040a0b8a3e7c7cf0fcd51662b4858aa8af15a42c453798b9e4de2a2ac017004a0392a29cff71fa60ffc70f545180960532a27c34706861212a26c205068e18142a346a185360b9232ed0570915196632e86a10cb1512e08081eea893184454e468f8d4e1a3a9c9c48b27261212a23c0b7049d511626b81e30919510e30889b09047208c0d65441a46a062ca1e543f8c222952a1ec7750e3950a60669428a87713cc8d052a1a542195a561c30f04992afe55f8437158550e6010801b020150de24f851ca86b059c17453f9946204f457d52dfa5be3c7c72e82b51dd5072e0e593f8a8670c7ca18c2a7059d50be09e817ea85b0c8c19582a4a85704f451950c3a186060a842c15905ea42149e3539382c21192774c159272511c631b84709d0b3a147745429827a061283ad075010d509e02090b8a83350646df5425824e05a2a11c13103dd508607c9420a10b42140c15421816202d49be93f50855412e8258e211c2a0f9470c436d8aca0db2a0fc16705cd5076020820aa837006c04c5419a0260e2c81052fb8aca4bea9f9cfcf1b320e2c7ed4f8f9f0e3e3c1c58d82a3ef12543b14d4382624fca0e6c18d23ee481a0e5c2071a86353c1588d9083670eb404e41b1861e0b3a0c2c1b1039606ca0c0c185039a0602a0bc001069d505626b8500a82701b41185411856a3942774cf151cb20ad4774540f81624f92a06c1c70815502e20580e0a8134dc41909080a7774eec78583f31bd9501e5b685af16e150162d785b1168d500e277869ca8035004a01839907263562a01cf07072e357aa00cd631e360e54784474f8e9e1fea9ffc1a106394ff603890e6a1db43b404851d98b5e16c454550878c72421c8ec53fb80b64f0a9fccd431ad14f766af93dd1e0d4fde0e380dca7eb01bc23d8380a7e70c4415253f18dae022a9f7c6c30c22195a9f6c24f27d7004400c809ca627003c98953d99de64f646ab53e9861e4dc29f3c00f27bd4f960dd80dca7c70f943ee53cb80964f2a9f0c49323454f7e05881bb01c94f761c58f0ea7b70b0485353d987163bd29ebc0311ab14f5618a8250a7a70d8c23853d182520a8a9e7c1c701c54f3602e93c2a79707040a593c980420372233c13308cd4f1e31c865aa78700d49e153c5874a019c97c53c381164f0687687dca77f101c87247e38fc6196a9dec8090fe509ee13d85d4a7770fc41fc8de0a77302cc07052d583864b529dbc04301c12aae54385b315554ed601f85ef21594ece1319348a763019c1bf53af8bde047414a53ad823a4da29d5c019049d442e15d910a853b081414e510f83e6443a95bc239256d4a6615b92988d271b1434951d983ea47629d4c11724254d7601e935ca63b00ec98e530d80764c32943c337250d46ee0c891baa74b15549d247ff86721ffa9d3c04720bd432e07c90caa0a7144c82953a580820d3a9d1c04f080a45fa9d0c551273f0e5c1a8539d897e0f529cdc051038a0b1c0a95399878603ec215511f80ce0e8c88f51ff8c9a47fa9cbc5570cca0eb48a253958ad215ac36052e58ade4b92933c55924cd4e4e31c82d6a7230664269538f856e0aec6b4538d80de0df2800d38d072a0e3c800538d9b620e1c6d4538b8b3e0f5a9c4c06b03dd))) (q (q (ReplayFast.packedGroup 6 0x176a63fcd1f187e00fcab9956318fe55cc287850d0f021b2c1d083ad2ac9022668f8c3f2ae632540448d18992b143422a81772611022663f8d1f187e00fcab9850f0a1a0e841d68ce717da01740b983670f2e1b2c36f878101124e94082956118dd31fe68f8c3f007e55ccabb8d191a2215241a7878b0e5a156c6918c6f197a4d7411a823b18fe2fb403292e504ae3252abbd5731a3e30fc287850d08aa1e1c3c187c90f56126422481750206027c5f64d119a3e30fcab995771a2200fc287834d0f021e0c36587ab088e175c286957b19ce11cc5a7557b8a1e14341b285630b1955e605383b8aaef00fc1a6913f2ab955ce68f8c3f070a55cc66a803f072a0e4c1c38bed1a32339c2b6806724f211cc688955d0f1e1e1c85c855518de55d6023809caae70e142ac9065009e015460a8c6f04b6348aab3c1a909c55576285850d023e114a9a8c3b922d7419c3e94d1f9a46557466a855922d633dc68f80530a1e142c2868599076e1e6c3669351249a559c8325351aaba33542ac805326a145aeaae8cd52ae6100c8b55573aaba335402995730ab21e32ab9c50f2aea0efcab98b82aaeb55c4ab9c5192aba45a466a55718a162e9aab3c39d2acb2fb4673955f80ba0d9a68fd55f1a3e33daaafc3df1a45347e95f8d1f18294afe1fc8d229a3f02d495f81c31a3e0fd469152bfaaba335402992beaabb143c286956518de1554ab38bed2aba557c673805d06ce1b2c3c095690fb955b6287956caabf55a4ab28c6f2ace2fb4aaf8c7f00e20d0c100955d0a1e142c9d287810f06419c3d987ab0892041460a804b2ae200ac05180b5077233daab8c50b0a1a046c09584531a21559eab39569008a5594637850f274a1e043c186cb0f56112408180972adf143c286805900ce0d9c673556da74a55ae3c28448aad30fc4691553b8a1e54eaab2d5652ac1559e1c983871a32447c6735565aaca4e9c5f6556580760fcc287955d020a11243d587832ac743ec6915561a1a63052aafc2372abe040c0828c152aba558495582a9279555861ec83ef01c6070c68f555f8aaa557411b805b29824f0c15483d907e60fbc60a92d51a3d55761ca839919aa45a468c42938be60a4a1dec5990779556e017808aaab310f45794b4d969a2d0aaabc4eb0a354f1e10c93c7047e1d0e3a18810aaab187c3119378aaa7190c3605551841216bc7805087892a421aaa7c1f500fe4c9a973c0bf25cd551e0389546aa9b16042bd8546a087005401180e09dcf410c1194e839dce0af41598e82aa9724fc040898caa9326b403f894aaa8f15e41bf495b92b601fc4eb492f810a020c49755458c92122a905c31724153b9e72b82b51dcd550e29a852d0b1d55062ff82a0aa7f020c0e545fd8c0217f4360553d96e22ba43088b6eaa774e943c2844692ab27344aa807f14e954e622787858f5a1e12a9bc5f70bea1b02a9ac1f3018e06baa99c5ef02424da4979833e996b32d40f747df8b8208643ef55318c7e18f42a3515d8b7610f48ae552f8c6e124c32d447182b6124c238551581fe174ca8a9070a41f07d4907552d8afe1614073552b86de485a2f0c6ad0bc154a66e582b51bb95046a088eceaa4f082413040918c82122a047c0910002023a10ac2c9042954962528518aa47013ca90c55920c9547e2ba86c0aa3b4e542c45449a8922a6aa8dc52d07ad15862b09064aa3308041405517802a007404d5515a22e0a023acc4f70a310df6035837c84d7143c19b85c10eb209aaa89c2571ef554461a283410815543e2fc845eaa1b0dec1c0806b0e6d542e033809aaa1307cc06381ccaa0f168c1e755058afa160c07355038b0215ec07355018aaa047c848414587564cb209fc145000a04faa7fc56d074a163220fc1d5083d53f62b492a6a00b0d0c802539f80624e7a3e1c5530f854ade01892b684f7168413d46a18c8e1a82774c2f51dd14e8601a93a0a87719d4a1d541f8c9a507a9fec57927f91bde28786f6a5fb047c97e51cf888a473a802c5710a8d38ee8028e259c4a38ea710ce2129fa0fc41fc8e14a9fb386c1ff8fcea9f709647bc4e219fde3f5c1f98e20a9f3096c768522187be3f328bfc01300360272493d17f175d21ae493886b092624628bfd22113dd402e0218ed29f3b15a42ac858c9c0f381c7ce8e4304aa3c72769c40722fd380e701825b04b23b4a701ce0304ae378271dce3b07c20fcc8054e3b9c5a0f6c71d516fa2de0912824c5690ba910ce824843316f12e4e21f8aa2886741242198b92a76315c421193b0a9ef0194a6e54f5a1721f5627087d50f094aae2aa8041255553ce01f80411cb9539e02f8224a2af154401f91570c394d5655193551509530ea618a7a9c133824a7354e9a9d2354a7cece071f3953c62b9822c84f715cc13d54ef8ad253b62ad858ca9d716642cd8f76a9d33b4412c8dde9c0f53a412b8e06a9d3379412c8ed89d97156ca2c4d779aee3c047658d669aef53a476582351aed53a66cf82371e9d3b2e11d82391d95354e7808e2104aa3e02694cd531a5138267048edd04b237a2870cf6121c236fa6a9c25904b6354a712c7d107f20fc471254e79f46392412a8f24a9cb03dc08c54e3819a2812947c0ab251d53860b982d3131d3d4611d82371ea1537e11c8ecc9d87016c02e8ec2a277047c89d4db99b6a0f6c1f88db8a9bb15cc87354db8ae6) (ReplayFast.packedGroup 6 0x1e2c29780a3015a490412b8c23181a048e5f380b50166320a056c7550a1a1b2c287836703ee419c63f803519ce1cbc19c86b10d5e075c0e881db03be01fc95582570b560ae415986e104d21b2409186e30dca1da438182d702fe087c24b85670c1a1c7a051c50d0d96143c1b381f70206419c63f8549006a339c39783390d621abc0eb81d103b6077c3838765014601fc95582570b560ae4159817f0de60b5c24b800d0c1a1b4c056871f0ea61c84134821e81471434365850f06ce07dc8338c7f0a9200d467386df067214bc35886af03ae076c920808d046e1c8c2d5871f0bde1bcc00680a318462f9c606cc07180344c46004be7838647ca09fc2bd027d0ede29686b10a1e142c0ef86a5187e3354ab6953b020a304465e85db07720edc3f780070156148c3888c9104d20dac63e823704411ec62a487b1006a1f7467390fb19a91ec65f58bcf008243ea375c7870fae1bac5f58be707e23052375c549006a339c3c387d70d62142c0eb81d10d4a1bac3d88c3f19aa346cab6953b09c604140d592270bb51ec63c387d70f02419c1f88c7f182a1ec461b8cef0206041460680b526a51bae3c387d70dd60fc460a8c67057a4aac11d8cb68dd7152401a8ce7187e335415e92ab047632ea062c0890db203141f8852f0a92143c2868c1700b2019c1a587810f0e1b2c83387b30fae0d9c63f8c6f182a337466c8ce122621baa60bc0c518d6305c3c090fb005a025a60bc7b318de31ac8a086eb818a0fc48338c7f0ab614b42a486eb18ae317c60b909b0f621e1c3eb8c1518ce49f45f9909b0f161c0406382590efe311497a8c4897ef098c14546eb818a0fc48338c7f18d614b4ab6953b17ee096c12b86eb1802328c6414bf784b6095c6038ca319111bae02093a50f161e1c3eb87e90e021cbc03a852d0a921ac428581d703a2077c12d81070dd61b9c374873d0eca1c44338825704d22fdc2d78c8d255633948ab84e10c3606bc29285ef028604fc774800905fa08941214ce597e2328e0219408991b0ae415e8c2297ef142c5fb927d0b5e138464640c598d601d42a486b10a1e142c0e881df0d4a30fc0208ce719aa55b49d2953b0f021e2c83387010d9633948a08c3b0bb61fe437781070c66031412a877f0772324465192f519e53396287850d00b2019c1b38ce499ab0fbc66a4cedaad60d3a66ac3f307b63352635c1030a921ec41f983ef07e20f6c6358cd519cf0d4489f8c6e99ab14b465ecd1b182233cc93e8d0c98df142c28685ed08a131ae0208c3f8ab631aa3d8c50f08921e141a546d98db233443d883f907ea0f7c5fd8ccd1986071c296927d198e2fb43de872d0e0233442ad8c4f070a30fc7698bd9005a012c6378085184e0af4a5c4c6f805a012c61382bd25592fb62f6850b0a1a116408d811f213a309a3d8c6d9070a1ec4660838f17b233442ad8c4f17da33442ad8c4f0a5a30fa629c50b0a1a17b460a937b08a130562858c14987f010c2848257190202cc9b881172752065c8bb47b18db233442ad8c4f0a921ec466385ed187e309c15e811f2aba00f43de87b70f661c04396879d0ffa42540a0825b041631fc40981a517f602146618ccd20162f6261fc6d90f62331c668855b189e0e14296854923de2f64019825b17f630fc0388c77046e314c392820b04ae0acc64093e91935314e2f6850b0a1a1ecc2284c3f8a6614c40258c3f005602cc12b8c80987f17b4285850d023604a422c8c9b0f7a1edc15987610f3a0a5463f8257060a330c88b8c808f631b641c2855b189e33443d88ccb07322f64033825b187e2fec00981172a1530fe299853104b62fec12b8043190202cc0154bed84b62fea3d8c52f0a5630fa36cc55b070a15241ca8393070e1b643d88bed17c6337c63193c500821e5c68490b900ce1e048338c7f19da109429985310a12096c6058043016a48aa5f6c55b0a5e14ac5f68bcf17b601043cb8be1187f11cc1c0801b22411e5e285850d0f2d2fb62ad850b0a1a2fb46298041187e33743cbc5ed0f2e0d4a61fc0410a5a30fc12d8bfe987f142c1a987810f0e419c3eb8c7f19b249f46708c158d1213825f6c55b0a564f1493c847317da317c295927908e6019c9a7825b180d2fb603385330a62152428585090a1a17b4228878f264a1e1c85c909b0ffe00b40208c1717e6315c05a8425219d1ec62ad85490a56142c2868ce518d62fac68b9279008211cc68685ed21721e5e89f84508db314cc298852d0a560f641f983ef07e20f6c6088d1b19ca2fac68b8cf3277e1094021806727ea436c05a91fd0055022604486d92ad2335236cc08907b2499495f8c1488ab14340ba84992aba1ecc3e240898112335422a924d17d9115665e808919aa55cc68f8c3f0a1e00c43d884470892175c0828c1521a631bc15b823b1a321e5c22a86d90e4e344222ac5592526339c1ce84548f6332f40448cd50f6208ec8828c6e8f631ec436f87a920ce32f468f8c3f02e600c40448cd52ae6143c2859293011e02346738105000e0e7460a83b92382101467b4d198e5a00c415b823b1a2352e46914c95815e02d439b4c7f8a1e142c2cc83b688ab55ec2c6856d19cd0226ab98d1f187e143c286808918fe346422a87810f0e1e0c36587c90f56126424b8447089205d45f6956f02061ac435786a50caa025c4068043008e1fb460a8c6f04b6)) (q (ReplayFast.packedGroup 6 0x6285850d017200045ce850f0a1a13a41df8b8c83af0bf40ed40898a1e14345bf400183ae01dc37584bf075a49c41d083850a1e14340008cc717c2337401a805d06ce1b2c3c090fb1a19000604481d7074201dc1d69271070a1bcc00087930e431e3c63746f399821bcc5ed40018a1e14341b283670a3e000402e8ce717b11bce01a855119cd1bae05c86e088f7143c2868b75171a2d6c21f84411776432c4b941d78172143c2868b7f0172075c23d850d0dd6171c5a7843f17411bae286842f01f2159e5a7844112c911ee2868b6683af02e4285850d03ae11ec5b941d783ae11ee26180b90a120f3c212856d27ea07ba1e7c56d06f5075e05c850f0a1614242868b8b16b2108c220897103ae168c83f954283af1434285850f1716436c7a081ad8ada49e205cc0770a121bac2b3847b035a0f3c1ea80b90de61c840eb842e8e43142c28486b70b8e54742508b5d16ee10fc5de46f38a16127c5d341ad835a143c28683d90806101c5fd86f3070a0e841d68cc117b2041402e84490da60d9a379c4070ace01dc287850b0e421da45c78bbd16ba11144ba80f90de51da625085908e4306b420185670dd60d1403b850b0e422d443b4856d19820e3c5ec93eb013e432c1eb472180ee143c2858b8f0b8e1c842bd84b08e43142c48f85470a16142455089f90bfe329c85382f1164d11ee0d685670dd60d1403b850b0a12079405e83d507ae100c203847b0de6171c217847906ee1da448f81bf0e411da6250858e8de71bcc25094570b1215b421746f38a162ef45ae844512ea3d04a7f92df085d11ee5fd850b093e0eb45ec919b0de506b62b386eb00ee06b40f280bd07ae1da424f84a108f6159c3b4849f09421bac0d680bd07ae01dc1bb858e8ed3159cab841db8d5e07440ed86a521111c8687c85008c271aec211848c835b159c3758509035a11dc30983d7017207ba309c567035a11dc285850903de4df421380fd174e11cc2858509093e17f4232801301322d441c3839517b506b62b386eb0a1614240d690db079e2e9c5b4849f07e62d441c381d717fd06b6309856703591bce082897488f710bc2e3945683af11ec21281ee835b04e426c848f0a16075c0e881db174e127c27b8b5113da28b41ca817d0e0a19c40d64613811215442b386eb0c260f6420386f318de1e3c3c3909b217200ec5f846f38ace01dc2858ba7093e12845a8838722e23372309c50b21b60f5405c8613180e0fcc5b446138aa231bc3c787870c260fcc01d90b88c2715442848bf1007e07bc673847b070e2ffa2b3c6eb097e130426186f30ed21c84309849f094213b41a280770a12159c3b184e52a3a171c3604567811215441a280770a12159c1f887a90f4200fc1a884412a3a171c360847d09ca4df442047a98f021ecc6378d0c8acf0d1403b85092a3a23b42e385668f430fc461d46138de61da45b583f1097e343437980890ed22dac1f983f11822184c0e385068c2731bc3d987fd0bda154425f868320a6184ca68865105521e841c284b08f4315445a98ce7075a00d401f814f17951c8637586f30ed2439439083f10f370fcc60847698a1e1da2379c50f0de61da627483bf17051d8e00a802702991bce26084bf0de6143c2848b8316d61d8c251864116a610fc36085c717591d8e2878b83091e01dc04486a5175e12c41c2836f13de4874590876324e214346638cc118de4a2c85446f3898201dc284849f09424e542c746eb8de60f2c37587238a1e2e0a390c50f16c51bceab886eb893e1284aa146e588e612fc9ce853d08bd1b8e13693fc8dc3142c2868b9c8007143c28580028db31f5c27146d38f5a1e42358c7bb10010e8e1d1927a8c1b171c21645678d82139632292ea808f011c94040778ab201da226cc7f22d630521dcc7ab0f350ede05a90ba85af006c0a64123884a51d2062c50b09e213dc5ae40778a5a022428786d900ee031409183d919a20fe41ef8bfb198649f46638bed0f6a1eac16b85b10899077e0e282c1029d048e062807701121b64296850f19a2048c0ef87a90892040c2ad8c4f05ae101c6618c7f0f421d840e3825719024dc489a8305061e309c64d8e83275d0b5e08193ce83bf14b483387b318fe330c93e8bed198d048e03b8bfb00ee048a09fc011012d031603b80c517f6048e2ad8c4f04b63342062c07701121b646688ccd07ea1a24287850b018a330c2058c7f0f3e1e6c3eb87ab09ca11240d2810301c5031605a80770112333466883f50ab6313c0628bd9022e010c6668cd10d1214cc298850b0a12484c9f281a5038243bc2728c2700561f6c01e82bd02364c02062c0770112333466883f50ab6313c296803304ae320488b836b061e31dc64d8237056652e439587d9182902b605a80e080071e44365879d0f020ee4001834e8147143c285957880ef022436c852d018a156c3d887810dd6419c03b8beb179e0fc463f80410f2e2f745f0927d04b62f2203bc4d90f061eac3c090670e5e14b42a4850f006a339c1db83f118fe1124223810500ee2fcc62f927d18ad01de081878120ce31fc2a4803519ce14bc29680a300ee4aac12b82bd015a301c6008bf0815b048c615927d1861028e3c584d90f0e1f2438085490d5e075c0e886a50a1a028c15e9299255616bc03f9157027e126496840a38f02040c8338c7f0a9200d467387870f92) (q (ReplayFast.packedGroup 6 0x116e22d879b19a1066e0cf819a88ff419400792f888b70fe41f88bfa884707443914377a70e2d7a1adc7b1085d074600085670cae0ddc29785f70bf217d40e888e706de55c45ac8aa109121cdc2e394fc83a3159c2858ba7077e0f3400083770bf215142a1835b0cae159c30481d10d4a2dac5e785c70846109c3098919175a48740b29057091e110c21f8b2113de25a45a984a3012a2ebc08c82f5032a4a842838a2f065610b609e8af886ef195c2b3837708b610b4484891b26f223941e583bf0a8e19242468966885b00042ab865706ee116c2b38509121210b222dc347068a0d0c420442da6f2116c30387bb0a8e0f2c39b88e90d810dde2b3957086b7159c2858ba70cae159c000835b085a13441a385f908fe0dbc1bb89090d5647ec39b867b091a28b420546ab8002172c4fc435b8cae159c0008509077e0d6c0f28427084a54dc24686b509a611d44848bbb16d50d6e1df83cb0cae159c00089670d561ad435b85f7085e0dbc35780150a6623cc1ad87a08d5f0d1400085470aba1e845b546ab8a12000432b86ab12ce0efc1e583450ace1abc2a3855d0f5a2daa357c56712111aae2fc84d303c6184ca9b46578ed2159e379851b09b2000430486af0d56142c352850d173a4ddc2758b67174a159c5d085ad087e1a2c5a7881d25de147440489eb1746123c32b82fd1525159e37980010a1a155c2b389650a3a432c33283a122e1159e00085c70a1a1bcc2858b9d26ee2d9c28d84eb0a12040c2b39537123f155c2c386288de71474285848f093e128448f89ed16a21bcc5d5491f8002127c28d84eb0942142448f8b7297bb1a6c28d4bdb8f1a38ea5e7c5092a6d2f2690e8135214d2eee1a280011776181a5afcb4312b2110c5af48e98d6a11fc550448d81f207a428486c1091a0d0c1bb836f000223a42ab87ba891b1234263842891d323cc4748441108d2ef633284b0977715743d647a99286110c55147a18a121e8436084c10f512dd628d84c10d812dcea9b92c286af15741ab4a2d8aba419400a854693f3155c80249678b9e0ddc217491f8002171ca42491b8aae00023edc0010aba1f6c67983db19a1246635d8a2d12e91f6e1ef83f11985116e29b853b06ee181a000c91f00010d7635d866680ef50ec0a740018e460d7428687db00ee1c8c000850d123101de3918967000201dc286834708b61c8c1ae850d0fb5116e5cf845b1212181a48cc975173d1f6e1b78b9e8337066c015447b865205321aec72312ce000403b850912320d1c23d845b06ba23a49bc860708fe1f6a303d379085210bc1e581e92a8a151a1aec91912ce11ec22d8347000201dc1ae860706ae41941df801526f210a2303c60719960e1c66f4607871a0e4c660435d9232259c23d845b068e01dc1bb835d079624242a3435d800201dc303835d20ca013c02a891b0732302c631825b1a2d246e5e48bcf04b62faa303c47b06ee246423f8967068e01dc4fc891b0c1a1cdc07c85090c0d27e623d8377123211fc4b38347000201dc2848ccb072a2f8c306873701f2181e36095170f7511ee4b380010a1a2d6c23d83bf0c0e27e42b6927916e527e62868b5b12ce11ec1df89f90c0f143430349f980ee15b4958838088f7143423d8b5a9233259c28689f916b624641df847b88f615b40008077070249e4007835b16e7246c665839517c5246e1cc839317b124664b380771232135c0f2860d0e6d24664b3850d13f2246448d80770d6e1eec2b6842896b3078c0f4937509ad27e64b3800112ea27e435d8a2d8d6e108c921848893f300044ba83770686259c03b89f912121eea4fcc00112ea27e4000897506ee01dc5164aa183ca109426b4a2d891219042c749f98a12120c3604975890e12140f486bb085d25c617a908692cf55c448fc0010a39239e214842b0d761ec60f4848c8dd7079426b460d8b8e4b7a303c4292916171c4b9844517751346214842b0d6e47c2216c4cf09a21adc8fc4089834246d2000c0890a162e9c044850f170601dc0008089085a181c214834312122392303c5c70d6e1aec03b8001011210b4306890916a6242c5d69379087e111422d8b6b12d2511426b860701f20de40cf949b01ae3d041ae840e8c1b143c2858b8312122e9c485836f11ca511422d9378885b1da4044c0010a1e14343758089094a10b45bf8b4f26ee2d9c21f85670c1a2e82216c6eb0dc1022637586e10dd614349bb8b67085a1bac04480010a1a0e84214948b0b8e25942218ba0885b1bac000850f0a1a146c37084e916ce2dfc2b387b108592396214873708e60ddc0f287bb09ad2106a2284288dd7128424f800100ee143c28585090dd62d245a888e511ce1ec421484790fb70ddc3ed46eb8a361284247850b0dd613a45d589ed0de7075c54a46eb89420004247850f0dd61bcc4ec81d715051bce247850f0002128437586f300ee127c22087b10a161424214842d068611e41bb896710821f6e36087bb8cee19ec2a346f38a1e1bca3d8c0770a121adc2e3951c8dd72e1c5b7843f08822ecc306896c8003000428d86eb16d61bac3d883ef07ea0fdc608908d19a11ec6375807724e200043d447ad8f421ea666683f11a351e861f783f519a11da62868b9e8dd71bac3b483bf0e451da6000851a8de7278c0eb8a8c8dd7000428d957083af02140eb41db81f210ba05cc05320c9) (ReplayFast.packedGroup 6 0xc1c903423f847e098414189a704920c7c4e44261850609844fa823f134e099e124875484c3099c14189a70b7a07542d786c504c2053c1478307a94a207a147c5af133226c4104869302aa398c15d9550847f08fc4fa82610506269c144899913e21b142de85af03ba272418f89b104120a3a11fc283047d0b5660c936718e108fe11f899903aa0b541958643029e26c41048323060e1d140aa83088e8b092c126802111e50c266238e511da2554c15d86971dc50c1e0ea8983064627240c58999136208240a78643134e219c43494650ad20554a308e511da20a3415d83071dc61de4aaa87572396278a16ac9f3051227c44cc86c7134e16f419589b104120a3c2d889d9232227ba147c25d0e9e176a11fc23f04cf0a244f8423f861227d44de832b136226641758209051e0b5435687450432099c39c823e851f0cac4d8828f0eab0c8c4e442d5861227d44cc89bd065626c417582d50e8b0a0c4d342d58b7a086416a826686130a244f885af0d8a26f44cc8283134e08642de82670e221fbc2ed426189b209820e9c21903a507563b389f306521d540ea89f105120a141908155134e2724124893101d626c44cc82090612092c126801100320084296853d0b0e025c0a88631054a54fc4e8430993ea272433689a7133226c476882eb137a190c184828d055e5184771852b0a6e18c2184cc4706123b3c3bc875704ca09a410b85b505ce057c9bf42618a3627ba0eac26103aa1d12130c75513ea16bc19489b1050624c44cc891b041227bc8c689d9019609823b3c3290ecd246e22187458e8a27ba3b3c75513ea26c4a2186510c5a266410482f91e064164026820f06420044711852d04a23ff43a3c2591f051d168c689d883ab26644d3875513ea16cc1908329139226c43368249041209743a2874b0e221dcc40f830d06120754146828f04ca09a44de82170d460b8c3468643289e27ca0e9c66d0492074c0ea81d9061a48cc16c426184c21d1c3f885dc8eab46144f74753849602dca3841d3849219b413287550ea61d943ba81d305b10b563b382d4923307cc8de4909893e1642479c5350a7a0a94a3048e9a87e29723edc7db1c9a38bc1f88e4491cb239457e82fd14a5239617b82fb15110ea609a921c86b30ea41ac48638a6e14bc2c5486190c621840154841868238ea1fbc3f707ea38b2149c12105251f6e3ed83f307fe40da3edd01b07f240523d8c6bb29ee0b9a3d6d42503dd0c161f883048f430fcc1ff8f1c8f3743a41fc83f11c511c8e2d885b317691bce4ec8b6709262dba357c5350a5a162a20ec41708391aae29c85310b15195e29d85330b15184e29a852d0b1117d610195188acf47fc9fe941e8ac3057ca1185098c860b9214cc29905c112de2ac856d073a163a19ece031f163c2c12a8e2c860b0d2440583f307de392a14ac6652305014614a8c690ab614246678305067a303c01d905f041e014425b8c38860b34041f98305181d142614a910518d112de154829518d2159c25b8d210aa217d484d87810f161e1c3ad87010fd2050430c82bf194232e417a9368896f0a541648c68867b0a548698c6880ab01542b043058a26145c1ec83db170233c209fc019027d0a5619e830517d212dc30986570a12102c14a823b1971184e02c805b25ca31ea14ac509199e195c6788d1d07ca184c95582a9060a2fa425b829528fa040c9e592bb18720ac49708ca08caf4c6425b4305860a303c68e80430a12095c64793190166045ca0546138a12333c28b8d01070e0e5467193c517d1142614a855d0a120e141829343181d142668082950aba347412d8c0f009e14246718595873a4192284c2951a3a096c60785090a9e16549b08c388c0f0b2c0a7459597d2017494c8cb88a13300c67893051a16145428b931f24a6338c68a841708d62dfa14ac295096f181c647441d87b6533c9d24295852a0cf6607830584b6347214acd210cae0af42b3931919e20cf42fa8553016610742848ca10b2a1d6c0fe82950ac612dc182935b18f5165615e803d0aa61c9410586130b2a0dac63d46138aa60af401e8725041614240f586bd0a6a165463d826d05ca08b22cac237249a2fa2284c0b3057a00f498c8cf1067a17d42a981f721e20c3c68582510496165429a826d18f612dc38f86fb0e4a425410581a5046e184a25bc5150a2e1594671839d06f510760598d210cae0af401e8567263233c42fa8553178e14442848517199e1aac65090f1061e342c1258d1d07ca0d4c13687810f161e1c63d87b30e021cb43f4833f08ae4d2c105861b0c32056c24984b7046a1b0c20e8b828d57195c69082bd007a159c98c8cf10aa634741f283530f021e2c3ad87010e5a4da49a5820b05e232e232bcd2118724c642fa85531a3a096c60780b3009607049d480e517d232e42058033057208ec8b494b91a2a1ca4329929e8c274ea45f4460784ae34722b3c11f023a159a2fac5ef0bda159e65090f11a15116e08f84238bda115a0ebd1930d19074632084848003143c00081d10a16159c211850d1716127c5a5848f09422e444f281d7151d000621193770002146c21140018ace0004332842309da13ac21185670002143428781d10c0e0d5c2848b630bea18a4a9b861301c6116a309c283051246ea303c49f16fd17d629681d10fb64efc22d45678a3a108a246c4eb0a31))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec36285df0fe21fac18f86ab10f120ee1a08345081e0c1e71d88f4829713e40a5883b108a14c4142801720ba13645e385430052071419082a510ca21c442e885710a621bc10485af0cda1b142dd948f060d21165e38531002e21ec43b828520ba21d4440843d1102220c10485af1e3920ee0a587a7909e00a400f80250682005c1a284fb01c238ec430414b89f21e9c8978531002e4174014832d10ee052c43a807f05ee35146ab82bd0d3636823d3c83b0a62005c82e84f9225e1e9c457883d841201fc17b8d568f4f20ec27c84d9178e44bc3d3807f113221d414283211152223c21e86c50b76211435547a78a62005c82e80250a7e20f443a8285038e0c843d388a8907b14c400b905d05ee08246ab483b8a62005c82e84f9004a14fc43b88c9225e222403f8285038e0c8446387a784a216bc6c341cd80fe07d43619326821b066441d828509f2031c0d28025002e03740f984d9178e0d141a3914b039a240407687a7021a1ba433895352302063446e808912411e9e1a08345086e103c47c41cd89f2031c0f984d9178e21240e687a7120620f446f47a7818e07cc36285af235e1e9c46b484991321e9c45741cd868e0d1404484f9063e031c0f988491192230c36285af039921261048ddf1bda0bdc2d7887090770664142883b09f22f1c26c832303e623fc46d8925018e20f6076843d0316456241dc1a509f22f1c0128017050a13d406f84f506820d1441d8e3b11f120ee06384f5107616c4477483b908223ac21e8e4289f32f1c0128017107a2124142884b09f203741a083451082103c41d4845a1fa177a420c345108113e62dd84f709f213b441d884d108a10d487f46ab8b5e491a206c5310a7216320ccc40d0332150c014853f050a0cb419083290d020a943558b752296226c45f8911119a2454175955097d70f94814440d804a005c06e840c97d31b1caa74be7868a0d1c97647a781da10f42dd87a697c303248c04bcf89da06625e3c5d306860d1407f8430977719948ed4199833247d2206c341068a10341a08345100a23ba5d1c5c708512dfe1a1834501d603b45bf4b918a36242a5c5c343068e05640ad8905919a48744824b7f91f641bc45b4b758c860b9417181eb02c6536c3604a438c860b8c2b794609313290c17e898896e73c347ec82b71d492d7e0098011037e068a5acc6c1098e1aca5a7cae3092a26ca3c2c78508952d2e2d2831704a52afea3d944a955317e43184aa18a5a4a5a547c3e51fc129762fc8464945b187c311854693f32aa417d8a5a93eb0fcc01d834e93e70fe46fb49eb886e2a424f2c03f069d276e7f583f11fed272607c80f307a5252655f8948937b13d428c47518aaa1d424b3c49302b6430c238491f8da2162a48dc3a5242d219e250851c8d17110c9244307860e1a2a416c64d28691d9e25f81348e8f3ff43a38e228eab016c11c927e8e9f168c26083d48e8b1604a984711817e169c12746b38bfa1192351c4c12a0d1a4e2fc8633897e11920e6c4dd0399178622290d4897320b4853446d8a5a14f4318421d8eb607e42f7811d0e3e1b2410e9368879b14548e642698bfe0a9a133c5ed023e497a132c27321cd073e18882a6822309b4974836a8217042c0e78110847f178432d41d593f6276c21a89e682bb27bc4cc823f126205744f992ef13a207544c180c704ca038c4ec844104d1099611f893104ca27c40ae89f325de274404181d513060a144d380eb0c661ba4338826684cb08fc49881d51306031c0ae89f303e609944fa86c50b5e1a4c4f7899921aa4bbc4e8426593de0cac4d88999041209948c889d884cb08fc49881d51306031c0ae89f303e6110c2d890d513a245f4252874d0a32136486f415d93de09944f8823f126205740ea8983018e0f3407189d90b62390a1e6c26513e21b1c11f893103aa260c28d919109b213a44fa89ed0b5e5422132c999047e24c40ea898303e6031c0ae89ef050a269c8e386e70f9a03ac19b826513b2038c602851d0a361364134943713d60e9c1d08e3b28ce38c41d889f52aae27b40c684b908da474a134c93113a2027c0418d3484cf08fc49881d51306146c26c84e9079909960ae823f126207544c180c703e627bc28d828526ee13644d389ed22da471a0aec15d04ca27b4aab89ee84cb07544c1818d13de08fc49881d51306031c0f9851b09b206bc11f893102ba46444ec844313e20a144d380eb08822744a1b89eb0c6e266428e848f03aa260c389870f0e2a202438886ed0c66099c13282690d4608e432d415d800208fc49881d51306031c0f989f50d861a4c4f882851332269c19b80eb13de146c26c874513a250dc0ae89eb13c618dc2e0843713b213a44f6818d0cd61acc0d747458a36136411f893103aa260c04184410c66276437484e90ce20f364f6818d2a6905764fa86c30d2627c42e389ef0a3a05741d0842882bb27d4361869313e2171c4f7851b0a2226641428001047e24c40ea8983018e05740c3818b031a27244f684e9079a0f2c26080e3049e0c742ff831f123e26c4a2182f91c4505761d8943713d6171c28d84d90a2208fc49889a701d60cdc0ea8983018e07cc4338869035e1c3c3e686f502ba26f48cb89ed16ea0f2c32586470b06151a349c23f126207544c185af088627bc4ec937721d654244f64309891e1472147c5af04c3) (ReplayFast.packedGroup 6 0x16f48bc85da876b005ca81820c86c70d8c3d187bf08421ab49e942918e961de20c7c2230a4a0a420bcc555072a53020b7c5ef071615942a880350672016c0fc82af05a6213c39a87330e621e5436e87890eba14a4994929b01160d3c9b482910b7e0ed421b80ed02f205bc0c786f688e311cc8cf440d807e15448854347aa5e201c2384345936a16bc4db43438cc21b021a0c1c3016a46ca184c895114e16b445640e9a002037e07480df07260e246d7410d802e19e433e954c81d3037c6d1838d1b4d037e1c88399072e3ffa044c205040619fc18e40178112037c00b84a51215026e77a8ef7082e3be200bc5310a7241ac00b40298aa20d42012cefd1fee095c7be401f882e396a00bc10d004a14fc127801f22962444144802901be00941a08017068a161c04c861901c2412c19e8e07072a238204cd4b31b3d007e044801f002e06ca044c309021a2262014c02901120e14206402980520a24418810d2292005c144801f01120e1404d802910a6452c27594c508762192044c02901be0224977885e811321b4014c0df00524bbc29885390b1a0a2404c40298112037c2a180290a720d0c15280e90c860434a3043438d220d0c2eb840c86871a44184868b10460d0c1a386f5243a12a238bc2890b191bd604c828911a20bc44544691811200a42a18691054e0c24345882301be005c8a58329029a199416746918656043404c868b0d22037c2989149035638e486888a51aee24942d789288d23161c06f468b803e005c04e8099022e037c977883a8133026406f810d11b9026601280890a7e0434129801f002e02641a083430d16223c41a8893110a02041248d7f1afa0e1c7c7468b821a452c8a48025011214fc129801f002e02641a083451aee1864070868b1c762382345c017004a03840428d288c3300941a08017068a102c9fb840e8b270abc30c44f99a52361a26dc76b0e4d107e124830d818e34aa0d5c64305cd0226190887d068e0d140448343021a0c8c18f80e9243a23fc0f8841f05ee04f426d88a1031a0c3442488b9109a0cdc07580c70dea1c3c0d5430d83e2063426e92090e1e2e2c186884311be1bd226dc289115e228445484dd0cd606343628690883f07c41a3834501120d0c90e88ff01be190c18f8323021a14e446488c31162231c46084dd031a056c0cc883705124524a3082e7062607aca2f9552833303ac8d8953481d3233417882ed1111037e0cc80e901be0c8c46d43b3806a21720ccc0e92322066447740e9922a0d1c1a280df11b20224483850b033223bc48580e911ad0c3619b888081d30d1c1a280df11b20224483818d0cd6244c361868b033223bc4348b8b03e203a447d8881066e23d2074c1f117160d0c1a28bc7085622dc0748337061906660cc84f9122906661a3834501be236404489070d160f6448980250682005c36185b303320a240708e3a8333244426d866b0a160d0c1a2810d116e0cdc2de87e5083e164c47d84432916210a06fc0df0e2e16cc38b80df0332242c34589130d8621f45e7890709b60ecc3be834120310ece43e8bcf120e136c33683b323561f3440b9206876721f45e789070a1619b419983db076623ec5e384eb116e24442de85928efb071c420471791de242c3d3819910f9037e06f89148333037c48a819909b22e420ccc19910d10c361a18345068e242c9bb88e7085223fc2da90dc860f143c47a419991022e2c0f8818b246a1dec38b92872a6a23ec3f8884281bf037c0cc8845068e414ca2a8341068a0c1a06fc90b0a36242c8c888f1032219bc06f84f911f213ac475810d11660924a56830c89f3242c8c8918509f1037e26c890b23224614478891306860d14363868b01be16d42dd842911f51a2e4898343068e240a06fc8ef0cde142c19980250682005c1a183450fca1f843e7877d0fde23ec8d58bc7291622dc42180df0fa21a2a478c90b004a0d0400b8345230a464447880e51c75240e31b8639120924067288e71056639fa348c5af0d211e9617b82fd15f9107e3d2877d086a0ecc20f919682131b9c08448ff8a1a142c48b44f986820d1427c484986860d1c0ad8159109123d62e092ca91c750b417047c78f8e0d3246fc0e916fd0c26184890a91bb161c14548d7a31a21f246ac6430ccd231e19b810d116122fe0f386c09137096c70f4899804a14fc127914b1046382408b912e8ec31554a0e46198aa217bc149876110061862441c64305c5220608688b690f70e1c20b89f50f324b7222cc50d0a16116243cc9db1fa521c690d8871200e0fb471448779f5a0acc7fc48758a3a1402438c3e507fe38da411c3410686400443883451b6e0d0c6d888230a6214e42c684eb294e36ea438d14b104621c44498343068a3f8c7ee94cd22922f1c86288e290e3224c298853906860d1411d8f171e22163478d84eb294d21be2a693e290c343041a8485da782023242bc6b50ccd213e2b294a090970e2c718484991aa487448e484589de2f9a3f8c343068a522a3d3c4f72a2113e6a2a8e3a89d70d0c1a28ba2833313ac5f3410d850604320a5c6c70fe10436086819909f2052c3d3832b050a21141948880908b2f1c422832910f521164228849065221d2424c1f500fe1fc2422c6c50652220a3f8c0ed22b91e9e0cc810d02961e9c086819909f213645e3832910f6220c1428881087a)) (q (ReplayFast.packedGroup 6 0x2a5a464c5110a2a199425548c7887a2e0a462c6370d8e41a2460c8c1118a4c646498c6d04b2311a462d34104b622f2461cc9d03820ac461648c198262fd46048257096a2fe245ecc59096a318245dc33301e222e6a1e91c2916f31b4623825917e90b5628a8513260643c4a8782d487bb0f742888b6a916b22d46208c190566308245ad367194a0ac463848b3801e4ae21eec8b307ba0fd41f48cea87bb33d41ee8d049167144c28b8b81262222cc669840117f922ce1fd83fd182504260fa81088b9f1aec2e785cb115b214433348aba91e0af4a44488d9bae0af46f6488b9c9a09547d34887887a2eb2439c04323d1214631386210a850dfe2b48559073a4ac41bf4833857605cc133433f823e0cfa3b5c55107f61a2436783528def101c9e7408981420222299c72529710226044853311590226044832b110d14ce4288089110e14cc19488728a6720cc0fa876b050e03ac0448887066e008c00a81a5018e0374418831f28822232044c0890142081410081ff05f60bb44558883111507fe0508850811307fc0508089050e0c8437b853283ff008c00a80dd0142022410281ff106621cc06388b19bbe388c1598e0e913f0af474048998cea500a44ac6410ccd224676782591ddd1cc612c8f2c8a6708140ff82031ed63b441598f82811314cc143820503fe080c050883301d62264124888d01120c8c190889f115a21cc0c684dd03e6031c8ac45338e6222c405082a90a8a14cc2c386651066224422088a3112a26f431848b185521514299862e915f07cc26f8be0915319c4a9a48a7849252b491a48a580de4e22450c5850afe150a44ec4dd2a11032606490de91333dbc76c82ab1ef1225e07e802a912710f44a1471b8e360da2447cdc3202e0e5481948899ebe35cc1ca8f54910b02c4a36410981da056c04083630211220606881188ae315c4a8f4017802e28b23a2c0170e891eee00b87ba89cb005c272419b802e066a0cac0170329064e00b819290fb005ca96487b802e540a436c0172a6121ae00b91b890d3005ca824865802e553242fc0172935216e00b900890b3005c9bc483d802e48e241cc0172451174600b85d0853b005c14e477d802e47aa2e2c0170b891bd600b90f881cf005c073468b802e41522a3c01720ad00ae00b802a8a87005c2a34309aa5237ba0d9c3a10b19028605081b3091e150c18481170dea147434546f5850e0804101886910be0824a6a821911750c2605081b3091e150c144851d0d161bd2050c543050e00740ff8023002a025c435830901ba0c8405082490efa20e441e885a814307fc100820301423af2184c1ff040235dc43582030612217c11c88559bb6096475e41b390aa150c10281ff0a66080429d82030512162c44186f50366382242ac543040a14cc100853b022e0a242c588830deb0a1c0ff820110d635dc37a821910aa3afa37ac28703fe080c45d88cf10b216bc17b88d31da20c8c12488ca814307fc1018ed1047202822a1c543050e00740ff8203002a0c7c19586f5012e045c0d9828910be382428e868b10da219410c8249119e234c2d78ee08deb0ca4195831f0a860a1c10281ff0a66080429d8d770dea0a242c5888310da086446785af11a521b614381ff0402080c75f8ebd0492219237ac28703fe008c1008203002a037437a830910be092411c8ebc8a87007400a8543012e21aa2a1c543022e21ae0ff8201040635dc12b886b046e08eca6a486b8402080c6bd82351ad5150e10082030a86095c12d8e01046a37c22a1c1ff0406150c10082031e6e09546ff486990aa216417b88ba90ab0bc4175885490cb232c178885a90bf07fc10194e88f2b1e54207485d8a9a21ea429d04716991e9e13887a6839f04c40e7484d8aa24c3214cc15f05312126059920a908f0004617484580023312421c00117bd21060008cfe9077000463c4837800232c241ac00118b920c60008c04905b00046814823800233a2403c00119f51fc60008d068fcb000466d47e1800233f23e8c3491b711f3e21990448f7f531c0ed47a78b4242c23d1c2571b091e5620984f107ad06ce00e801503651df6143824911791de607c87368ed70814100815902b6222c416889c8ebb000464347338002327a398cbf7050d09863628260851f1b141474727840a080444146f78492223237ac83910b601fc184469184723b1a345c205040220b4441886a8a7f398c1568eee850f14fc14388a28a7f22d4142868b0d221bd41438847050e22d429f843d11f91bd614381ff0046080c00a8e0701ba070419488c5040a07fc10486ab9dd63be41568e5c8d230a1c491468b850622d2184c1ff040613e2143c309116a1a2c14392ef0cad1a2e14386198a6614ec2c645f589d20f5a143c53f0a66008c2a08015050e463406e851b09d20f5c2fa9065081d17d601185410a3613a41eb851d0b7f0e9c2074309916a0c2447643599bea377c11b8d2e86130c2429f83588a8708d46a943598a8214cc821802307a600545ed43098a8214fc01183d3050e03dc2fa86b706b252ac08b91a1230a0c242a185b10b6624aa2a1c1ff040235da184c54100460f4c4538897113e0c24a3143598a3a04641ac8e3a8a7f03fc2e985f4830304f403f81808a731b142d7868c8a631c1438486710dda457a294c6c50d5502260d0808889d7173414044218492) (ReplayFast.packedGroup 6 0x8d470d4b7b9bc63c4c12c8ed496c33b7c6f582591e512d6e12b8ef496b3250c21d8a908907120c8f24b4d907a0462375c3951d8110c65518a7b0872250c0ed8a9087970f2c33d86eb08612afe89b840e8977063436284dd240e465425d4a2d8aaa509a4fbc26d0e21276e036806903dd0cfe2f6833e936f0aa4109499b80c6024c030882692570ad49d6477f8efe441c0144929836a07ba468c04511a1249605d81ee924703b42dd91ce924350145a285b316c124761e983d10b46134a401c553056200f4927910b10061cb49ae48a5914a245e48b817b02ea395248bcd5702ee34f2452d4bb1ac5014602888a490e70144439457180a215c21dac05107690d0e0288342922b0144aa0491380a22afa488c05116b11ace02886b28f5b01443d6490b80a247b2483c05120fd1d4e028875284d30144134456180a21582482c05126fd240e028951c91ff0144a3d45fd80a217f247ec0512a6d23ee0288ee691f301448bb48f580a2554a478c051270923be0289394841b014410645ff80a217fa099c05102651df6028877c91db01448ea48e180a243ba13fc05104fd209e02888268fef01443fb48db80a2449237ac0510de92366028908e91af014486648d180a241ca093c051024d20a602888288d83014436041ef80a207ba233c0510bfa119a465ceed05a63b1a464c329041d230683891e6864b18bc1928628874715b41d145238a460eea293c6532159001e29385250776001c1b448b7972a2dea443c2850e3f0c7c12646bd8086045c2afd0b501c1145e29b852f0b1914562b2871e8a271a6c27e4511820a0fcc40d44ff875e15b42c5445f8812470216ac033046e48fa0f6c55111c1054e15f815480a301440a9845e80a3144416a80510a260cac194850083d714dc31741e78066016c11b808c82a7054c0f38cbf09fe313415e851483cf054c0f388b71931079e28b82b1056a0a340a982a903da07ac0f386bd05ca32fc626855f119232d44438c7511822092443c153055220bc5eb93051966232c4438ca891970aa42af88d71183003c82e48878722234228bc1530a2b309416a8051038a4ce20a9c15309ff0aa40aa44b5801e439a0a9c15309fe2324465815311da054c98288c1110e236425a82b70a2a145c478914d186611ac61448d98a2e08e411a8c6117a211ac9e28c549183221c17b89f689ff23b40a9c2a911de236409491e102a512d6630846b2661054e47788d90252221c17c82a905aa014446d8bd10472071416a80510a22144c28084ff02a61a0c1ec802d00a6230425a48db857208ec5f744b598e2314425a9214910f0aa416a8051110e458447748d991b2236c652488791921af40f5888705ca22de2fd82a9259a0b5434d8050910f22dc98285150a2e23b4478914d22e6221c61a8c3318522f34235817b1335221e45b88ed11e245cc9828515056e31946309331110e11ac4cd48f1983a0adc62148b785520b5402888b711de1a6c47a82b7055623c461048f5916e0b5402888ef0d360aa460c82ad189623c62fd92cc91df23bc63882bb183123be15b82b9188122de35e81eb042e0b9c15488ed11b222dc15c8ca524020c3c6928257192d22de47688d905aa01441548c4b0252480492e830f116d23b616a933500a123ae16090c891c30ad48a945f1a0ce1ecc2f848dda1361e043ad811d11b9237e17a82f3253523762f793ad0aa2426c236878705ea4a7a46bc5150a2e235a46dc2b91895236615782ab18e1235e2b6838291a311ac3e1928b24a91ae62aa82b70d71232e63282b71869230e2b7858c91834cc45e8838b18a122f616882a2916b00fc0a1910706991f0e23590a88e3311ac5ad46b9a84e46fc3b044b58bce17b49838c6088db426c01f92da85ab0b543e143dd8ec215548df942685ab11b419583dd096a0b540f681eb03ce117c35c871887bb13641ee84b505aa104c20580b527511c660a7930f116a0bdc65a44b583da07ac0f38719096a493498788b517ca30d40b98cb4916b221c612817b1799221e0ba817717ad1f0e2888a968c0f221c5c144b5896a0b543034719874e4cba35cc4b507ba13642ab86650c5e14f42099345081512d623684d90d721a72236d31b05aa144451785110a261c6222fc51115f10b56288832915f20b5422f846d19f222d415d8cac88db117c16a88b506520f7426c81e71182072406d81a507b24c649a28c030a5a14f482e912708da1f0c25a811f1916095c68747c386520f7426c81e71182072406d93450a5a417422f8c6d18e21a2446b44b5807e1554a13878b0e02050c15e936b04ae3492236ccd71992334c62886890f85117e46b84d903ce23040e4821505aa0ca4288868308da4d1462c8cf504ae2be464293e911850b5646583b1065213640f388c103921ae4288851315f22e9c25a88bd05aa344c468934085ab1454289845f241a0b5245ec8cb076213640f388c103924c1410a88bc91af14441968bb091970ca428888cb15f1234e07685bb0b5e435a45ac32909b2079c46081c90a2622d461988d3042a306446b8c2d096a2bdc1048a9491af4c6460f82571879234e4608c4109b21ae42888c3d11a31a74467c689176122d619483dd09b2079c46081c901b6144428a851321e2543c22f852f20ba22d457c48cd802200840a848c1a4c214440e093030a2623045d348cb8412))) (q (q (ReplayFast.packedGroup 6 0x3cc44046038c0633fa1e5c5cb07953496020922c8683101c1a041ad874a06b2691c4bf080614b41ea80210a5e1192690c2bf061e14bc296948304a106660f981989a3f0bcc9e34d1d866e0c1a5cac6c722e927e63d289f89073516c41c4b8d886e2e544f384931719342e6858a2e981f0f64607479b8f36405c72483f320652a3e68e83f1151d34767f383db1fdd346e81c8fc303da3ad2687cf67205a4094819859d1f4522b668788ac8beb17d42074cb99dba32e478d4d1997c24912662ccc5081d345e0e782ce9a2b0bb45304d13a59e4bcc1494d1185ca516c34546c98d921e041a84d0f9a1e0fbc1fa8fd690d7516c4354d0f9fde3f3c1fd8fec9a1b0f947f248ad9ff63f541f88fec8e8b15ec3a288ac87270e4c7e783891fb5342e26f8bb08913151c2444d0982661aca683c7f7002d34168d4941f0359192632486c09a07012c9544d018b9253c267fc313054133f64ed90e699f7160c2a14cf9819e03540154cf787be369267ac8fd23b533ce33a86c099e3051c0a4802a99df036408c4cdb99b60b9a675c23b27ba0e54674c38f1e09339e6b782351ab133961f88d7699c73b046c9439387260e347e54ce1847608d46b944a78c9a129a62ed23b08c6317266fc8db045931360dd8bf089ab15c4626437597e2216c625437386e60dd426a40c183c60304345463b992a0e0a0cfc4b9095506760cf819d0d0109ae078826a83a72e7c5d88b3716422b2c31d81d299bb26a410c89be97f323845fc4cdb90b638e266cc8fd0c512c3653a8b0d156d335e01f8dca863b0c741984cd58a02104a669c03320e930061ca8c00996714ac29a92e304211ee665982570f71334620290e493eb27d41f99538999f249c7044ccd824e5142664c1290582054225ac20f20b214ac25a4cc78a5614dc3144cc587ae130c2094833806220ca661c3951979330615c87508f0b0fc43c290fa997f360420b8d7e997b155411b93fa99772f5c7584cb99d8e3c442ce8f16996f2fc465ac5470d16193a659c1171aa11ee608b8d6a8da74cdc20b86d28b3b167405584170f724cda658cd8304ae357a656cd5b04ae35fa586c219161932a61c3833c994f16941264ca59fae385412c8f7299473de470d82591fdd32862b3892690ab320c27c823b047221546bb4c9f8a86192c2ff94608897370c11d8f248773105c96e83b90895327678d903304b638fa64dcc991aee08dc12d8df4993334bc6ab8c9784b6367a649c25b1fad324677c8e1b191f096c7f74c8d8cc6080c08689070b4a4dc2645c24b02d21d4a644c30f11b20b3a643cd7b04b2367a642cd6304b634da641cd5319060964a7c4c839bbe095c700489b9fee226c77e4c81801e4692327c56b0c9d2ff6055859d08392f865fe8be105723aca63ec1f5127531ee63d82af05763a1a63dceb3055a3efa61bd33d26a530c661b8c308397072c52a40bb81764f5253fd1ff22e525164a2808114fd31e620984e9262d31de18782a10a7a4dc2174c64b05d125c6361897098eb23bc2c6467d817609420c9c1bb01aa23c40c946798cfa19e44504c718d8e196a636c5510aaa52dc796462b8aae23f43154c6b8b5e46ba634cd851f120e547cd488580962212633c1732a0131960b98eb088cf119c36044bb8b5e12ea631c5552785307660e8d9e987715b4aa248d78d82235c61d488f911e318c6d583931b7d318e1cb8399202531861cb83991f9d317e35a8c5e984330843a94b5f863213145af45f19d2a3fa470d8fe10be23fb20cac0cf03290c5e2d2831698bf16a43254c5d8cfe4ffa62cc40f08260f142804c57a10202cc190824a98ab503c4394169803205a218bc317049931462fe9120989f4fe44f84483890610940f74c4d80a20e02625c9db045523ee46d88fa923b24744024c498d321b02623c6b506260b92622c0690461310e7818ee5056a3952620d059041e00449914c3f81aa064a615cf0118563a72606d059041e003c6064c3d91b608c261dc6790a8519261e686490a8530e66058d4d02ee370a61bcdd51a4e05dc69b4c358bfa30ce0999120986337546974c2f8b664862325c64b0c8e150a4bcc979126513563dd819b09a930b62d186c098570ac47d74c298b4e445c42881b082d300840b44c27a67a50c2612c51b0955308e09381b717f1308618a81ee983f180c3404c1d9fae0e547f74c1985a654ca241c06f0905305e6bd8f79072a3dca609c0b7020130468a78142981f41f471d4c0d8a5608c2605c17b02e63ad2604c1731cf1301e64a914c980b07bc34588fa832708c40c9868b03dd300eaa18250980315341f887850fb92ffe0de81ee97f700d402d8bfa97fb2f8472e4bfb81164f0c36b851f25791b4e369844a97f305a40f74bf791fe03825fac3db25552fce094802a97e3044c0f74aa98aba2aa25f7c931129a04f449c40e781ce1a725f6c7bb17212d3e5a78afc97cf02f40f744cf8f76133a5f2c12d02d12f8615b82bb1e3d2f7e0d582e70ad616225edc31103452f5e2a9803d25112f46329933a911b22347264bcf8bfe0a8a5e6cae315e610e45814b7b96f62f3471982551f212f3612b825b1c092f1e2f292de9723168c1eb44cb899622fa37dc7bb09a9119e3dd8466821b043436045f1823e06a401b85f10df6050a5c5c19b078e03025c0cb81056e0aac7434b819d2a0ac47d54b7f9bf2) (ReplayFast.packedGroup 6 0x4144a09809083a701dc2c381d28bef197c49b41d382ba08240aa8d5703a601fc4b441d3841217dc0aa891706ba215c47a86c10c820a0c0a7832d0642074a354c6cb21523afa2fbc20923ba02846ab807f122e01dc2c2865f0afe17dc14586a90c3e174437a46a992ee55444bd45f7a3ba17dc08980f701e6320ca39831711b117de0a7812702a2035408c40778d52296403b86a9298617dc467894b126a0a244a2493580ee1642467c0770d5217dc4ad46a980ee1aa45a78afd14ca0bf44d946a98bee01dc354893514c91aa603b94948bef01dc35492b50d36458a03bc8cf14b2233c4ce85f700ee233c1ae885705da23d453348cf8bee01dc467835d10ae26cc17888f515b5233e2fb835d10ae01dc43bc8f5160117de71585f68e2f2b5452f82eb05ee26e203bc8cf0da2083c03b87171b363b5442b8877131a020449f828918e91c5e77e86d11b365334104856f0e2e24ba43bc6d1041e3bf45e38ebd10ae3fe443b88f5057a17fc15181291d31233e54b807702aa26b203bca7b15c6274c03b81550412355c03f815504120d7442b8959050623d488d8abb21162c3a38cd09320a21214243857728251aa635488cf256a476a318cd071df901de8ee807714f6177c1048ae28bbf0a244ea8d5680ef477475e855725be145c2c6856f14f6177c4778edd13a615b477a891700ee475c38c8efa80ef15b432f8557187607440b0924b0c62244403b4edd9dba096c12b823706b221247984edd9aae026412d88491a5d3b568ee8ebd152e47744d6caf9041226b275ec5571dfa2f1c46c8d079fee096c12b8e1f10923df249bc6f511fa4b322efc5570b1a15bc6bb45398a72177a354c8cf0d5217de32f8089126e15ec68385570c6217dc10649378aae4b7c28b893711b11aa671588ce8a731aa429c4e2b8cbe0a242ab92df0d82145c49bc6970c61233e467893712b652545324ad98ace08ac9fe822d02ca5512532c6d1041e4514a6649d593a601fc4ac49ad9daa355a4add4c31ff23fdca6186d1041e3bf412d8e1f1c564f2c74c82bd14b124d67158934926f233ca4a893712b61e944d989358f4a0be44a589d5010624d24adca59119e24dca4a894b128b267417d89449297371415c82bb1ac644646a549379c56233e49b88cf1b36055477e835d10ae3fdc4a5828911ea095c12d8f7d1c3e31dc43b8ebc92971b4463a48cf926e055442b869d119e2b644ad8edd129626b4573807f14c93b764978da11b3a367c3448b0492b7215c34e8ad904123c0c6ab8eff1e021a244ad8ed587323be256cca7b10ae1a744ce8943154e020453248cf90ae1a7449b88cf15c6296414489b3010a2c0c8ad8b0494cb36846ce86891b3d233e49b8a9710ae1a740aa82091e063bfc4678f00938315b42c6493794ca270442b81550d3a24dc52c844b15b208ec4978f271e461a245734ad99ac6338412b825b1b0a34dc13692e5001e315a49bc8570d3a29944e0815528de2b6410482f71ac63c9c7918689126e020c4eb4ad990ae0d7447a8ad894bf264c1768a5e95b326741768a6694cb0d7442b8a6514b2199c47a864115aa26cc24882f115b129961ae88570cce23d43208b0114f6267424882ed14c92c0617b8a6985d626fa4e0c85713821a741ae828902aa215c53488f505062b5488d8a59089633841a280851ac529a6144815506ba215ca3788f50506446c53482090d231a446b14a6994d20bb49174a6994d216bc53649c190ae0d74144869d02aa270433388f50506190456a911b160629646bb85af068a124458049c1851205541ae88570d3a23d4141911b152e0bdc1758d77138216bc4e24ebd95c624bc52c4ad595aa26b41788a509d6b04c41524aaba3b22aaa4e1c7a505f2270a213c59f07a6132421381ee9c07216421449019202380c15882bd1ee13a1e88b90709c570a242c84c798826103c2608b908ae315c41c049bd937a4b0a405c3f11e350fde63c840e860b202c18283f6971b110ca4e4979971a25e21fbc3f720320fe47154e23886a110c4b04bc39c4614125cbcbc312f610f45cb4e83894647fa738c43515e53936926840e89d714d489484ea8f434eec3d04571a20615c2724d2e720e1097e066825e9c6f10ac0ed85cb26e5135e0cd84d69c6707043b1455f8086157a072c0e5192a4d52717c1bb03dd26ae57e89ab15fa293417a898c87530ea42554e2d854a46ec4824b2d85e22cb2711c7bb0d81381647289949c07504477149ab85fa26aa700d39d0a7a18ca684c4cb1a1137dea468131826204b40f74df18b3e0f524e1c2eb138529ae3d282ed14d51e8678387a11bc937b64e88adf027a286a6d1c0170a0130b61ae8da28b3f167c6164deba92627ea6f1c85903b5118625f84609bbf2c0caac894e9bb736e454b4dd191ea30f26ddd071112536e617b815c93570bcc4d54d879b0e1c426bfc0411afd36de90b8c0e96470bf41788b22844b017c2b2872f044920e6321883896530bc45944db18a6a14b42c64da590c64b0a6d1c3a503b5361e90b907c99af00ec66b4d7f807200f46e84b7992be2d9421e8b789afb122c24281610d2535ce86093289adf1c442074d538bea104a449caa311262a42695c859085d34a688188da9a4f192c4354d05802644aa4cdc019133514461ca851091bb0ad446e41098876042267fc3a51a091dfe01f877e9103)) (q (ReplayFast.packedGroup 6 0x417c01680130022434c882839300ee11a4a0f80df152e52541d7836f11ae38843228b6b18f20f3246bcb2302b91916a4a83851c4232945b5834d057e104c2078781187618cc3d992551c3a3fcc12c8f7a81bf179482f801121a6156c88280df0b1e0ebc1b78c0f0c8a2afc5b546458512022429e864511ae094206fd05f0022434c882857d0ada23bc659921701be36dc63c8b4292e70c7c931461d863e496a2b3c193072617942b385570c3a3362443c0b5172119d617e86748bbf25e494645678bbe064c2f2839300ee249c1fc85ff050a159c194897a8e331c646a88d691ac230646aa4719846a095c6b545df83260e4c03b8a97124e177c38c941f06520a1418f88870ea6092c29e8161184d177e42a828515b10fe652f82ce828f012c500814701a600aa1dcc359299235dc12d83f91aae3bdc77a810507710e4e03b85df0592064c144808900ee177c31386250726197c3a289730b0e4d0c2bd8289011208342cf87bb06522996280840b01c525ce2c38b4f09f2381c0bd839913a5177e1c98193051201dc33385870c822a7c2ef90d324c20ca40ae8b53145e05dc24890f712e5177e0c985870cce190454f863d06ba215c47a857b00ee0ca42ef897b94020c7c09645df850a397c18f8a648727064c03b85df0592441433385870af6417c320800f07020e4c5a945df832601dc14480890e8a25ec32f86270b0e318453d857b0c42171416185df050a5182630c587169e320c04c934318c1177e32f857b0b0e0a243608b4f190602646458d7729923b741cc85de991708c4a09822d04e630f6717931292f7064c2c386670c822a7c31e835d10ae23d403b832b176225ec7418329063e0a140968a65991621524bdc587153e16042bd897b14ca35dc89b85b316d6297c05c840e92f730f4007897b036e276a54fca7b133a124454f4e8391ea15ec72fc285045938ae2d791569c1f00640d189da9beb08c416bc00f05ad301e10082c10096049c8538c07005504b61678d17054e004c010812d17e20372325c64b05c53696972826d275524d6412893522352b5686982cf06ba215c1948dd100d201b49898bf1062217fc56a47c7863e0a0c92d449d8f8e12726bac6211aea236447785a110a135d62ac82030b4a482c450909e961f0b2442b82bf161d3596a30911a8e6337bc3988ee29a7f485c1454d079a0e359411a8d749a0f08ec11c8ec899c300d401f8d4493c337d48548e1693bb27742d789e098773ebc7b582591c1d2f1e2ab858a973f09d4534828a96eb0ca49d14b4f8b42169446c4b0f96ea451a467ce83119d27560e0804b13aa4202580c5af176d2b6e136831f062e4a14a32904d0d820b7c6104ad591ea2aee09882a694d7068c0284a6985064ff41d74a659906297e0e08a01809630dc0a68113024d26fe0299520922f0c7c125414b80fe07d40a54193922e16440c984ffa20a156c27f467585e626fa0c9c9170326369448b81930aae162c2b6856b10c6249c9c9867511dd26e61aa80d700ad064e0c989ee8e3309b456c4193922e195c3578a970c3a249c5d68bb10b5e064c17e8bae832701dc4dc93db1aee367c2b78ad90e322094a09826d00fe09cc095800f0032320c4b48193029926e64dc88a51402095c0d89112940326e4452825b04ae30c49b8911293ab044c66649b99872489248bc91713dd26b611d8f0a93430c7c4e5497ba67a053400d88390461252e95784630026008400d8d111049245e30e8a9700ee25ec30e8917152e252c6cf898f810a2d4a48bc61d152e01dc48b897b85e2252c61c82cb10ae0d7447a8b20922f18744bd80770596187448b897ba44a252e5d689378b5e2ec248bc3850c3a01dc48b88950ca20aa45d68bb10b5e367c7fe8fd70cce535c31e85ed22463fca48bc61d00ee0e740298895175a2ec45cf85af1fbe11ac7f98329258d187619580768c2f18742908616913b16bc362889c8b9f173c0ed4611850a4ff203bcaf900ee2a5c30882f90f4a27f2308ca970412245c308815c922f1b441078efc9053044c4144611952e082448b8611065a053a308c0770c5a2a5c49b815504123c0c3088bb0922f055448b493780ee2eba177c93713420bbc4c7493785f629aa43ec5af153918c677e86311fee236412d82571c3e3df443bc0b30cf309c4a3941d383a639ca1a2cf791fde095c77c41d384ae3a7203bca9703a601dc43e83450cf229a44d9467985ee24da1a2c1d302aa01dc43e8691040215fc2c385850c86199c43b828b044e09d413682731ba21bd447e8679089638243d18d6327963ad472f94bb1dda0ab41a247a384761e8a43ec57f0b0e0554a668efd10fa209488d941300d209b47be82551c3e38bc49ac283262521f60aa88d510fa09d443b828a90fb18c446c469199c21a4243bc643050624d2393cf511e05074e03b858703a62be230fc2351a7d074e0e982eb05ee26fc0e982f710ee197c03b857f0b0a1c9c4a5861f10fa005c47a85d116ea0c8ca1688f312b3057c0d5494b8e4e01dc2c2815512961adc5ba85fb114217442d0895914020a2c3938d4312b606ac6bb88550b66216c4ee495b93b646924acc15513fe16bc6bb91a51a86276a4a5c0770b0a1c9c2bf85f691e7469400d88f290ef074c42b835d11ea21dc4a2c9b3126f0bc456d4935a34a51844ed85fb1a85074e0e98af8919f) (q (ReplayFast.packedGroup 6 0x53321fcc5590c422d3c4509342825b280409642d580ee0b5456d80e501be0fe45878e0887f301dc16a8adb0ade080407283cd05fe1894313865f10a216342cf8329173e16a433d8a6914c90bfe52f8ad4804b4294869802485ab039432883cd01be01dc32282d520be49842ad82c9057e00b442b888305fe0e1463a42ff98720fe417f8da91a9637146c6876b11b90bfe17f8f551d4653847da42ff855215343b587dd0f161dc418182ff02e639ac1698e8887f31b4411c8da91a9637141fc8d8c8da33d547358f691e760fe62a6910a85ab01dc06f83cd01ca194432282d50d220fe44478c852802096c714839519390fe615487a285ab01dc06f83cd01ca194432290d305aa0e146d886d10e3e370c12b8d8510924d249b8827111b20c3c1fc471f80ee0f3407280df0ca2191486982d50da20e146d88691055200cc447825729721c7c7c487251eaa4d249b8872f00b6098c187821f05a63ed238fc2a921a61a443b087290eda1cac36e8395070a36c412b871f020622247cd92b70f5202cc6818eae8f53434c06c80d1140219e49058c8904a11c7e32882a906520c7c1818c3726e2302216ac69105520b546b18dc31b521dac95542d585520b5478490171eaa153c12b805b297e3e2494c810301664d4c75142d58d220aa438f855525560f643b58f6729820b540818c0b0382038a3b5c3d906562aaa38fcf2510163b1c02d854d006a1a443ee947d0f021e2c081872f0dbe0a2c0468263114a087c16088ca8da3434ca0046458552366c7fb8fd30a9a1b44322889b28a61f743c382c9057e1fa47fc924f1f5919167a58d9b21a653343228efc8da31b441c2838b0b1a15b47ee4645a55652fc1ec83fb02064f3c7fa45679b760a2a27fd41f06f64e342ba82e6875f16bc3b588a5134503961e6859109fe0f341d78559228612dc32b88630d5e037c0728e09193a4544695889b0d22046444940e5879a0ebc2ac94592286164425b83850d5e037c03b82a9009e1914348871f0206076c66887a90ace1dac19490331a1e0f6407247a982260f3406f8f111e2e3c6c9aa841719de265c50088a48e3f037c54f8076875f0f342c8838501be01dc15483af1c122b6c38f86910f471e8c08187a910e2370c7b390170aaa5302438c25b0a9e34dca608dfc8f53358c7848f251bd23b1c2a683ff27f51e8e70482a90516098c194831f222e21c43d192ab202e096c71447a390e2358c7848de91d8e2fec0638a068e3f3bf4a298fd3299a4aaa1d7c3cd0b220e1435780df00ee0aa432283af0206159c38f8a690ed6370c7b3901702f240ca3b5c2571e6a52fc6c2471f820616441c28d631e123c9478d83f10e3e1a44a5a8ec68e3f29a42c8456785064d221d7c07701be0f343228591070a0aa41d785670652038c1ec8b2308971e8c22545678d5e159a1d7c3cd00ee037c32282a91e4a1c7c1e6828b0b22037c03b8f1b075e1a4444987458ba62d0a1d7c3af06524c4c145905104e62e7c60388a502b91c7e14582630d5e41b48a886911d8e358c02d80b31e1200d42c883851e360ebc3d48a85112643ec2b688c10f02162c203872f0aae3c8c1108f270a4a1daa322c6af004a159e18f9370879b21e42b382890112037c03b85870b021d142f28645079a44147048b4f0b4a02e447a8c89059e4d64134464595b638248a382c910ae23d21e6c56700ee0a2404487450b0215ec2c3887901be0aa4322905f24c2003c38f83cd01d20e0432082c90ccd0f363cd8587079a322c63082391966264a1e6c28901121d1429e85810af6161c55f89cd079a30c238fcd9b1fa62b6438f46458f3614f458c8e090d22191243cc56700ee15ec61385670b0e16049a190d30ace01dc14480890e8a16042bd858701be0aa443c8691197203a4a00888f04ae31a429e8b4f226e199c4bd8d1b8c820e0265cc5670b0e29ea48bc285122d32ce6ea8c0b02e6096473c4a6185ea2982613c289050a0ca498990e68acf159c82f800f0726037c2b3910521a61e6c2ad828900ee309c2c7856d11de03a41428cb31916255418f832b081e104c2609102984f037c2b3910521a61e6c9308077070a1c7c6138c61191608e402d82c9057e32e46a88c39a02e30e468d4d5184b23e6c7c4810529a532e67148c312479322e6e18d3704b23612630cf351ece09646fe4c278ace01dc4b9c28512e51c7e86985d71b363fac70f8ff71fa604142a689f48acf037c03b856715b638242b3871f00ed306678d903304ae3e6a591d2ab202e095c7c4471f85120a1419493132349159e03b80df0ace2c8c38f4b199fa642fc58c471f850a550c38f8e08968703fc140487990f22c62591c5672a4601dc06f856705520a2419480e307b22c6434885e5063e2c8c95a93130ada0e0497c858f283e32542ab91f302592c8e0748a7a9633366c77e94cd1fa64aac56cc3951fd52a7e1948147809e0e1404482a927464c4c84080e307b232e4687814704ae153c73c8f351b0a05cc16a497b801e4c4c9dc840b037a01422b3c0df00ee0aa42b38691152d25e61fc85ff0259191655f8a848acf366c77e8f4b299a00cc36883851fee3fac12d94b91c3e1c9439586cb0f1243ec7e984b720763f7499b8fe2879b0a2414283290e22103c88a419385e22c6206fc56720be003c0c980df07270a148d240df8726249c0c985e50ace) (ReplayFast.packedGroup 6 0xca41fc812d0bca146c195857b0b02198c5e18907050a161c86988c11aee327c1e7876b1dba4f62096c0250a360a2409682ff279e388454142ff804a0c7c09685e50a360fe4195867b05520a14144808905fe0b44a0f8299095a31441c2857d0b06327c3a3853d0512111c55f8c82888f0aa430e86f710f229241248a7085ff146c1ec85e5065619ec14282890bae1c64869855b20be134c20782ff002200b465185f5082a2a6c0ae8941153a298c4b884468e330c7c19487a30c9f35bc64142938492305a096c0250bca146c1fc832b0cf60aa414282890bae1c649e7864f05a2507c14c84ad18a20e141d082930259193e194851b06560a249e78e210bca0c7c24782850c9e0934641820716de2dc455e8b130d86347a327c289011214d4296853d2a862f0ca1b864e8e33009419582a90a360fe42f282850512022433d871905a2507c14c84ad18a20e142be85830742327c3b58747a1a60a4e82f926109a60afc0168747194a30ec2a88351227a0a4a3b5c5d7025a35dc1ec82890c3a1bdc2d48edd0b391c6601285e50656146c33d83d9063e0ca414285d70cea434c2ad905f09a6103c008802d02ba0bfc2fa84151946111c60e8c17010a09646974447888e1eac3c1834d19490bfe14480890a6a14f4aa1943705fd19d63d1840f0e22215231fca6714b20bb44ce45038c7e346a1f4d0db07d10d6e1448089021a24120e5c66507f101461c38db2804b00941fc85870cea014203bcd7729921dac1ca807680a30d6c01285e5051202241fc8663021a1b041428ca70b0e140c0aa871709fe232401285e5051202241fc8663021a140c48a858706b61c5c0aa86c1050a329c2c0857b0f7619949e581c70376014495d84a90d6611a40ae8719128202040e547199aee36e40428718919300942f2828901120fe4331810d0a0616042bd86f50661140e1ad80250bca0a2404483f90cc61b042c0857b0f761bd419488c119aa140c1828a8316260bc40ae44ff89fe381a1adc02507f2161c1ad8675a83e12a21adc0250bca0a2404483f90cc604343608285194e19d40aa8c83004a1794144808907f2198c086867502aa0a142c0857b0dea161c6468331038e06ec456805109520cfc54140518cc61b042c385810af60a2404480db01a6102c5f6859f10ca17f4254854700a20d6a33ac285004a0a242f283f90cc61b042c383291182388418b8ca5119219d460e8c17194609641ca8d2e91930a242c080890af6179446483f8919742b43a348c98cc61b043dd86f519a9230619485e50cc60a24044810d0cca434c3d148bb8022417a452c4411285223e6b78e0889ff0cf41ca84f8879f507c04484ff0702325400780e1079e349a03bc3871959009603b84b1004922265ac8a7a867f11a41448d7719c65324318854d0132095c37587dd1d7e1e0436587b321523bd42b693f508e60a5447f8efb1e064d4c19f8e54818307a406048799eee3dcc7688bf51ef121c62d98d3890af032c066893d05fa24b23d4c8e51c0a26bc17c89de88fb507c255405180a223fc0f7891301c2109420543e988fa0fa41fd8d0c88fb3f5c7fd83e31fcd01de1fc847d0956507c03b899d0f522a9203bc07705fa2ca2405c1f312651ea617a8a6685df0bbc4e189aa8f4728044bc476b9d82339a31ec63d15091aa626e8bbe8c8b062c45d447d87f212ac234847d20be00b48698e210b06083c1d085e5070a0a24464935f065625cc32284130e8e32942a8834f0f021b2c2e789e08c8b160c14480890c8a141c62c8648852724ac1498e9688fb0fe41d085e5070a1aa419584ab19ea11f2354c3f90742160c2f283850956336423eca9708d20a1414485d71aee338c09694c9296e0fc423e80990c621f7412b87810d523bd223ec711075e496c62b842908fa0c5400789128e3f52c47eb459d9dea3b4477c8ebf0b3a3bda368c48f07f10fa67ea83e91f991a466d082bd1a8919ee47e92c285df0bbc4d5467592aa2c346b643cf87020f3c03583c10e6d19162be85830512022443487bb0a0118f64f589428c772a3c7eb92211f9d18c67688f31046e35ea313d0510452059c31d868a8c43006c70744db8606136c10545cf8b9e033406589388b9f2884063895c8acf0bcc4dd44d3a4c60c7c85744cf94fa16bc540448191b633f2225c48118650fe628e8024879b25745418a21018e0d62151c13105450ee634d8506875f0c5c36042ff8a86193c2cf42d59db6379c12c8f2084071b0447785d4825b215438883b881cb34240f740df885e03f48d240778cea27f2012c2d5220a03941e680df00ee1564096820115b615bc0128e090b1a0bfc5ba839d0c4a197c93a82c30596233c194894b099e24d4a3082830406112c2b394871339080e452930b1e4504b616a8559220a03941e680df00ee04b470483af10ae31d4072807701be0b54882812d1c120ebc42b82030c420f342bf839d193a0fe471c85cf233606ac039935506520cac1aa8627258e18c420184d3262d18c6a0a84108c4f080c1678c29036249a4208921f0a010fe6145921711250ebe1018d74828f23bc2a1412d81ca051c1ae885705aa441403b8329063e199c47a863d0259051e06f82d5220a1884027855901ca0f3403b82a90c4a18c4165903b26861e341c2839d06520f640a38aa302060fe41d78d0e87f3080c1fc46218d22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x215e3328856917f096c7b0485790c6476a353c6a70ca9164e42b8a8487ab0b4c2c940bd817a0f5445f4abf88c60b3a552ce870ae12a7e63690f495270e9ca914a8f840201c40154a899efe3bfc12b8ffa94d73e7c12b8f1e94d3157405c4a67a8fe4b7a295c6650b210f5626683d483d714ac0f54a658a5a354a530d01d1475284e1c58ea68d572e0435544cf96f638241c4833c849b093429a93f484c3133c13049eba33e0a043a294808d9f154436744dd9656285426e8b26911b095412b888c93c72bac7388b0290af2e4c53d43df87be4a3a09bc1e9026e215a405c1f11015278612b8e0c820f076408349d187e234e24e1ccf71b5526be1b78e029357379472282bd1ba5235e57d814b15e1135e68886b509ad192627288d70c9126562e494dc8467236c119497b8c8603024bcc969086e2e0a13cc279182525de2528666811b1b74004808c92e7278c4f8843d126125c65c3896d087a2eca23fc39b08fd234e36288d285330a649ee410989220422129c5a704a509f62d0827c92c708145f948f781120a2447b421d856a087248ec3d91239231628688c48e370cec38d437584020dd24b0c2011809234e21e88d292ab0e54a6946078c0e25a24a8c7e90c2d1aa63548a3c919f0dc4467494b8cf21b0223ec2e72081067e23e93fd033d030606082e4928739243a2493582ee05ec6a4427d84fa511a496c04b25760542323c5370c8e5182492d52b095505be11c816e91f704c414f46038c0651dc47d40fda0e24ff407e49139a860722488c96b08722582474c1b711c12396009941a81cb11dc23a80e491af180424248cf90ae10ba244d33d258e1222043c033010d232e31090e69193388c4b5843717091c6631b871884ff09fc4ad46a98d522f12460c035007e34f219ac469066922960dc82d681fb10ac21480fd29b9225e239846290e321c45bc48799266279c21e89fa90e32e344b1843512ed1dae3b586c090af03ec44b47a3826209a20dcc1b903dd1dae46d85d48e8f3c1c7a982371b4d1c6636393bd18e11bde518844512711b8669490e68ceb17f4891464593a229dc03f89568c3b342c5b545f5807637922b8d21720a21d1218dd17f23c1094e05f831b04a5113e0b3864d01ca4872223c5a321c9107e51780c712d10f3ea2488e915f90f364528a84879715c400c801b14d50d4e4af80c714490cfe2d9861a861b15b414a4307816e249217fc2571ced0b9e00993c885330a646748d5885330e1c1ca8d5a852704a44824199951229844ca412d95a2092459e407788ea2442012c3871a8d0006012828901120a142f2851b07f200040aa812d0b0e198c1da810d075e0cc40e3885500ed04b6012851b000204b40cc84f7038e057454d8a5515060bec7104199825a0094000851b22124584144819883970bbc641419982ba2a6c52a8941140a0bec09e80c71d3e373ca24919101c504b601280010a364424144812d065a13dc0e3815d0f4a38844ae953d00fe3682096c02500020554a648d770a360a240ae87a519c60fc409693cf079904b6012800102aa35dc0ae87a519c653241f8851b07f2458467083530f061eac3c086cb0bae04b425683850742113c03f8d6d1aae365499b8d97080e326a096c00102ba1e9401283f902aa338ca648d7707e20a1424f9543025a103c1ac871104b218c2096c025093e0a149a4833e800300941fc851b0bca0a14144808906560ca418f81cb0af616042c3866317860ebc000812d0356327c9fa859f05ce103a096c28907f2161c460815d149225045388a0514ee0924040830c80ef13fc53b40018512009419483f90396179428d857b0cc60a141d78587025a0c7c26c8293110606ac15f815727ea532400080771662286c4ab8ab90666062c0cc4293804a146c1fc81cb09421794483857b051202242c087bb065204b418f84d9050a05741788b0b163e2c744a88ab314260ccc285818d02b606620e5c12d004a0c7c194832b07f2146c2f28285051202240e582ff0a0a0a4ca0f8299095a31442be858307422f0c64f863507960c1a17fc1cb0bca0fe417f941f095a15f42c183a1050a0a240448c9f283e0c7c194832b05ce103c2cf83c10c6a0c1e0ae8a9b149225045388a05153a2a4c54686c3066e07d4336818b02b60c1a173c0250a3613a4a0f831f06520a1414480890c3a1bdc2d4842918be19a4173815702ba29244a08a71140a1b8454681f50c890bfe0e5812d0527057453182f51535072e012851b065604b4194828903964f3c0ae82fd16de44e45db885710e1072e2f283f9025a0c7c19482850512235ca0f84ad0afa160c1d081cb21a6134c0ae82fd14662b3c89c896d083e2cea0e5c025050a0a240448c9f0a7a146ca6481cb157e21520e5c31f0512187437b842902ba0bf4567913916762e1c1248cbe825b009418f832906560aa41fc851b0bca0a141448089025a19442bd85810396198c5e183af05fe0f3c2078ca50b3e21942f38c8320be00b45248a710526232a1e7c2ff004a146c1fc812d0bca0a1433183af051215ec2c08587063e434c4608447079e307460b825727b10bfe012851b07f204b425085e5050a198c1d7828901120ca4195857b0b022f0c0e585870ca20c7c15482ff081e32942cf8865193e179c33a905f001e00b41c0815d1946232c04283871b290bfe1448089004a) (ReplayFast.packedGroup 6 0x507c9fe84b8890f1a54312848591de162a0a3c69511fa051a23dc289228a11e604f800088cb3dd45ad8fde854b244c95d82a4889711e426a43c98ab2230a05dd371017607221e3c553057249cc1054379889607ba0d1c31f03450d8e08b88728387070c666435d8512027a175c5ef023a304214bc51b0aae1a6c66c426182b6124490741cb81da41dc1b186e6835b070c500411596961b0204ec29f0542008497b402d805a0e940d682890b2219049f5924d022e072c04e83051c761d3c9d886c0813b09840e5802d022a0e949e281ad06f20274022828929fe155caba85910c82219c6d885170ada045c14193ed0cce4fd49be8b411a2e381c2c98aeb05ee0bac4dd4261839600b41d281ad05121644433924d022e38845b541cb805a0e940d682890b2253fc2ab81cb1129024e0498ef283970a2401683a50b2215b49fa924d022e103c9d88413278a06b41bc809d120e2d7c9be4115805a0a0c67f409399263852016c093249a045c710802c81233d4c4f98f56805b00b4048851d16d5024e048851d005a2dac048802d249a045408b83051c761e6c0498557050646a40e5851d0cbe35f4130842f1c6e15a42e5831d0e220a5a18ed45b05c617ec2a14297822a23842e58569022e2fe43d6802710a220bc2a442618cbe0a2435182038b3e080a0e5c5570512218c32b858b28b234ac2b586a30d81024e141924d0122045c3cd8305005a072c28e8ca101260bba0e8c975124d072e08b924d1c760c14048802d0a3a0d740ed907d03964e9c70341cb85124d540ea82f713c6024e194832b0a0d0246016924d022e0a241d6859127d636c43328663274e025404980910f420c1471d87db0e9e0f4c360921729ee2c4c7038b2907e60fc46ff82351981024e1d68092812b482c4a54093a74e0a246d893eb022e0a0c1278c8281230a241d68db1005a024492693a727d6045c141824f05122ca44e68ab712422d1453a8b470b7a1b1417b85db15ba0ca43f7831f14321dcc91a8b2e81230a241d685910cc619949f5802d249a045408b8091242e10bca45936f065653bc6f884bf2aae12a490e8b2a8123045c01683ad27d60a242c88665274e0244331809318910246144851b0d3a1f3c9058e06805b024414483ad0b224fac016924d022e31e448380938506299a048d24d022e103c0168261262e197423d8117274e024404988752322333a049d3a7005a09840e882970cba11ec144851d0b0a15fc04983c910da368c2c2831c812714740168261052e024c0e88095262e493408a811727160f5c5c8802b11b21584099813122e613ac447864f1bb6133a048c02d04c20a5c32e847b0396147404841d18a82008c1eb40918b0a02440e8812f0d261904144831d8a0216d4624429785120a5a0e5c02d04c20a2443186af07ae0084232802d04c20a24357865723fe4c5c32e847b022e147424284e50ab6140419581ca84c31974130831d078e12fc0e884870f62121218ed24d022e103a130d24d022e103c9d386bf0cba13bc23d8261005a045414483c7078a130c47081ef05061c4482486c110be1ec447a8be5059e0c723d8c2890b22218c32b87b090bf236433d47b1812a32d235fc65d249a045c260840e8cbb493408b841288f70a0c08b8261249a0c8423d91a9274e14747048549190516d61ae945888f7445c207426184c2011408a812708f5133e1ec840f153e1c442678b7b067a0d2c3c087870f661fa42da83dd046a19749b28f6504b637ea32ecdf31e7a096479745b58e622f4416a4297a7d636c41eb4261a49a045408b88d1038a104a016d24d022a045c1448415242e10bca4594a3273246a435d85690b9600b41c283ad012a024c28e886b04c2155ca2c85b5052e23449258975184516d62da8850852f217c28e905d052e00ac2dac0a111450a5e35d851d07b2040c01381330cba0a5c388888f0a932a5c2a4817702b9152623585491cc609647284549846a096c736446b9b9a375c12b8dca869b35fc66b4297852e1524235834d006e00fc70a446b9d7e3d0c7a4846b1e7115267408e551d2e3a447479365227e28b21a6c34d1de63f2c7e88fa908d711ac1588af4869b0d343c087830d961eac99484491fb50a5e70f8fd31d323d2c7ee80371ae60d32130d2172352045421786bb012a21ac049885f075a14742b48289185a195c765865d0056049c167892705de247a016c7b1005a045c9268115085e0a2496f85570a9253bc2c8948b0d76485c8d484150cce1afca0f829704c246442544261a946104c26c842f0b6a522c90b82890e2229e4130815c94f32ca457042618512320c17b8b29150229f41308a7895c32b9c570828f15c90a5e441829725220f640818b291c0e33b419e46bf8f62011408a842f05124b7c2ab94ef0a2e2cec167831f0d7d2cee08a842f0512045c92694ef2916485c595c71116551ec608b924d022a10bc209828925be155ca778517242e4e6404e806311c222943d88d170cf22cae64187171653381c6548b7a8a671cbc2994b27859e0c7c55d48b987f62faa199c33301d622e2591c09f07f12c7e15a93ae963b09b456d90ae963303645004b139c761c4419e4aeb95d610fc5814b0f8166479a3d3c3170f4e1b02586cf1f206e096c72247238e46501a4eec289185e0a244ee4b0b8d12534256cc89917221a7256ac59f1391)) (q (ReplayFast.packedGroup 6 0x353c2ac80dd0472193a129c3871a9e49ac2028dd9020a3aec1c7805d01ba556c12c86d71cfe1b2c3978253079239ba129d329109e4bec20a82d304c60d041298202912b03742c8485f870e353c2ac80dd046e193e4618e6e805f029c017810506d24fc2225c2ab061e0d0206ec0dd1cfe27cc6ec844b21a6399206ec0dd1d4a217c75d83871a9e3acc2258e6521a62c746ec8e6f020a193a225c38701ba3a9475d825b1bb227144e640dd9d7603746ec910504b6399206ec289140639fc02793b90166217c2028eab24160374a078eb3231a19e4106844b1d5210ac20b8a90889723bc1ce84b72a1a112c44a4a039d764414501485f9d760e1c6a78e9f0476399486982391cde217c58e8e7e9407095c73249f384b23aea4f5c559213127361a48000938b095c0888e7e93770e544cfc3871a9d265e48383f892ab0aac73f92f50681252e08b809e90bf09646ec4387870e4e9c7324387a49a3a94759802d070e0f641f983db1bb202b47554387805a217c4a58415249a3a942aa80411d663aa490b838723520d3c6b98e6e929749347528eb312963aec9268ea51d664f14754838712a239bc03292e51cfe09649a38dd892a33a7c0208555069e1e0439782352556213c12d825705520aac1688dd91cfe31dc1a0494b87e23aea056c043015924a61558340924308e47374523929e10ec57941c983ca07221b4d0670d96017420b852306d1247e0f482e518890df68cf874506fa27aa489d1a500011b8614286e091f340646e3838b204d0b8e8a682e28c974bfc000416382c60b8217ad1430d5e192a179c2f3134629b417a8aac85e70bcc5968a0285e70bf417989c4897b064425e4143807e050c88390b891cb2394a4b945100c60184494442b885209f421548d1a81a103a451c2712091223e0f18c2090a30aa495947c3840204c416d8be700551ec6502813d14a9108636285af08411eb62d786c7084319b421047a18b7a16bc0ee429b8536191a373c55b1185162611d8c6282d305a4183411184da0444034806d1841152684d82bb12a21e1a043c6e70a923ccc0438ed70206162416482bf058e3ddc7cc8f6d1cea0b4c95b945d125515262a48f85010e3b5c144856f0ab6230c2c583850ca2498473a858905520b2415f8f99276a3db22c4c08702aa3b5a2a4c087220a3b5a043c5891f0a00b46c08087074e15247ca4087810e3ccc2c48f8505120f222c4c0871e661624368475584760adc63345898b1236047c983950aaa021c799810302263ddc07e823b0eaa05ec0b98f951cea049c3d090a300b2017488e8f8c8f430aa48634755872a0a24081899f21da10d44cb4589810e4d1c7994087805a021a111c557254d021e6c0803300b6040c11b82171f26162404586d70e5e0a247bb80871f32155c3aa858b0ac6088c16882ef055252f47cb4755842e021c7cc8f77046e199428e8f9502f626722c4c289070a0e541cc838f1f0a3e547c685590ada162433280871f311b9e0168d808da300b42dad19b29ca256a2a4c0750da115162c89145000105e615d846c810f3ddc11d81030a221cac36e8f3300b6021c0bd8f9505724adc73a91691f0a05e47c945118aa600cc15c823b04150d063d8834102061eb47db85110b6a3eea288c5111de215246c880330f423cfc11b83410206016c7df87b10f5a3edc8b48fc50732022c36b86cb0ab21d5499b90a90f863ef42348fc10256448c81d854516990d061a086e71f751eb62888ef10f423cfc7df85491b221a8c70983950aaa016c11b87b102f24f0c15483d907de4b547e347558a9236443d88fbf0f423cfc2888ef10096014c7098fb70d470fcc0828cc286831e8479f85491b22016c2888ef1046e00cc7df838f06823edc2ac875501161b5c36593371f7a40ec35147558f620d047db91691f8a15642a48d911f7e0e3c2888ef100661e8479f81051c263ec43aa86d70d964cdc81d8fbc868315246c88fbf071e1e8479f85111de208dc3d883410f5a32f2373c7a11e7e15246c8805b0a223bc411b87b11f7e1b9c7db8555072a0d049e187ada5560414154934d1c2516d62ac839d017115262a487a11e7e144477885b5046a3ec22dac7b1005a0d042888ef10b6a4e943c0872f0d9601147df87a11e7e1fbc7dd933725f63ef413187110f5a3dc23f7c02d074a542a2dac0451f7e0e141c385b486833efc1f783db07e63f1c7de83411c251ec63d887ef1b2221447db86e7873a156437393431c2521b6016885f874a027a428c7a11e7e016c2888ef11d1a3efc2aa839525323ec23f7c7b10a223bc401683a52a16010c351c6a31c251f6e20a92f88f633a347e48fb10a223bc42a787a11e7e3eec02f803d1f7e08d49ae872b0f121ec46c8924d1f6e0e1c87d47b1871e4a623d6c2571f911e863d0826d1ee23f2428882571de111f6414847c8f43144477886e71c263f248d2806d0ade08b428487a10d5e0dac12b8f708f431b9c70991a500d201b41448c3c8dcf144477886a384b63f22288c1550a2244147db45118ab61a8c8698e13274e36447e48fb10a9a144499f8e8c8a2305cc2888fbe8d7f156c4e046a3a74e36448698e131f92016c79f825915b63dc232ec02d2105193e02d89548c8344140004625874e01522dad50b1f7515269268fb68a8300b404f44eb8086503c47c44d58aae19940a392c2899f) (ReplayFast.packedGroup 6 0x2ae421b8abd26ee14748c6851b1592128450584d9031a2b1c13088a90e0910de4d38183128e07cc9778ab90102110428e84a1158e098438486ed0196042a0f9c183128e07cc0fa89a683e707cc4d342f987421cea0f9c68f159e060c4a38707158e2b2c524807f03e64f8438486ed05f22b448c2910f14150be60c189471492073456741f385f207cc565851d0e0e2b1c3478acf0306251c03f896727c20d8438187cd086e2b0439dc3a701be0eb400044378a36060c4a38437082e2af48c8918d09d22b44505919915911c1e45181f28d1f269c56782fd14910be60c1828a83e72b3c55c81f3092a269a0f9cacb159e2ae40c189470a36292426c808303e62abc17c8209048a1cec39f87eb101a1a3c5689191230a038c55e85cf0882386a0f9c51b09b229240c1894706520cac18f8a0b15a22ad40f980c70d8646048d787130e1e1cf43b991c504ae269c17e8244885b27bc2168a2e892700b44dc428d90ce16420c1c02d02ba060c1418aaf14920a3410482f705122b341968ad10b5e0554780428d83060a0c505814f051a030c0c18283155e057409e8a4905ee04647a08209019a03cc55e8e550426083c5328aca851b060c1418aaf02ba282c09e814f14920bdc1048dcf009a3952120c6c52461060e24988a102ba0a0c195832914922b44505831f156a176c55c80850306123c28e8aca83070a2456685af03e21b145248acb0a36219c26c8ac7209e46bc923815b04aa207440b87070e7a1dcc0c18241246e0bc410b828d11062aca2edd2ef1595124e0ae82830bb612542498ab9158e228ea1b8aca8bb70a0c565828305122b342ed85af0b622b448c88abc8bb7146c26c828314920bf41448acd0d8e0cac18f8ad1156a491c40e881f10121fb432d86ad0bb522861418ace913f11ac12c825b1ca10ac6621889f005e0ac41a0489f8566227a0bec38502fa24421f9c8a107e60ffc7b048a19bfe0fc46fc488fa32218b2227c44f0955214e41280008fcf0b1483047cf945e488c5d3477fa0324aac794477b9eb64a622fed121237617f23bbc2b9005d1dd657e8a5511ae2532087c1f5021d1d9649a94868d931f3c144885286b717941ad45cd8ba6173445087ce8d3f1424412468d93b204f457443e3917240ac1f190348857485c388842a81bf171c90b80de8d0f0e142a0468580ea0fe22c6c5590ada0e742c6464784da0c5c0f2848082fb05f45c28445169105f621e817c830b1bdc50d417d88762d52083c1f3030a1c4c38a87070dda041c0be463980a6012c20946178bda047c96c427d8d3e1a3208ac27d0229165e34486168a2b1ca43f4933a811b154c15e808c88c3100c44742d98ade359210ec2010b8a17243238d0083c30abc927406580ca00b48a041a7867201741c586c8828711cc23040a5807e0ce42f7811d07fe14543ff846d02861a1c34287810f0e07c40d3875b0fd224ac58f924f02b2471431c87770ef61dd43b281e10fce0b64052859704391b9625f92e688c3118401086e4812f016404b46cf805a025a30dc385013d00a63678028804b00941ca8a12804b00946a445158a96186c8aa87fe86770cec28a444b9a9a363c6e4877f1b550bfe75882ff1cb900c62258e5d0062357a446c9a5139e275c4c088a7138d0c26480888d0e620c2412c88aa912b033c0da87f78d162fc210cc2f10432090a353c64d0fed1a7e34f86a6911f348c3c68011002638023fec54f0f661ff4447408d807a2f5c848808d0e55223e2d994d088b742440048cd2867f0af42a585ed08b61ecc3fe833e8cdf1ca43f4872b007a0af42f692fd2675008e0118894897b19bc25e41e583ca223a2d0c5a1114522e61f888b890bf007442f447f8ab211fa132c06904c90d361a4834c84f301a413c4881805a2202023c3a5008d109e35d84268c4f080431348f3840230fa2fbc5570bed1d8e479911a8183516c06044898ec6122203bc07718a1233e332867a912b00645c5485f801e233a0c0c2f7030103ee2e38429085e146c07d851d0bfa1f6e6f8847525390c1e183824e8f43014c82d43db87e20fbc1ed902e8c9f1b143d041a38652068a309d4cb05122a8a2c4ca6b206d112e019803d1a910e1e12b8f8281bb4414167402f870e0fe47598ebb005e3a944dd889521f61e04365885f1d5603743ed8e6504b6095c6ec8e7f08960e8475493370b1239bc081906c889700bc7528eb313763aec1c38d4f0fb63994327825b1bb2095c73f80b30cf2212448383f1255603743098e9f08964dc23edceb31d7600bc75289bb112a43ec3c0906710be3aac869892120be3764754800f25ba0e843ed4895805e3a9401a899e90bf3acc06e8895074215b442f94ed1d3e3aec0178ea507e226ec73292ab04ae255244acea91d66225473289219d7600bc75283f10a9a26ec1c38d4f0fba1e2c36f805d006a156c869820f1bb2041412c808b1cfe41ec56d8920912b3aec0178ea507e226ec12b8e7f12a227dc73745899d7600bc75283f113760e1c6a7805d21a639942c48e9e90bf0e1c6a780dd0c9e16342ad8e648dab0e2c97d86d50fb9193e11d8e9e805f0e1c0178253874e0fe2017c3871a9e3acc0178eb707320154732885f132605ec74f402f9d66156406e88950cc600bc4e08ea8805f3a7c327926b07b20e1c6a7855900ba0e3c1298eab005e4d0c6ec464f870e))) (q (q (ReplayFast.packedGroup 6 0x312051c055014e011c0028807001221141b080150a1600d41c587090d961e04332926f105a1534437834f10460fec05a88410d2a12fc4818b5d01f60f4202ac009108a0154421803507161c2436587810145015601387910f3a011c00288070012211400a866500aa49bc4238683105a0cfc3838841080e208a053c3ad014d03160568822814f0e140238005100e17e40048845002a210c01a87090d961e04051882d0a9a21bc1a7882307f602d442084bf0fb5028e1ec834f0a9a20b2004c0090077011c2ae9343002900261c283ab002a013c023855d1086029c831903b0f2220b41ec82b310450016002884500121edc3ce8047002a49d4420855d0a1e40ec416932110450026285850d2aba0484229811b002a011c423804b02a20b1439940058a1e142c286803b0712028c2298451000a0022051c50f0a1a1ed43c786cd0f0e0d941b3851f26ad015600a83ad005a239201dc03b0f021b2c3d9955d00a900ee023850b0a1a00ecaae812108a61144002811b0a42179c1a8838b0fc2028c5e58bd3058a2eea051c847002a010c0e0814c80ab1f841b68015008e1cfc1d69397005a239460d403b8f6a1b3438487e110861ed4366802786da011c9cb883a80130024290886106cd00564168015108e20c402382cd0f99005641880150076142c41683ff004e210436c92c8804f011c2ab8055100e20c400a882d07fe15342fc850f0a160f9c4118693253a12fc013812f08ba2da41e0885909ca150c26a856d0915015641880152aba1e3c3c387ff105900564168845002a0e1402a8830809323bc2c74015814620c40238845108e031400a884103520d541ab8831108206a41aa8049106221040d4850d286e288c200882c809306a4023855d130a1e34024884302ea0e9c3f04355808e1574287850b0a1a0d7c1aa836f145221fc51c8a37077e0dcc268436f8a1a50dc515435f8a16287c9bb8a1c802b0054416835f00ab01543e6435f8a1e0d7c5c18403008e15743b485e306de03e421488e7011217e442c435f8a161434274943717390056023855d108e418c93683570026005402487e11086115440385f908c229749578823135e0d7c246886724dd0d7e2878b6507da20b2062c329034a011c1f587e1018a21041af83a706ad0d7e023925310860f641af87d30d96029c3f28665096d0316023926d018a100c27884fb07362aa427b850f0a1614345c788e717710fae4238831008e142c24783eb10820ff44218455100e11845548823105a50ec27d918507da2dda1fec0470aba143c285850d00924a0c831875909e213ec5c78bb9155225d21f5c3eb249a210a1f5c48f09b21464a6c8846814720c402380a3059721141ce8a6881471f94422804722ce0f64029850b249a210c05387930f221e3c3eb879d0146208c201884105960d7c0d287a10fce201c967873286bf142c27141218be6048422c433f8a1600fc2a683fb29e90ace3ce8c7e814f143c286955e808f0acc42280a7008e27ac41842b3814e1fc4416854b008e20c4285835f106a01041598807067e42e43c090670e0e208c2038794867f0acc40383d907ca208c37282570eb90ace020850b18de1e5c19f87fd108e0acc475873286bf011c8698830814f1fc4416804710622104053884507f630543eb8787145a0bae8698834814f011c4188841105a1fc42ac804f0f1a40ec1ec844d1045011e3f8882d008e210434483fd108a029c423825b239220d2053c25b106a1a241fe8845136e029c411868904b21d7405f85a7035200dc2a582eb25e21cca023c82d0f9a1fc441680470fc20fac1af862510890d7e1af8807008e1f842a580c30a1614341a483ff21361d3c3c08787097e1d9c365875b0fd22e745d3873308e650dc15a892b249e1f945a886a513d90fae3f8882d06be201c1f58846808f152c390884500760ffc85c87870f92096c41a850d092e0e5c1c48843008e1f92390c35f100e143c286846110464b743cf87c904b620d402a8385092f125c329883687d704ac9cd435f87d6211439088230f4e2104201835f0f9b096c41a47a78802314a390c50f25ba1c843cf4799a86e2d9a1f5c03b07d51e5625f8b688d4b1a941b691f687d70ffc3cb436d8a1e14341b640a7814e143c28583eb26a2142c1f595668db31e1c0d486d88e9f20c441188450aa20f9a1fec50b109a0ff43ea43e787ce028c3cc931c8e7f1c24421466f8aa619ba39dc03b0a9a4b5a384c50f0a1a01741c583668e0f0f9463f418f85a60aac0c747038cba14722b3c13f049502461f980908327064c17e85668327064c4ef46ed805a0fe438186ed0506446c71c832905de055433187a710a91c0e376828905060fe408c8f411c72466c079895b035649dc357879506520f4c71d87a88ddb1bb406a80d90512417c194832d1aee16cc17b89dc8b672bbc57685b3160d1bb606780d501b2044c05093df1c5e1a2c1418c4a8d1f155c332858a87c3029c1f083688d031adc3a787368bb7276c370443784c6060a0f9c437159607cc0c18947134e07d45248db9155e0ca418f8a0b156a443c06386e90ce2462a0f9c9a703e6060c4a385db157210ec222844115962b045668abd231a4ddc2e391910a3a12845248db905e22abc559829b063e190c47a83cb0d02167c5d145db8bb607ca21bcacb03e6269c0c1894725de) (ReplayFast.packedGroup 6 0xb6c8d282a904ea0fec1fb815505610fee2b782010bee33d21fbc56f00da08c40af82a9218e01b48d2826d0552446464143ed836e07ba1f5c4a10eb100fe02088c0807b00fc01e93d680a3014481143e7823e1bfa1f0c90700910d5e331835687bf227c2358e6304aa39f21dbc92f2a950c4e360831312090eae6268bf6872b0b049e84383857224a219fce7b1cc2095c75c42538756094a171c72f0eb64b0490842198c4208c2082c7df0e720862056ce95015a3a3c0828dcf03a74934088ca9307f1041674e81d3015a441474740ad9d3a0fc40568d45072a15343ee87810d9604142eb83490222395482f90d30ab60e4400780111b9e06cc12c8e911ce60f84972842b0b423a4c7338d8721520fdc63c8469132e12aa088cd4506920442056c10507e2175c0168687274e0a2c72a93a50f021b2c83382e31b9e010c3f78e91242e02b47499337082e399c1ef826d1ce502b62eb80ad016a101c909851b065a16bc5cb42e3a74e074a082c1051b9e0d248698e550222351410ac043022e3152082c2151a8a0d2408281111ca9041610a8d45020a0e542ad820f059200bc2a889f4842b4e9c74e81d384b63952088c1d30222191c733823705c6085474e4309861e0ac2171ce8f072a3a5210ac2071d1e096c6e7830905c5044603a811100023a7412b86471ce504462ab80751d1e0fe4332886328b21abc32b91431d2a135473386a31d36373c03a83f91d1e085472a8555006a155c33285451d2a0e141d083ef069e3a443c0872f03a601d40888e67000208dc35793b325f50b8e72a8e8f2556095c1718e7286130fc474a42e385620aa4111c30f26e202cc29e81211d6906ce2b681b28323197c2cf800482c7058c199869082c7355c9c78d3c80a30cfc1ca805082b30e8411141578096049c5474137a14e0e0c2ba82e2809f0ca402740978512160c2ac847880ef12ac1fc404f809e0bbc190828500ee18448d4856f19fa12e41fc81bf184901de0278155050a0c84177832d0bca18ac1448089283e01dc0b1920305c2078c04b810121561c0c2b3813f0efa0c2457c410187f20e9c00040978512002404f8b2307ca000203bc321051217fc4828eb50042006c682810107f2000417c83e50011013e2f2857b07320a24044810d0b021b043dd8329076e19a42c3809f16460554332828506da00048b483d128c21c5c1f2815700ee3a14184804f08fd01de591809f0112025ca6282eb10aa013e71781bb038e013c03b8136812f29144c68a57127e293c52681f502b2025a0abcb23013e055c0f493f51d0a10bc17594c9148a263452b893f149e07d404bc191012d0f9628d84f724d90f462f282890112043448a895906b50ede3608285194d0e7e28d84a887330a242c3809f0bca1ad44cb41bd837a035406787f68397056c0fa808103950e5e0f882fb285d019e8f1806684fb21ec48341cb8876072a0ebc6c503ae202413e8655103e1ab4a5241d78d8a1fcc40e81d687234e9c1fc437d81fa13042618480862b41c41be80bf012a445c18a8482871b1594a73437f80c2018c45243798666398415d8f2a86e7294c2d88a5a86df1ec40ae436d845a1d8c64f4367844e20e21b2c3651a6a0e34699436587320e4471843618b8e0dfa1afc55319a50d5e36087bb1be10d5629e8648867f4054801838f1b5901de9ac807718a21acc37d847509950cce15b8776861b0b7c0f742eb8a462b8a165c00f0ab21652162c0a7120a00840908130858702cc90942b391f21dfa102ca61144905962fd82c323b6188c0b286970bf6081446c865f041a1744137c3f9035300b414541658bf60b0c5dd414d8bf60b0c317412f91b6439a095d0311e3a3fbc75890130eaa36fa090c26f049503ee16e85770462006c13440c5851202242e240af822e0fe2053c27128c9029601683f88007000c3f140a38006029204bc0030665019e001871c80ab000c37c40478d2e1b0201dc9631a21009e4ed8230802b2d4c5b5844112d100262578b22800b155c47e85428007000c3f0805507420c34023400380120054421800500060e5c0ba8026802b015403390ab0029000e00187e5108a001400a80470a1a1574027803b070a0e7c421817509321f143c6903b20ce0f644168c7f10450016423800500aa0b2c023405580061f92002c005108e025c00a80470bf2448c02a80890256012c00180af005601ac3f24097802a011c2fc912300aa025c0f180b1104d025e00a80470bf2448c025848f06f2070424440558256012c9638e33036a33e441e816503dd00164238055000a05ec41b40559086025c00187e5074a015204bc02d108501564218003240a019c3f24005802a012c0018005070a0e5c3f29281108500160048041000a201a013c50d26123492002c50d000a1262004c2eb00290016285850d0f8a1f243d9878708a214841a8400380060f640138009002a143c28688450fc220b42a68389000a010c016834b0f021b2c04b8366800720b40028027001221143f083890006208c1db8014800b01540138009000a011c42287e1100e210c2a680030bf21c2441186cb0f021f749cf83fb108e44c44204055804e002402a8ccb07222f6202ac02707160e245f140038a1e14342a683e50e0e000c83383670f02505a013c0470aae028c42180270f221e7402a8009108a0054016882d0e0e)) (q (ReplayFast.packedGroup 6 0xf2c12488a7097a2e141d8948a8bf336e454c436981560da43c043cfa626525a1b7c3cf06de00ba1e6c3cd0512164a2fbc8a715a50ed64058c7c873302241cc83b48beb14841fc4483829e2fbc056401588a22db400a85f316822a0c4ec8db915d20ca418f832b14422ccc5b8872303e210840c1895d0b9e178200ac9d90be62d042fa848312ba005422280eb16d9120e54185f3168217d42a0808505120a0c5b6843916c603e47a08b0f090517d654185f3168202142fa895d005a36622fac5f30206027c5418b41010a36622f9c2e516d517c66cc882f1df10b9654182e51b7227642f8895d05124bbc0c1943716da2dbc2de8b670de61b1ca97871902b6203c391870b230a0e5c51045f195060b946dc89d900fe07d4977851d286e2dbc2478b67030218dc8d18a210e16461440793ef16e10b96574832b15d211445b58b6d0e4627642f8895d25de0a0c0c1943716de0b942de8b670de61c622f8d2ef16da27645418b6f17d21e62228c0eb16d50a6e3228083853602140418930853725040408998818b451488d829b018a23d2115c22b00d21142271cbff24250e1e1c38ffc8587045c16141d18e061af44368b6b005a499c71d81d11b62428427141d1a4ce2dac71d802d03a214f409f84e39a7e0f4a0e8d26709c617c45b58e3b03a216142bf91371c0d07465b59267075a1e6c1828e3b005a1abc09f939d03a20f4a2f8c3ad0721178e6478ef889c700b41bb83a509c5176e882840e853f0a7c48a4531824a1a7a243c00f0032089c435418180fe060409e853088b3155c42b848709850a7e14f845911f517469fe80de8b8b24cc22289fa8a3313a428c45ada25a0fe22d0d2af157d165602286cf11d220aa2bac04526651576398825b13c1153e02286cf1336252a287c8c3299114165538a4b0c9e29ca276c3a12915130e3328cc70d1d11ce49382de868334c44e890d88193137c06443158cba0b7a158c2b106820ae42874021804200440168b4c837f00bc0b98dc8825f0c5490b4115a74e041a075c0eb274e0a140758107a20a0004640905e81d71c0c07591850642146c27681bf0bb6045400040eb8a360fe414280eb2aae0c8c34c810709860002083c621025d03ae1fc80eb050a041c239833124da000428285e512b6233c26282cf01f60832282c00105ae4692239c3f901d60a1433f81a1090249b400041078a0a03ae28d80eb050a191c1448473234a0b5c272815c81d70a14144851b08e60fe400080eb020e2152075c1010a3613a4142828908e613641fc848f01d5041e18b84c281d705745028a77128207cc54a81f10102031c19b80eb031a3264083816d00cd1246109882f096a0002246d0eb152d0e0e8c48bff07fa1efa172c2fd15162a1c52387ad063e29ba157c38305ca1cc4157889087cb2d84246825704b6382a171c11d05a60b8a1f1c21507f10f6e2ad91050a89072e24881ca822b0f9428e40b7816e045219dc3db07c507e60fc833a817b167c05e4523822e42f2011c011004514862c38540824302dc09041598ada056228fc55b228511ee00d885e88b30a2422c406f80de189a17ac65705e90e3e23d8590819f033c4794369871e0da20a3c557028d03960728c348a2b2f3c16e83128a1f0abc15d8e5287f70fec7724341805e0d0415682b0879b0f3453d450da4f2467c00042e591620e0c1728dee876f0edcaa48a508a17238436744d19442053c26842a5a6560a9227ec05d248113c6129926a89cb13e4641817307bd138e69f887089a31a3405644cb9a2a294a261c559097e17941f044c1a13e482a25fc3ad020112e62a9854f206d09062d6824089330aec15c8e62892f3d4c4278ffe891b392c12a8fa485cb0abc6ee42938d6a311c17282c10525122e8b0851a869b15f467d40058bca001201cc34d008200e4713434d8bea3c1a01bc34d006e493481f40379afe378401b8e56891300b47a044859b26367c1f88d9888ff00046c982891b3e366423f8485190e34ba242cd9f0512364c0008d9908fe120e869809888ff27dc37192e51b2e3654989885d1a5d11ce2049313122511ae2ad848488cf190c435445d92f22daa22cc5c90b8e50e222ac6652585114e1428321099d11469fe94f1085d0f061e08e02889b14545eb437f86fe1b3a220c5530572194c928851086f715b423983a124b20dec00d91210a5e180495a860d120d10ee33283a724d60a546638429a32212c21fec56d07f910062ad917087ff00b4899401d801e007400d946916990fde4cb86ae873f053c6f680ac85bf0e4444d8685042a366a092c06d072604941c8806d03c64b941fc802d10e6320a092c65d0ade0ff403681e9073e156c412905f21a644148a186e702ce0b7c8d28011023219944bb921704ea04941fb81e90ade080448384670dea1eec5f68c7909fa21c42f8439f80da4b942b783fd024a0fdc036839f0cca0ffc90b823105b60b3c04c834508ca0e3c1418ddf094a2b7a1ffc06d23490e7e2b7806d21ce15bc1fe812507ee01b41188bc705b60b3c90b82830eea0572092c06d234a15bc118806507f245a4930839f07fa4b940928201242e320c02581ad0056146c05a840b068a21c444a8a00873f01b42b7823102ce01941fc926125ca0ffc2c38c83035a0e7a1ffc4ab0a3606b464143fd87424fd21fdd2cf1df50fde2b7806d0462) (q (ReplayFast.packedGroup 6 0xe9c196808100020a1408380e30c8e320a0bec6650986175c2be88f702b74b140024109850a2522065d4c51b4e3c1c7a98fb300660b4c1558533092d027e33291de80930fe404f80cb021210ec024410987f2027c2f281088197179406581098d36233a065c2891b32199424785570c1213c42a2800105f2146c10b863d116e090c3a18658813f0fe4332886308aa0fe4040c6650aae011e347856b28b2011a024c4130092102c1fc84590bca11fc27d88ce8093434c2ab83f9013219944fb91170a8a04044318324802f0e14024856f01020a2404480172306170c0654081809215bc1448385013e0994040941329222c8a04fc289073102060248289013e0204074d313072502060248385228a15642f295430ade0a2408491910826103c44c89f718920204aa383d70032428411884a701d102062e880df010215c2085c285234a174400c8c78821307bc1918049070a45142ac85e50ab6550c33e81090ba2037c8388571233e193405e4109870a551c594409f809215bc14483850732550c8a28265064e1fd40778e2f0ab2156c1448385013e13fa077c04f0249025e6da87d11385012604b865d00920e14a918000812f0fe40248385051213aa024c28901121794024887b0a42265a024c097070a012434c80ef082649341fc8385085203be1c2838f070a49aa065c289011221ec46c4083851249ac23c4017802e460a040c64d233d0036006808103e5003603e800d145e020c00181091762032c0c5866d01dd0426195808281970c7c59b408180fa003420f8a2f010602040ae83b500060cac5d8889d0b5e2e9c06588d3231e2e0a065c0e30c3a141c7254083801a053c03e815d145e2be409e8ddb0159020603e8968801b00344a0800d065225340018db9065a25bc19481552aa1003603e832915f2057454b82091b7201fc2f8808100fa000c463832900fa0c84145800d242e41c407f85d306e2445c2b08281120a14c2040c07d152e000c03e8b5302ba0ca41968bb100fe111457c8db9233a08248b7407d82ba000c084807d0652020457f896f01062a741048db900fe4bbc5ab82450e821cf438587f304c217745d283eb0e45020e22281ca810301f48c68081000601f40848723002a110c0ae81f50652032c977809f053634e408586e90dde020c496804d0fd61fe42f08d4d1ace295415e853881072b7c53b8db91b3d020603e8329129a000c2d789411b720204977895681030e14041809f1b3d01f6084815d0006056c18f817f03e202044b789530b5e073403e89571646128428d84d909d2193c29483cb03e6207c90b87ed02fa1772040c109010206140e5d2ef16ad0616040817f02b60c7c063818525de2cc20c2c00302fe05740f885af0d8a43ac8d7408182ba05fc0f88109000602040c280c70b5e234c2f08a8c830b0e140ae8b8903962e942508b228103000c222838502ba05fc0ad831f0212020459e891903e62c8c250812e810302040f88184839b00542e78240830b111444e80c70b5e178408586e90ce229c454a88af26ee00520bfc15b063e04240ae8003127228d450b81f50d8a4bbc50d8185102a07cc5028b23124612840978a2682b705fc0ad92ef1435056e0ae815b17de02040bf86f7070a283c502809f1b7236620bfc00302ba04240ad817f17de07d409e8a55018e16bc2f092ef15bd05fe51a813d15fd056e0a78109015a056c57f8db91539056e0a780ad02b6283c6dc8a0482b7053c0ad817e80fb01f4252851882ff2534001889d0b5e2bdc9bb817e82b705740a780ad021236e4176815a82ff038c2e78dd682b705740f880031282298c3218331051622740638a9511a642dc2e98a8c8213464400a91850656053c00185cf0b62038c6eb8bef0886390a077d10112d1003655286068007003400183b080fb129443a952480070cac5da807d17662a64001896b13e207345d08bad1212147203ecbad001a28c4001896b25de2d544f88b23051612840638ba1021204bc5c2400d975a46340068a9906522bec1048003051625ac00a80cb0e46549c3a686ef0e921cf400a800312d627c46dc807f047a042c10b88c9128646245d6400da30a2eb2001c00d00061bb454c4003801a00b41468bad0a36147400180f907063d02001c00d175a46145da9189175219ac25e92ef176650dc5d086370d8614742478183066e2e142e08002801b0034518828d002a060c2fc8afb06562ed4391825e801b2eb4300848f13e228c40f884bd051a00540c18337121a243c28d849f25de13645d08bb302b60e5c57d8a99019a0a448d1817f00fa01e409d831f167209240c5918100ce1c4c38780ef0f821dcc006846f235a1ef4185845685231c14338918105210e5e25e92ef1766146c26c828d002a27c41cb87050ce250a2300c51d175912f630084bd16aa0a344f88a99010a1c8c2a08d9e8c0318042fc8afa8c0312f45da828d002a060c3918a990dda28c412fc25f05230c7c59c425f849248d4148825e89db053c62780ac897b0cb419583b195322bec0a784bc851b0a348c88bac851b27c40c18bb5175a46349bb851b0a3a28c45d481f10cd60634146849f094a2e845d9815b0c6e1b0c68e8b850912101c276428d975a463454c8601063e0a341d8460195f6122c25ecc4f1b7202b21d8cbb5175a4634518851b09b24ddc5d481831672) (ReplayFast.packedGroup 6 0x44344d581351c7e4d2c08e8e110f9619bc71e846308d2126a110d1051c4d04d60238e27026a18946f241359c8a073471382070aa604d471e9169074e374c4d58bd70e4a1ca43d987e90c2d04d67138e45040e07348b483a7249a54846e989ab1a6a004c5eb87250e521cbc3f482df08c604d43028475061608f41108df90ac615a490882d1216e0a9a185ce2722d2081c72281cd1ba62f5c4d58729249a34d43b686511c3605cc18142df874e548400792591c621d6c8b48dd30aa638442f7892b1c86204c1688e4108c238d42cc81f9104a37e2078c559074e130483289070022300a02ac33701e252a43ab80548597385c20b8e18852b0a546ca42b58b8a274a14bc4ab08e50a5620b8d968457485c1154291846a35e2143caab06560dca140c11901e63d04274840f1aa631e49c583f684e307341a4807519d64fca137c349000a43ca130c0051c89097e2d78002849b00d41a842498e761f746974245a6761ac4211416982d2025207fc005153d01ae07f824500d603e488e40ffa23e03fc3089169000103fe122806b051603fc88e424587fa0fb2121c9bf006509062bb8264847b15648a242218ab2163a0fac1f50065072e0e584b683eb49348b483f8839b00cc8828033249a07340198559050a094c28741cd8066493401981cd0ab24694007907907f1073601991052991032e145824f26920082057d543049d00ce0fa8f8700660734783901304b6389c43b8849120e032c05793628197032c7d981cd1e0e00cc7e78651000a40544018ea0819707340fa8f87000a00cc32390131e0e096c713887701963f3c7a98235202a0ae43288553061e088c93482c1201a113475040cb909223d2019c005202a032c019900f1f9e07d47c381cd1e0e0ae4329823515fa2b6c7a940338cba00ca065c0331536001480a8fcf0ca619748074033839a001480a80330a6a15b42b7874701963f3a019c033000207d43238f86806707d47c381cd0b1614b46d287470b1614b411e82631b4e07d47c38da51ea6016c0e68f07000a40547e780330a22403c392872f04421494220423da02607d47c381cd1e0e4d2412d8e268067369c7e780330b21032e7a98da7039a3c1c28887250e5e404c0fa8f871ffe032c97d8263158500ce0e68f07000a4054288872b0dba1c943978033070a0e8454d8fff11be125a0fad013039a095c78341cd847a054c7d981f502063f3c9af9015039a3d4c169892b0ebe1b7495b93a71b4d07360a990d303ea07341ff8e390a3e14248a3423da4c23a820fad0d31c4e0734145905f02aa4e9c008831f202609647c3827104a2482c1fb41cda1a6404c71382591f0e2c749d3864081470ad405141cb873a0b2c2818666833309343a941918a7e3c020c2c2b705563a2a0bfc6471a81056e167831f24d10536a6f8726828f053c1b7410982b6224a082c01900221b3a04fc63b016a3882030cfef1df20d1412d80b31c350016030817f0cae0014030804707f20744016813f02fe155c2c5856d0ad6164412986af28b2195c0a3809f081501860bf80470bca06440828289030a0fe409f8109009e484c47e89bd01120d3403083c5262a104a084c04707220a2404485e511fa06141a6819107f20414031c0610b4e08546414061851204fc205840f2156018c03084e2820b072c0c8814d1c76179447e82890112155c0c2804707f20e94701817f0722073428e810503260662082ca8513b20a2403a8c91162a257c5b281050211073602381cb0322053471d818507f20e940bf91ff039a07d416f851d251907d6144813f122e1ea20e6c0470722072c0a685e511fa0a240448557030a0fe41d28e0302fe14740e6414d830a011c1fc857d029a0a148d3414d808e0e4414480890bca23f40c2834d0b4e167c0e583f9074a05fc2ab814d19060bbc1958628829b07d40a682e083eb19340f4851d085e073670485df1c0d072e02383f90512157a0c8c253030b0a240238b2282ff011c2fa817f0309062e4ec84cb05ee0bc456b4185808e09ba0bfc04702b205fc32f84870316061402381d107f1062e02390ab07f10616129857f081e098c143865f0aae06442cf8275063905fe2ab810729fe485c0e8924d008e0294682813f0cbe085463c8413081e23642cf8d7d04ee33145fc41598a820fe2083c04707f102064c289cb13fe229c4d440058aae331c96280050b15011e21d81590742020402386650aae05fc22c868f098615ac2058413016a041a0bfc1590cca179433d8081011215f40028673008e05fc3539191095505fe32e8001050a337a0adc87905fa2f020acc65d0cca155c2a241078112027c434820c813f5164357828b242e33cc1eb40818512056402386650aae02041d384590d1e51643578413081615ac0ed80d107ae33cc6634081851214aa023c047052a19942b4853b2a8614dc26a851b177a011e023817f013e0204289409f808e05fc1dc4081808e11642be810701121994279815a808f011c261857d008e041c044866502b5011e083808101120e9c02383050afa038c197809f000905fe332851b08b2179414b4107820e0a2422c851a82fb31946df41078512011c1d683a1074e19942ab914328b21abc22c81db060a439404b833b21a23b0424693552021011e0be8665008e0cac3d4404782fa19942ab81070512011a083c17d075a))))) (q (q (q (ReplayFast.packedGroup 6 0xa242ac88c3008e0d240e6810304163d8c02d84b919a5082e081855308b5081e01681031a923974734802f00b60d7a0bed1050512017404b8559005a1d941d38207268605f40324207874e15640b981eda68600b49c14193865a03644ee417d9cba096c758416582ca1aaa095c02d02f9025e1a4825304850186154934d1a31017602e80cb05123fbc2d78061220a025c01980050b2249840aa8ff10ca202b4154915680c300b41fc8289068a018433c920b120e164204bc02d0512441435f93f280bb00b46cc8253006600d41fc83a11fb6017400290f31fde0e147f88caf0196040c2d785ab0b620d3ca3e87810d9604ac04b926102aa3d1c05682a903f24ca485491570bd616ec462412b83260d1204bc289163a434c0d48064810b0a241c28591002a07b414480850a36219c04b843f0005025e01690d3070a0a2428b80cb022606b461985b1025502160f680850ade0a0c8d293e719f90216042828903da434c01683f9008e06aca6483fd27e65064a4c8286810b00b41fc81ed21a60e1414485170c86516c21f83cd0866044c4fd8085012e081c5878a4301321bb49699469285a46945be8d76840f0a242e69217017a0ff45f841ed805a38e436881aa83cf00b40f383f903da45a46a441ed9b32079c8828d5f056e4e0c08b81ed0f8e29420f6c25303cf00b40f68d5f050636fc01980cb0b62081c85781e683db00b46cc8dbf0066032c2d892ab055207b2103c2a92556357c16482c7057e36646e08d4911ba362a0f6c20725564e0c08b82ab0446362a0f3cdbf1b06045c12c804d0071078644a847c822f32c46df40cb81960a2454c81171c0e064e32381e0822f032c1448a99022e5324323856f068a1bb414190e7051a51a2065c28301960a2454c81cd0692134c8698065005a0e440a9905f02323d043318a43002206a40bd8ad521c627641788b1682f7198c144840f18f2080a065c28915320284141817b063e0ca401686af0b220fe406583a102ea532470391a5223615bc08994690c424ddca5185d5089d05d61448591050600b41fc83a101421abc0658863039a0d242ad90d302ea0afc2358de3004204640d482f518f22724871819282f70a241418a99005a0014357815510c653240bd91a512b61bb44fc882b1a860ac44da41e1805a53220d4d4fb1fdd05ee030824f0689050e08b83ce827f0c8414f413585620d0c5504101809e0ca44178289050a0c8409f82150496320a04fc3d90512027c9db8e2081d31b2404640af9e3a40dc8708cba811b02340748135050a02bc0808e06826b03a409a812282030c5c000810107f217942ac83e082470004080952281d3048c04682890c8e0d1402780e8826b08540574123811a191c70340af8512186c04680390286178c057924d00660a148d48521011a00e409a865305722a6c091823507e5050e057924d00660a148d4808d00720c5409a82b90246438c3888e06826b00140468b0c82474aac11a8122815f4934019800521e614840468285051200e478e8f1f0e761e1c3f482591db204d478d83ad214202ba09acef90512194c0f08eeb061e159a091c8bf1d890456521911a811b0a1408a403984c205d46f281ed026a34d4304808d02ea37942aa834900721cac39487890fd24e841268a2d1c7e0e141c583d921c60c14718814307fa15b411081230ca2550c9b981ee807302340ba8de50aaa0d2401c820b046e05ec70341359c36197471f865302ea3794032852115362dfc14291a880cb00147228065011a05d46f28555069200e409a81a91a6a099c70d81f504761444718872b27fa1b746fc81e7070a164432884da84cf001472281751bca07b615c8e1a835306a4032c005011a05d46f281ed1c7e099c718838900ca374c692878b0e5a39145eb8b7f04da381a032c1ed07f207b41338e3104c6019471f81751bca37e45bf808d071205d46f292fb0e6a1e24692426783da21b41fc41ed83da194416682671a6a02340ba8de50aaa386c0238e450572144439487e906f60882133d11f1ba6386c02381751bca0adc0468555069200e409a8e4504ce0e8c71e42cd9c6205d46f28135011a011c7228e1b03ea197469a41f5871613f20f6c1ed074216420f6c1751bca04d47188591070a011c1d68e451a6a01749208e1a82eb4e9c69a80051c8a05d471e808d24c2374c2ad813504220e44107800f24b238c41c581ed057e38420bace1b24c2374c15d808d0aa204d4419913b0ca20e1416f4135826a07d41668e3f1c36194c0bb81751c890b36166926103e90b7e200884a859b374c32e8d3502e6386a022c04506fd07d604681351bca15541a480391c360bf417d820b0e561e240fa8e3f1a4a0e143288591047b03ac25841f5892a34920bdc6471bf104d60bd81350cba38fa0bdc1351a6a05ec6f28e1b047602342aa8e3f008e391415c85110e521fa40fa8e110442225c718838b19810886722933b1c7907d60238e450a221ca43f4808d0aaa07820bdcd351c3605cc9308dd282eb0b346e9413584c2023470d817702f6374c69a81751bca0ae40328b7f026905d670d817b1a6a05dc2ba8dd2826b1a1c3a8408d9c4e04d471f81f51ba602340ba924d1a6902361108de5026a38fc0fa8dd3000a39140e68e27047a194492684b71a6a0d94046423d83ea374c0028e45039a08846f28bd70e56) (ReplayFast.packedGroup 6 0xcac58040cd8ca2164406583850d5e02a493b83a119c653242a880cd0206060c6bb826307e200541a588810f061eac22484151aa64d2428d8631080e095c2ce40cd8ca216441c280cb24ee338c0548551299203341ec834b0f021b2c00183a11aee46340ae80f500fe46442d7896e81eb1b1c6ca8d6d265242a421e881903e224e2066c59119ca0b92065c2fd02b902a600280a91b420a446b440a99ea2053204bcc2b030a0642048d41f035612ba047c08f031202a4033408f8b320ef41dd818d0832019a045c75b023a24ac2f7821b03f901ee0028017865603ac19685e5050a0c8c1448089002e09f403d819f223501ee144808904fa12fc258401782aa179400b80650d060a241fc924d020a34141258905190601bc704833d0ca6459403783df0562455a037c7310aba222a032c285051201bc989807b269e01940718409122501ee032828900de038c277840909ea0b9c98985830b0e148c03d83a110a612ac1448089243a059c35383a90d662654174407b80de148c1fc406f838e01960328289065a038a032c06f000a1a744a583f911322a4c00080650c22037a037c289011221a4002869c80d74c2c17e86a880cb102c443841280c307dc0fd825c80a30e6c90b4041a1a600b408c805100820094195832d0426083c04b852d139238940c584d080a301040168283065601341079059096a38e4297801311c50106869802d004a0a2408c83f9220a055415f8329063e010428d828100a238944e48ad50cc61aba02fce2100a100c60188fd680a3146c016828905020052020c02d220a04640798f4105060144020405d8512141454c405198f20a240bd846a808300b408c80f51e8238e4141802505124d540ea8205234a0b8402082f100a2033404882390681014658d8b091622229c55840419c420052018c02d0206367c9fd8f4e804b00c401980ff0082014402f81ad00ba00941c5807b203d017e3688040804b01042b78265005a0fe40238051006200cc0b28555025603fc012810300c2428c02c80cf140101769fe80f7045e012c0ab806f11fd0146020802d004a045a020c03100660594020812b01fe00b41fc805d01960a240288d7103ce0e1403d8dbd035a38e40458dc105721d84392872b0e5e1d6c3c485910a2e19440d580651b5e017c0c783951b15019614481ad00ca01ac0be408b805a041a03dc12b0919014609580ff00a206b428d8a9680a3059402e8031005a064c04583f9008e014428887250eb61cbc14483850b22194428b816f00660e2c047807b008204ac07f80cb1c7206ac0c783951f71063e0c785ef05a60f1c40a821e832700c4019812b02ca00b41fc80ff00d60a245008065029e0aa43b0872b0f1205f6a718a2c82df00c4019808b0716059409580ff005a0fe402e8f59008e01ac7b18a0105720fcc1ee408b806200cc0b2812b005a0fe402e808b008e33047b1408b806200cc0b28555008204ac07f802d07f2023c02e80cb020632f402d94c101160aa417685b10dae053c397806b109e40820b2c025005a357c09583f9006200cc08180471e3e15441418165234a4ff402c829925490596012802d07f2011c78f80310066357c01a8c5b025601740818ec500b605941bd82991e1e022c2b2816f0dae3bac365833508c50596012802d1abe3b1402d803100660fe40238f1f0aa204ac07f805d0512040c78c92a5070a0a6428b859107fa19440d583d5072a3baa095c025005a53240b2805d0dda0b5c07fc025011e017407f812b02e607b2095c02500ba00b472e823b1a9103fe07f83d9005a0fe40128031006601740958e5d008e2f841ee412b804a023c018803300ba00b40b986b91abd03fe012808f00ba0a240be812b15560cac07f837282fb00b4141802500ba1bb4a648175803a4692012d05f001e00940b2c2832349009601683f9008e0a242ad81b324c200c4019805d020605946a4802f1cd20094a57855104724a920b2c02d07f2011c02e808f02e6370486980310066436446e81531b15025e016832b26be4164026820f00223d0420788992a35023e0b2808f012e00c4016828907f205d44ee94190ab606ca0bac097006205d41418165012e032c4ff89a9084226840aa4175805a0a2428d90d30501023e018803304de0594016808f07f2017437680970062417c86981550022004c141831f1e8222340ba802d1e820a0c8cd828902f6128c97789d90a0e17f448e4165812e0cac0aa408f806200cc08181e7011e1b7c3c5824c81ff05945f04097806200cc02e802d020600141fc81ff012e044c030817d0dda064c6df8f1d206e03fc0fa8cd3204201642b683a1032a0e020bec005012e0184018802d050605f4a6480ff27fa469402c801d07b207340f6c02d2992045e3238116839b00c4019810304e2206a0bec2830196262c4c6832b1346205418f8990812f05f41448065005a466c71c83f9006200cc02e80cb02060cb43768f4111e2268c88e80ff270216bc04b941921d905f61448065005a466c018828312b653244bf80cd133a2764140851a812f303c7034031805a0fe40be8559012e0d240e6805d005a0a2408183a7008e230c882803117c2081c0f68d5f1d8a4adc36b86db05c61bf477593431c722f7c105815b2165082e9568f1883db0d240e68047074e0a242ac88c3220a2f8410381ed074e)) (q (ReplayFast.packedGroup 6 0x7407a86ed019603f407c82890b22122404080b528d21a04a6d8dd081cf032c14480e70b2103d600c82890b22032c012859301cf00b49b680fd01f20a0c7a0840700d5032e07c801d005a0fe414485910cc6145c30c80470032009405b8593019612240738b270c7d039e016828326da0a2454c8035003220a4195831f0a0902de00e802d07f20a242c88663006a1bb405b8d07267a06b404a8854816f007401680b701ab035411c823b1c9d035630f8d3c816f00b46bb80a9003a0a242c88651004a02dc67383f104be152205bc019004a05cc37589d2803b0a242c88651006a00b41fc804700320094020828301aa15a47ce8a67082a03e47a08b0f1512026403981ad038e02b407a801d079a439c37580e7143e02dc4e940f5805a0fe41448591050603545338f4101f22c3c0208035151206b4056804700e602642b49421082a3e7432885170032035c20380fd2916119c1fe937d039e345c1588a5901cf00b401e80250206338c6bb86eb1c561e1206ac2890b2200b4141804107f2198c01a83af01aa1de40ed8f4107fa4df405e84071511035601683f9051216443318283075e010400c80251bd602144c78098816f0aa409e934d015900d601a8019152d028601691a511960efc00e4085816e29ea01ac0f50226434c26c802d07f2011c0128289006a164430c85170cc602040548d7707ea1a2405082a9269a0ac409882a30626032c7ce936f010a2d1a050d0d3005a136404080a91aee1a2401283f507f20a242c886631b62186405088010f5e1f6406a80e701a2032c04a952321a600b40548d770d1200941fa84e10966034401290d3005a35dc1fa84d90032040c20583d7082a1d1422486eb01321ee44a28cdd06560bc426e40e7804a0fd400a40d5834a139a040c11305120202050c2890b22194408990d309b200b40508081819e0f2404040cf8ade044c01680cf19de035403683aa814302a42cb8d7681030a242c8843700d501ce1c38f0280d700b41fc8663051204544ad91a527fa0c4400e86210816528c2668202806b03d4869825301ee044c050801501b2039c03584d904a603d486980f7002a102c068802d07f20e84023803526de076c56c403585060a2435784d904a6102c068886301020f5c25980d701b2028401683f9008e434c54f8385022600949a490490132041c19882a900e6080c26684c717e2256c42d8d7719c61e8c01a4073805a434c14486af26920264259886307f2011c1298a9f07420e140128cb517e2066c264807322360b74168811d296200d601a8116823b3fcc6898fae822f52c487d87810f0e1ecc3f483fb04ae3e0c5858f7a820f42dc0d08cb68103036401683f90742044c00c94a30f9d01ae26c825301ea434c07b801508160364050802d07f20e8408980470032039c04094a303b64dbc035408185121abc06884d9005a0fe402383d715b2006414180d90512045c0d08081020e047417e89e6823b2b1459a84211731041e5cd82fd13d1020600c808105fa041c5e241178142434c0168bf112b6216c0548d770d120bca073c4d904a6102c01683f90742011c00c82890cc615fc2c280e70b3e150c3e7867729460a0c1014107947a17dc59f40ff805a0fe41d094a3242e076c46586bb0622344207bc4d9004a00b41fa83ef115a26b46d540f5891a0104010c02d0142466c71c8289050600844ad8855060e2d2c33c83f681e712a41fc40cd8a12311c1888480816f184c01240a58512145c0d98de280bf3bcc15e8fd88033010402f802d0b6a044c05288811632001405b80d901ae464400c805f042e0a2428d828326ee051c1988ed306ea0c6407e83110d5e1dac158863515fa03343d2815c819b0a2427681f315ee2bc457f86c70cd609aa05bc0d700be080416781310056276c9bb81a2814b017c016851b0506071c0ba40198a36017c100802d014a099408c8283045a439c67e8643037a51842b08019003a4ddc5ed40a58ade017e02f80a5016d032e0168cda816f0a2454c81830b7a146c26c80b7002a46449bb8a9d051e2a5205bc289153200942d8843f14ee0a2454c92ef1536060c4cc86c705f616f428d8a5509b20cac18f8a9d03ba29c202fc51d016e45a428d81ad00bd02de05280ad0196060c1448003004a00b405b851b17ba3d0426c8a9d151a193c21c843514e229dc541831f25de223a018c02d183a00c2065c0ad0512000c0528025005a0fe405b851b1e8204645468439086a29dc54184a5232213dc64181470362048205bc0c313320a24001851b22f6136450287b103e20cac18f8a9d14e21b1463540a5804a00b400280cb25de146c05b845f0226070c06680a50552058c8bd86eb073d03366dc80a5851200b405280cb25de145c05b8113000a146c0e18663014235dc06682cf06560c7c3918cdb1575033614480030b6216bc00a919115fd02de01680cb014a198c08c94e5016e2152065c289005a02940028025020616443579277070a0e8454f8d770196338c1f880cd1e8204641ac824901e61e0c6a987ab1392112412d809a819b009401682891aee029493b80cb19c60fc406680d900290336144802d014a16440128d7724ee032c67183f1000a2a7c1c280a9140202b44f28003002a1e1c8c887e902ba4ddc0668bab146650ac99d84bb176d032e01682891aee000c6dc80cb15fa) (ReplayFast.packedGroup 6 0x641e0413b800e50e2099c01906ad04ae0038972824b00641aa411d803209f208cc01906d9045e00382ea8013001c0044113800e0a6a086c0070b9d041e00c8cf08207001ca3c40ff800e0a9207cc007101503de003845c81eb006426b40e7803225ea071c00712e10386003827881b3001c1bb40d7800e21e2068c00705cd033e0038352819b001c45940cb800e2222061c007116d02de0039312815700645e140a5800e377a050c0071a09026e0038606812b0064086408f800e4ee2044c0190f75021e00392ba810b00644324081800e503a035c0190d15019e00380e080c3001c071405d800e0a2a02cc00712610156003883e8083001c4a6403f800e253a015c019005500f60038938806b001c4a04031800e25ba017c00712d900b600389648053001c4af4025800e25a2010c0071279007e003893a803b001c4be4019800e0222005c7cf0a020f92003c041005a0fe400e83a1006a0064003948b085612240058a89035a101c0e380ad0a0e0cac216400b805a0fe400e83a1000e076c35b8489291603e41298035008e0a2400583d901b2101c34e801f1a0e2a64666837910fa0aca00fc01d005a0fe41d0848901ae0364a4580b503b615a490b80f901022582005c02d07f2006400584ab0512002c431801d005a0fe41d080070912076ca4580b51a061efc35d8047003e527c90e816128660bba00fc477084d002e00e802d07f20e84003848903b6522c05a8d030ad2172c90b80f9006a011c00c84a30b0a002c9ce8133289a16841bc81151a0e2962005c02d07f2007425183a1000e12240ed948b016a340c3df85690d6e485c215804704a62a7c1c280350512002c19f869d18ba4e4439180a11b8e1dec794400b803a00b41fc83a1000e1224a4580b51a061efc90b804700320a240e3837d0a0e0cac2f9815d000616c40df8d7709322962003c007005a0fe4023801d04a62a7c1d0838500320094144810300164d541ec840f05061c445bd833d279a13e2005c021000f002c0148b19007a00c4100800b005200b408983f9003a011c00f82cf026201ac02c89db000e061c188801902ba060c0b681711706015459b401f807a00c40058029005a0fe4023801905120a0c1ba81e3003e218c3d289b31a860ac200fc283234a006c88d8289022a0334716400787b200b41fc8047003a094c54f83a1070a00d40128103005e017401f823b000e398472b8e631cb23004203801e807f34f46a6825702fd001e1ec8025005a040c11d8e611cae398c72c8407007e43ec40d85af1cb61e043c382fd082e1b2c83387e9000e185202ec02d07f2011c00e8253153e0e1408182f70412058c40d8e56807b00c4100800b0052035c016811319de0f641fc8047003a094c54f83850032040c503828300ba469488d8059007a078452c833302c64f0c72b4031801600a4016811319de0f6400c8031140e017458c802d07f200741d08253070a011c00c8103005e00f452c833302c6126472b8ec328f900f61418035003200f202ec2830032267401a813d14b200f6195831f00b900c6005802901a2035c1ec802d07f200741d08253070a00d41448d07015235dc20381ad01aa0aec01886af05064d240ae8025005a040c17e817319ce1ee46568549046a16bc3698d5c806300641448467051a2be40ae85af06560bc45924029806a00b400c8025051207549aa82f70dda0a0c4f19469065646942838d0680170064012828900164d54018864700160094144801926aa00f4018812517e2221405681d5006a2a2406793df040a51a45af94db0b5200a201ec02d05124394223946b07ed00c6012802d1aee00741298ce307e217ca005c15d01a200b40898cef07f2011c00e8253153e00d400c800b0ca2198c2518ccd015a00c409e813b15f20cac167809508c62a240398501096609147f995131df500c6016811319de0064517400b81ae00b40898cef07b20fe4023801d04a62a7c1d08385004a0a24357803d1da606b401880ad00c20264232800b1de63bdc76883690695002e01683f9003a0e842328253070a00940058fd71fce2ff47c0400b805a0fe40238073057a00741d0846504a60e1401294b129d6095c45a808700161072030c01926e20c240d88a10807b00741298385006a00b40818d9d1dfe2a247ea8cbd06d63d32018c02d022633bc14488630d5e195c06880d707b2030c1fc801d0742011c00c8ed3035a02b409e8029006213bc2558af91792151c68b8bf0805304ec09e802d003a094c01e81f101860fe40238a9f07420e1401a848f004a040c092836b17e202640398465030e05ac0d787130e2a20243a58061296200a43c2841b082e32ac03340619fae3f9c0308f810156069a014c5af0bb252c401491570bd2196a018c031010a00c4016801d04a600f40f883f9008e2a7c1d08385006a009414481031532338c3c2834b01360a543c0823702d6419c639808f1e89021600c8936806300b41fc8047003a094c54f8d770061020607f822a80d72204249802a803b010400e802d07f20a242c886630c3200d400c8025020601ac1e485590b1a3e748b480a5086203546f582831a0e05cc1d7845f09f101ae00e802d07f20a242c886631b62006401280811bd6021436482f70dda02dc5e6856f05060cac18f826502320b6403583750ed6131460f408181ce))) (q (q (ReplayFast.packedGroup 6 0xc195918508860104017805905f60532019c3ad0066005c1d280290a3a485c03b40338a9e01d4019834901220114209409f99060adc1ef409b84c6005a04cc51b00ed025690b8016800f03b48db8b9480030004003409380020422006c0010019000e0008002812300040e8408f80022a62046c0010e45022e000812a810b000428f408380020f2203ec00101c501ee00080d680ef000404d405f80021aba02ec00104f5013e00085908077000451d401d80022c0a00dc001003900660008a40802f0174000c01700020a142c3805f01d6094c00c840f0e2212ac49383911c11004e19984991e59000600080eb02d90006009835d07f2011c142801b000244148b4803b063e0b3c02785e507f2000404680eb00be03c421788550195013e18f801703d206ac2f282690bfe04ec055808480770d741fc801b000202348b491050cc6011c009807b01d6005c02f85e5012a0cc41e8803b174610bc20181c880370d7414283f90cc604548d2801b06b60a148d285810af60ca418f80c501121882009c5210c2200041b09105000200142c0804f00f6072c1fe8663017206ac04a8331059e17fc00982a6809f017c190854106520a141fc81250332013c641403b81ba0ac408b40138026548200bc01700be023401d845104a6389201dc017010603f407580e8802f00ec45d803b002e44141e985350a5a0844325800f050a439a00bc0170a82171c01d910507f20004008811c807701dc02f83f9007601f405f907d1b0e445c388801724da15b400080570a1a027c14e90a680fb0fe401d8047011a017c27c8c8300de0f7c27282bb00fa005c07583cd10aa08ec06f926d08e213fc19e8a9f22760b5203ec0eb01ee023203bc08d00be150400b907d0a420eb40028e0900de320c0758653018500462b7905f0ab60044099405f80be04042914065875a147202fc05f00ca03ac1fc85870b0215ec023803b0cc617941f0809521a60224091826500ee074c1678c1f0b461cdc07488d1016e03ba03bc0950b020a1408c405f80be434c03280eb0652070403b8453027e18b41588af880bf02dc14291a50245010e07089db061a08ca019c08b00fa012438f8033000a024c2a78043011e0b0c05687ef0202017c215918d06520292045d3a7009101f692680498092364c045807d009204446c9408ba20a355a03ecc971a5d01266cf804900fa434c4ea809880fb01249308c9880930d2403e8049015a364c5ea808b1a5e024412380a31b120afc690820e8117434c024c0990c8e326404c8d57109221dc05983f9090a02b46c9854d067200046b68049120e36840b1909b07ba1e0404586af25e23622048cd2f04b235ea03ec0491b4100260ac807d001203a42e380af012207a41fe842e815f002403e815a801300240ac804700fa036402e81d10b22145c6d88643090e02bc32383c90dce536c1398d19132e158409e80f3059e055c2d98dbe81e714544768329033a018402b8366815f01f402e85910c86121c00481d104c6145c06c8159008e0b44a0f80911106495c0af8153285a532455580af1ec24084112872480fb03ac03e8590801300243268167214e507c094810b058209fc0508311099d00260b880eb001205c4075852101e505c60b8807d095a05620b8c591095205be00288d482db12c40ac415b850a1744074410f8d8e125408787fb102208fa087c6f10e1a043c0ec920e827b01ec00641258922017208ec54107b502ae29680aa81f71aec07d41198ade0462051c54b0145046e42882b082171adc14940ef80f61b82055c53d0279028613a8514813f4144115406386662dcc15d8e568053001432e809f249a00cc9d394f300c602340e883d901560f7411a805d01de042c34380290a4e05dc2f385ed0a8202847568e69074a29fc890410b9ec609b42c44029811a018c926803303a20f6405583dd274e027c11a805d01de28b43c5877129e61a1c3298527060217b4168802922e62bf40ad8f5c81df3d7c1368c1881574934019809f274e53cc031808d03a20f6478f8e5d1e3605dc0bc86870ca6046c08f90ad093a3c642f392a2813f19749d385e307c6386a031c2a9105e3462014c08d0019006600c83a7075a00041d085830afa397c5e4864d015500662c18587002e094c1fc839101420e9408085e5000a47fc092801900520bbc0a3943280530fe40808105275203ac1c8808d013e018c5108b650052320c063907d0595005e17c85c708f6005c03d83f904a642ac0b680ee802f094c2e3847b0b0e0be42c183f9074a2e8c00290ab020203ac050810b124e1e6c00b91110be5042e4ba81250c6503be20985f281570224106403b8076161c32e9169050a000407591a5095605c494a403b8cba45a4000823d0cc602ac500804b0ade06d4077802711fe276c01d40ab847a1604331865d22d200042b780ab081e167c042811d0216241a08ecd010b92087416d86a1252a439a055c16f047a077c2c086630cba45a4000856f043a247c08e80ab01de06e20b7d16902de104c00a41718ade0b048538825282631141f682d682df011c00b816d860a0f6471080eb009e141a0b5cecf04b237720b2d18500c100c60188be9174905862f388bc800f001c15a4109800e04220abc007076d01f6003807c801b001c006414d800e120a0a3c0070b59006600c834c827b) (ReplayFast.packedGroup 6 0x3e40008003175e00943638a9700fe4214a0f8b208017016c19483210016310405382c5003a0cb400785a5026a002c19483210242445c00981c5024e474440284110029003e19083290016310412888cd058a007400082b1017644242518661110605a2005c32902aa016c1d6800506520074009800110aa320c03782bb07be071424683e480135454000c05b0082000400485bf00120104000926d1c760052004c3f90a82019402080010012176c323800900820004641800b001e009c70486530045009e1d6932d081d003e004804100020fe401b840e8017002c00b827504e6003c07283f8801f051402080090002103a005c0750082191c00583df1906003c15480270056010c181876f0eda44343948039020a40f201cc141023e011a015c0410c8e002c1ef800f055200241ec802b05aa047c08283f9000a00dc272806f08da0cf201bc3a70105009e0208647001600e401582d5006e009a015c6470082320c00480010476393427c40278082191c00583df001e0aa40048001023e00ac3c58701004e0502015c01704ea0104323800b07be003c18f800907b2012c1148005005601bc09880fb11da426c36081a3067a1564044404b802e09d4005800f063e1e8c002802a80730104323800b07be320c00782a90072010c181876f0eda1ca41f3804785aa52e47d082551c8d010e02080090002009e013840e8073002c0208036804f002c3238041028a1392007c01d0016191c0208027181a320c1ef82ad0576003c037860304e637da013c155003a002c323804119060f7c15682bb001e01bc2fd82db1a8601d40f74023800a01ba007c09f02d6025a005c00b0c8e0104000800f0046009c66480e71049009e00480410002010a011c00b0012010400086470046010c66480c10482242a007c00f00d2242a011c00b181a008c6228231001e242a011c00b0c8e15cc0f5802680170b04163864700120104000832b065200e4853801704ea09cc11386750016008c07a804380a6103a01cc3290ade37d2004c0390dc6000400440398002010c004c00901fa03da004c0410002381c01c910526be49840d480171c76002463d801d0652033a021c26d08560c5c0f2805d00860eba020c00521a6000400b864714be010413a8273005603ec360813104d20b6c47681bb11fe011c03081030815011e5af808080570b3c158801c80232624504400984e60afc09880a0800300040068084800300049a38009002e09cc13a8001016a00444fb804b01a202dc002882502c6007416788ed05ba068c26686c08013011c4fb800100120d1400b84070a3600ac1fc404b80260fe2023c3f9002e000400484070a3600444fb815d02e60bfc015c0770226003449240138652004a000c9f71c0e004401584e5002e000490b808a800327dc0048011005613947038047002e000402b827300e241443e18137214e0e8409740018806146c03d80510001011e1fc802b93ee320c00883df002e381c32e8e090a3a05dc2a0891b00f500460088009078601d401583ed00da012a015c00900220f0c0238a5f00ea049c1df814f063e0cac310802b00a64442025c1c5024e041c31c8150808f012c02383a10a39012e004801107860efc0238579084a147409393f50916068c0f74047812a0046008800913ee297c2098e07038a01dc006933d00be354a013ca5f190600740138129055d004600489f70806101404c8e0680130014004801704ea0e4400880848013002405a806700960334030808729b6011a013c0271905002602689f7190615bc00b826504ea049c0048027803a14541574009802e09d44fb856f04ca02441fc8329063e018c0278009120e009c266821880c70e84703842f01ee129499e805f07a501364fb8c8300de0f7c15d801d059e15bc00b8265063e09d4098826901f602f447640478652007428a82b08027011c026801d14be018c0098a5f003a0cb4026806300d6000c196918d126d01ae046801280c72a4c0e38a5f0082007402682b10376018c04380ff002a425c29e83e880c7034c06d8041065a013400e8a5f056202b4031806b1c5e01cc03ac273002d01ce00e8a5f009a0ac4020832d015a018c006941f231a0a5a031c003003a0a8404e88fb00e60af42ff8ed11e0209dc2d7812c808301041908a008083010418f804c80b70034027404180820c84031804700b5018e1d6814280b70104549831f003a005c19083230236034415880a10e8a2a7c131806107b202dc0b1807500b635dc76080a90412426c88e82bb1da23afc3c08ef50b361cbc0fc81610719016e54f805b0e3e01cc15e8ebf0daa4474232405b82e60ccc03182bb1d9a016c36a83b31e2a0e1497c407582c602b4199806301aa393c36a911d1cb10106020819701624ea41fc404186c60fe201fc4430d8a137c06487f91042461a00ec01d00ea000a00ec9b1003a003457e804115be000c08782fd14a90076020801d001a2bf4a1b8af50146000a00ec0af003a2964055816f1289007632e801d00ea02cc582803f0b5e36fa059c13d015f296405587a5136502ae0558049007f00fc4d9807f14b102ae01980ab063602b2055c01d00ea04e401440a58066012203ac075001a2bf203ac04115f201d40ae8af501472fa452a4075888a50dc56f4045a32205940068015230a01140868038808b)) (q (ReplayFast.packedGroup 3 0x60ae800d005e003454d8017075a123c063818100fe0074024831f0012000488290d324c20afc1648d3121ee34b42068d3a80030eb4006800100fa5322002c00f000a002c1d68049140a260c03f803c800b0034022800b0022001450282fd1305001600083ad070a2a6c00c8021130e16bc03f8d77074e00140a992610895003e00589850016007c01d8007146e281c1d6807f17d228f4052800b0076281c00082f1027a285451f88830b5e054c6bb40078016128c24f8007130a00ec00f8a3d01362834503814b2a5628a2003c49f094603e40078059018e27f40018059002e54ac03d800713cd003e24f84a3091e) (q (ReplayFast.packedGroup 2 0xe32880050006001c2554003802e001c247800102ba07c400480030b5e002c01a80c7007e22744698a8d152a463c00a400b8b5e1b0c1c282fd03ae0294307860b00fe01e40168055068e1c642dd85b70b721c6a004c15d00020114005808f00360bf4004400b82ba0004022800700622a72004c07f0149) (ReplayFast.packedGroup 1 0x3805b00020fe4019800d000a024c0148003028d001e02d80010a3900161d280948007000c0a481b70a160fe2001c59507f1000600180010009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31445 : (runProg 6 (evenMask 217) (s31445,get4 s31445 0) p31445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,Z7736,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,Z6071,Z1944,Z1944⟩,⟨(R u113 Z2955 113),(R Z6934 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z159,Z4180,Z159,Z159⟩,⟨(R Z1181 u95 95),(R Z5276 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2231,Z6311,Z2231,Z2231⟩,⟨Z3175,(R Z7095 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z349,Z4640,Z349,Z349⟩,⟨(R Z1417 u32 32),Z5576,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2397 u106 106),(R Z6640 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3420,(R (R Z7236 u92 92) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z589,(R Z4911 u76 76),Z589,Z589⟩,⟨Z1815,(R (R Z5818 u42 42) u106 106),Z1815,Z1815⟩,⟨(R u116 Z2684 116),Z6785,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3632,(R (R Z7432 u92 92) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R (R Z7780 u104 104) u118 118),(R u65 Z28 65)⟩,⟨Z940,(R (R Z5158 u42 42) u106 106),Z940,Z940⟩,⟨Z2002,Z6120,Z2002,Z2002⟩,⟨Z2995,(R (R Z6980 u92 92) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4236 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1283,(R (R Z5303 u48 48) u84 84),Z1283,Z1283⟩,⟨Z2274,Z6436,Z2274,Z2274⟩,⟨(R u63 Z3233 63),(R Z7130 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4700,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R (R Z5634 u42 42) u48 48) u106 106),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2511 49),Z6700,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R Z7281 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4935 u76 76) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u116 Z1852 116),(R (R Z5840 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2739 113),(R Z6828 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,(R Z7477 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4022 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z993 u24 24) u52 52),Z5190,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z2043,Z6168,Z2043,Z2043⟩,⟨(R u127 Z3050 127),(R Z7018 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,Z4400,Z244,Z244⟩,⟨(R u94 Z1320 94),(R (R Z5481 u42 42) u106 106),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2329,Z6535,Z2329,Z2329⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7178,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4777 u42 42) u84 84) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5754 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6733,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3514,(R Z7333 u92 92),Z3514,Z3514⟩⟩,⟨⟨(R u94 Z714 94),(R Z4988 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1900,(R Z5869 u48 48),Z1900,Z1900⟩,⟨(R u63 Z2826 63),(R Z6868 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,Z7622,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4086 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5238 u84 84),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R Z2131 u106 106),Z6212,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3100,Z7049,Z3100,Z3100⟩⟩,⟨⟨(R Z296 u86 86),Z4556,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5546,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R Z2369 u42 42) u48 48),Z6587,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨Z3363,(R Z7200 u118 118),Z3363,Z3363⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4876 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,Z5787,Z1765,Z1765⟩,⟨(R u113 Z2577 113),Z6758,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3561,(R (R Z7381 u104 104) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z741 15),(R Z5028 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1928,Z6007,Z1928,Z1928⟩,⟨(R (R Z2884 u24 24) u52 52),Z6907,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3765,(R (R Z7660 u92 92) u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,Z7744,(R u1 Z9 1)⟩,⟨(R u22 Z875 22),(R Z5072 u84 84),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨Z2965,Z6941,Z2965,Z2965⟩⟩,⟨⟨Z163,(R Z4200 u84 84),Z163,Z163⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5283 u84 84),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2238,Z6327,Z2238,Z2238⟩,⟨Z3194,Z7102,Z3194,Z3194⟩⟩,⟨⟨Z375,(R (R (R Z4658 u42 42) u48 48) u106 106),Z375,Z375⟩,⟨(R Z1469 u30 30),Z5589,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,Z6655,Z2401,Z2401⟩,⟨Z3436,Z7252,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z620 15),(R Z4920 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1820,(R (R Z5822 u42 42) u106 106),Z1820,Z1820⟩,⟨(R u116 Z2694 116),(R Z6806 u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3639,Z7448,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R Z7799 u104 104),(R u65 Z32 65)⟩,⟨Z961,(R Z5168 u48 48),Z961,Z961⟩,⟨(R Z2024 u104 104),Z6136,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3012 u106 106),Z6996,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4244 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1288,(R Z5310 u84 84),Z1288,Z1288⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6460 u92 92),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3238 63),Z7144,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4720 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R Z5648 u48 48),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u49 Z2524 49),Z6714,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R Z7288 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z689,(R (R Z4962 u48 48) u76 76),Z689,Z689⟩,⟨Z1859,(R (R Z5844 u42 42) u106 106),Z1859,Z1859⟩,⟨(R Z2750 u118 118),Z6843,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3689,(R Z7568 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4036 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2052 u48 48),Z6183,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u127 Z3061 127),(R Z7029 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z262,Z4420,Z262,Z262⟩,⟨(R u94 Z1332 94),(R (R Z5489 u42 42) u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2339,Z6548,Z2339,Z2339⟩,⟨Z3317,Z7184,Z3317,Z3317⟩⟩,⟨⟨Z502,(R Z4809 u48 48),Z502,Z502⟩,⟨Z1712,(R (R Z5761 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2541,(R Z6741 u104 104),Z2541,Z2541⟩,⟨Z3530,(R Z7337 u92 92),Z3530,Z3530⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4995 u42 42) u76 76) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1907,Z5955,Z1907,Z1907⟩,⟨(R u127 Z2841 127),(R Z6883 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3729,(R Z7632 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4096 u42 42) u76 76) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R Z5244 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z6220,Z2189,Z2189⟩,⟨Z3124,(R Z7061 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z300,(R Z4574 u48 48),Z300,Z300⟩,⟨(R Z1393 u95 95),(R (R Z5552 u42 42) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2376,(R Z6603 u104 104),Z2376,Z2376⟩,⟨Z3393,Z7218,Z3393,Z3393⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4885 u42 42) u48 48) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1788,(R (R Z5797 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6763,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3578,Z7391,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z751 79),(R Z5035 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,Z6016,Z1932,Z1932⟩,⟨(R u49 Z2914 49),Z6912,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3791,(R (R Z7667 u92 92) u104 104),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R Z7750 u104 104),(R u65 Z20 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5111 u48 48),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6095 u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2978,(R Z6964 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z167,(R Z4214 u84 84),Z167,Z167⟩,⟨Z1257,(R (R Z5288 u48 48) u84 84),Z1257,Z1257⟩,⟨Z2251,(R Z6343 u118 118),Z2251,Z2251⟩,⟨(R Z3201 u30 30),(R Z7109 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4664 u42 42) u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u94 Z1479 94),Z5617,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6671,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3452,Z7260,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4925 u76 76) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1827,Z5830,Z1827,Z1827⟩,⟨(R u116 (R Z2698 u84 84) 116),Z6817,(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩,⟨Z3645,(R Z7459 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3976 u76 76),(R (R Z7821 u104 104) u118 118),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R Z5175 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,Z6147,Z2029,Z2029⟩,⟨(R Z3016 u106 106),(R Z7002 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z225 65),Z4316,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1296,Z5434,Z1296,Z1296⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6467 u92 92) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3244 63),(R (R Z7156 u104 104) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5665 u42 42) u106 106),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2528 113),Z6721,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R Z7295 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4972 u42 42) u76 76) u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1871,(R (R (R Z5849 u42 42) u48 48) u106 106),Z1871,Z1871⟩,⟨(R u22 Z2769 22),Z6851,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3696,(R Z7577 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4054 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u86 86),(R Z5225 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2104 u42 42),Z6196,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,Z7038,Z3071,Z3071⟩⟩,⟨⟨Z277,Z4460,Z277,Z277⟩,⟨Z1341,(R (R Z5493 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2343,(R Z6563 u118 118),Z2343,Z2343⟩,⟨Z3326,(R Z7190 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4831 u42 42) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1736 u42 42),(R (R Z5769 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2549 49),Z6748,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R Z7342 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5014 u42 42) u76 76) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1919,Z5964,Z1919,Z1919⟩,⟨(R u127 Z2850 127),Z6891,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3739,(R Z7646 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4120 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2214,Z6232,Z2214,Z2214⟩,⟨(R u127 Z3151 127),Z7069,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4604,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1402,(R (R Z5559 u42 42) u106 106),Z1402,Z1402⟩,⟨Z2383,Z6616,Z2383,Z2383⟩,⟨Z3399,Z7226,Z3399,Z3399⟩⟩,⟨⟨Z577,Z4889,Z577,Z577⟩,⟨Z1798,(R (R Z5801 u42 42) u106 106),Z1798,Z1798⟩,⟨(R u113 Z2632 113),(R Z6772 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3587,Z7422,Z3587,Z3587⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5039 u42 42) u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1936,Z6031,Z1936,Z1936⟩,⟨(R u49 Z2929 49),Z6917,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3827,(R (R Z7672 u92 92) u104 104),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7764 u118 118),(R u65 Z24 65)⟩,⟨Z922,Z5148,Z922,Z922⟩,⟨Z1981,Z6104,Z1981,Z1981⟩,⟨(R Z2989 u42 42),(R Z6974 u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4224 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1264,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1264,Z1264⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6404 u92 92),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u94 Z3213 94),(R Z7113 u92 92),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4678 u48 48),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u94 Z1483 94),Z5623,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6687,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3458,(R Z7272 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1836,Z5835,Z1836,Z1836⟩,⟨(R u49 Z2706 49),(R (R Z6822 u92 92) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,Z7467,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4002,(R Z7848 u118 118),(R u1 Z41 1)⟩,⟨Z978,(R Z5183 u48 48),Z978,Z978⟩,⟨Z2036,Z6156,Z2036,Z2036⟩,⟨(R u63 Z3025 63),Z7012,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4368,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1303,(R (R Z5466 u42 42) u106 106),Z1303,Z1303⟩,⟨Z2317,(R Z6480 u92 92),Z2317,Z2317⟩,⟨(R u127 Z3255 127),(R Z7168 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z459,(R (R Z4761 u42 42) u106 106),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5690 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6729 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3508,(R Z7320 u92 92),Z3508,Z3508⟩⟩,⟨⟨Z704,(R Z4981 u76 76),Z704,Z704⟩,⟨Z1893,(R Z5853 u48 48),Z1893,Z1893⟩,⟨(R u63 Z2811 63),(R Z6861 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3703,(R Z7598 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z88,(R Z4070 u76 76),Z88,Z88⟩,⟨(R u22 Z1086 22),(R (R Z5231 u48 48) u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2109,Z6204,Z2109,Z2109⟩,⟨(R Z3095 u52 52),Z7044,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z288,(R (R Z4488 u42 42) u106 106),Z288,Z288⟩,⟨Z1366,Z5515,Z1366,Z1366⟩,⟨Z2348,Z6571,Z2348,Z2348⟩,⟨Z3352,(R Z7195 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z518 15),(R Z4864 u48 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1760 u106 106),Z5774,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6754,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3543,(R Z7363 u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5022 u42 42) u76 76) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1924,Z5991,Z1924,Z1924⟩,⟨Z2873,Z6900,Z2873,Z2873⟩,⟨Z3747,(R Z7651 u92 92),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z149,Z4144,Z149,Z149⟩,⟨Z1167,(R Z5272 u84 84),Z1167,Z1167⟩,⟨Z2223,(R Z6267 u104 104),Z2223,Z2223⟩,⟨(R u127 Z3163 127),Z7077,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4612,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1409,(R (R (R Z5568 u42 42) u48 48) u106 106),Z1409,Z1409⟩,⟨Z2390,Z6628,Z2390,Z2390⟩,⟨Z3410,(R (R Z7231 u92 92) u104 104),Z3410,Z3410⟩⟩,⟨⟨Z582,(R Z4899 u48 48),Z582,Z582⟩,⟨Z1809,(R Z5811 u48 48),Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z6778,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3594,(R (R Z7427 u92 92) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5047 u48 48) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1940,Z6044,Z1940,Z1940⟩,⟨(R u113 Z2946 113),(R Z6925 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3831,(R Z7681 u92 92),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,Z7740,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5056 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1955,Z6072,Z1955,Z1955⟩,⟨(R u113 Z2956 113),Z6936,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z160,Z4188,Z160,Z160⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z5278 u42 42) u84 84) u106 106),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2235,Z6319,Z2235,Z2235⟩,⟨Z3177,Z7097,Z3177,Z3177⟩⟩,⟨⟨Z353,Z4648,Z353,Z353⟩,⟨(R Z1420 u32 32),(R Z5581 u48 48),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2398,(R (R Z6647 u104 104) u118 118),Z2398,Z2398⟩,⟨Z3432,(R Z7237 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z590,(R (R (R Z4914 u42 42) u76 76) u106 106),Z590,Z590⟩,⟨Z1817,(R (R (R Z5819 u42 42) u48 48) u106 106),Z1817,Z1817⟩,⟨(R u116 Z2685 116),(R Z6786 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3633,(R Z7433 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R Z7781 u104 104),(R u65 Z29 65)⟩,⟨Z941,Z5159,Z941,Z941⟩,⟨Z2015,(R Z6123 u92 92),Z2015,Z2015⟩,⟨Z3002,(R Z6981 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z194,(R (R Z4238 u48 48) u84 84),Z194,Z194⟩,⟨Z1285,(R (R Z5307 u48 48) u84 84),Z1285,Z1285⟩,⟨Z2276,(R Z6443 u118 118),Z2276,Z2276⟩,⟨(R u63 Z3234 63),Z7132,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z429,(R Z4710 u48 48),Z429,Z429⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5636 u42 42) u106 106),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2514 49),(R Z6711 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,Z7283,Z3467,Z3467⟩⟩,⟨⟨Z669,(R (R Z4936 u76 76) u84 84),Z669,Z669⟩,⟨Z1853,(R (R Z5841 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2743 113),Z6839,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,(R Z7481 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4024 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z995 u24 24) u52 52),Z5192,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2046,Z6172,Z2046,Z2046⟩,⟨(R u127 Z3051 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,Z4404,Z247,Z247⟩,⟨(R u94 Z1321 94),(R Z5484 u48 48),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2330,Z6539,Z2330,Z2330⟩,⟨(R u63 Z3265 63),Z7179,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4780 u48 48) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5757 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6735,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3515,(R Z7334 u92 92),Z3515,Z3515⟩⟩,⟨⟨Z715,(R Z4989 u76 76),Z715,Z715⟩,⟨Z1901,(R Z5870 u48 48),Z1901,Z1901⟩,⟨(R u127 Z2834 127),(R Z6876 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3722,(R Z7625 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4088 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1129,Z1129⟩,⟨(R Z2133 u106 106),Z6215,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u116 Z3105 116),(R Z7051 u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z297 u86 86),Z4560,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5547 u48 48),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6588,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3365,Z7201,Z3365,Z3365⟩⟩,⟨⟨(R u79 Z555 79),(R Z4879 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1770,(R (R Z5789 u42 42) u106 106),Z1770,Z1770⟩,⟨Z2594,Z6759,Z2594,Z2594⟩,⟨Z3572,(R Z7382 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,Z6011,Z1929,Z1929⟩,⟨(R (R Z2885 u24 24) u52 52),Z6908,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3767,(R Z7662 u92 92),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R Z7746 u118 118),(R u1 Z12 1)⟩,⟨Z888,(R (R Z5095 u42 42) u106 106),Z888,Z888⟩,⟨(R (R Z1971 u104 104) u118 118),Z6083,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2966,Z6942,Z2966,Z2966⟩⟩,⟨⟨Z164,(R Z4202 u84 84),Z164,Z164⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5284 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2240,Z6328,Z2240,Z2240⟩,⟨Z3198,(R Z7105 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4660 u42 42) u48 48) u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1470 u30 30),(R (R Z5591 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6660,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3437,(R Z7255 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4922 u76 76) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1822,Z5823,Z1822,Z1822⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z6811 u104 104),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3641,(R Z7451 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R (R Z7801 u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z5172 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2025 u104 104),Z6139,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3013,Z6997,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z213 1),(R Z4246 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1290,(R Z5311 u84 84),Z1290,Z1290⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6461 u92 92),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3239 63),Z7151,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4726,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z5649 u48 48),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2525 113),Z6716,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,Z7289,Z3495,Z3495⟩⟩,⟨⟨(R Z692 u30 30),(R Z4966 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u116 Z1860 116),(R (R Z5845 u42 42) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u22 Z2757 22),(R Z6846 u118 118),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3690,(R (R Z7571 u92 92) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u86 86),(R (R Z5218 u48 48) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2053,Z6184,Z2053,Z2053⟩,⟨(R u127 Z3062 127),(R Z7032 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4422,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u94 Z1333 94),(R (R (R Z5490 u42 42) u48 48) u106 106),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2340,Z6551,Z2340,Z2340⟩,⟨Z3318,(R Z7186 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R Z506 u76 76),Z4816,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1733 u42 42),Z5763,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2546 49),Z6743,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3531,(R Z7338 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4998 u48 48) u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,Z5959,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6884,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3730,(R Z7643 u92 92),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4106 u48 48) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R Z5245 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R Z6227 u118 118),Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z7063,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4592,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1396,(R Z5555 u48 48),Z1396,Z1396⟩,⟨Z2377,(R Z6604 u104 104),Z2377,Z2377⟩,⟨Z3394,(R Z7220 u104 104),Z3394,Z3394⟩⟩,⟨⟨Z567,(R (R Z4886 u42 42) u106 106),Z567,Z567⟩,⟨Z1789,(R (R (R Z5798 u42 42) u48 48) u106 106),Z1789,Z1789⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6764,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3582,(R Z7411 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1933,(R Z6023 u118 118),Z1933,Z1933⟩,⟨(R u49 Z2917 49),Z6913,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3792,(R (R Z7668 u92 92) u104 104),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7752 u104 104) u118 118),(R u65 Z21 65)⟩,⟨(R Z914 u84 84),(R (R Z5120 u42 42) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6096 u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2986 u42 42),Z6970,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z174,(R Z4216 u84 84),Z174,Z174⟩,⟨Z1259,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1259,Z1259⟩,⟨Z2252,(R Z6344 u118 118),Z2252,Z2252⟩,⟨(R Z3203 u30 30),(R Z7110 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4668 u42 42) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1480 94),(R (R Z5618 u42 42) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6672,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3454,(R Z7263 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4927 u76 76) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1829,(R Z5832 u48 48),Z1829,Z1829⟩,⟨(R u116 (R Z2699 u84 84) 116),(R Z6819 u92 92),(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩,⟨Z3647,(R Z7461 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3982 u84 84),(R (R Z7825 u104 104) u118 118),(R u1 Z38 1)⟩,⟨Z969,(R (R Z5176 u42 42) u106 106),Z969,Z969⟩,⟨Z2031,Z6148,Z2031,Z2031⟩,⟨(R Z3017 u106 106),(R Z7007 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),Z4336,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1297,(R (R Z5436 u42 42) u106 106),Z1297,Z1297⟩,⟨Z2295,(R Z6472 u92 92),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z7157 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4747 u48 48) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5673 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z6722,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3503,Z7299,Z3503,Z3503⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4975 u48 48) u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1873,(R (R Z5850 u42 42) u106 106),Z1873,Z1873⟩,⟨(R u22 Z2773 22),Z6855,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3697,(R Z7590 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4056 u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R Z5226 u84 84),Z1075,Z1075⟩,⟨(R Z2105 u42 42),Z6199,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3087,Z7040,Z3087,Z3087⟩⟩,⟨⟨Z282,Z4466,Z282,Z282⟩,⟨Z1343,(R Z5504 u48 48),Z1343,Z1343⟩,⟨Z2344,(R Z6564 u118 118),Z2344,Z2344⟩,⟨Z3327,Z7192,Z3327,Z3327⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4842 u42 42) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1737 u42 42),(R (R (R Z5770 u42 42) u48 48) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2550 49),Z6749,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3538,(R Z7355 u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5017 u48 48) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1920,Z5979,Z1920,Z1920⟩,⟨(R u127 Z2852 127),(R Z6894 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3742,(R Z7647 u92 92),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z139,(R Z4122 u84 84),Z139,Z139⟩,⟨(R u88 Z1161 88),(R (R Z5254 u48 48) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2217,(R Z6245 u92 92),Z2217,Z2217⟩,⟨(R u127 Z3152 127),(R Z7070 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4606 u48 48),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1403,(R Z5562 u48 48),Z1403,Z1403⟩,⟨Z2384,(R Z6623 u118 118),Z2384,Z2384⟩,⟨Z3401,(R Z7228 u92 92),Z3401,Z3401⟩⟩,⟨⟨Z579,(R Z4890 u48 48),Z579,Z579⟩,⟨Z1799,Z5802,Z1799,Z1799⟩,⟨(R u113 Z2633 113),Z6774,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R Z7424 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5040 u42 42) u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1937,Z6035,Z1937,Z1937⟩,⟨(R u49 Z2932 49),Z6919,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3828,(R (R Z7676 u92 92) u118 118),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7768 u118 118),(R u65 Z25 65)⟩,⟨Z926,(R (R Z5150 u42 42) u106 106),Z926,Z926⟩,⟨Z1984,Z6107,Z1984,Z1984⟩,⟨(R Z2990 u42 42),(R (R Z6975 u92 92) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4228 u42 42) u84 84) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1265,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1265,Z1265⟩,⟨(R (R Z2265 u42 42) u48 48),Z6411,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u94 Z3222 94),(R Z7114 u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z406,(R Z4680 u48 48),Z406,Z406⟩,⟨Z1491,Z5624,Z1491,Z1491⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6695 u118 118),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3460,(R Z7273 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4931 u76 76) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1846,Z5837,Z1846,Z1846⟩,⟨(R u49 Z2707 49),(R Z6824 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3663,(R Z7469 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R Z5187 u48 48),Z984,Z984⟩,⟨Z2037,(R Z6163 u118 118),Z2037,Z2037⟩,⟨(R u63 Z3037 63),(R Z7014 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4370,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,(R Z5469 u48 48),Z1304,Z1304⟩,⟨Z2318,(R (R Z6487 u92 92) u118 118),Z2318,Z2318⟩,⟨(R u127 Z3257 127),(R Z7172 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z460,(R Z4764 u48 48),Z460,Z460⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5691 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z6730,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3509,Z7327,Z3509,Z3509⟩⟩,⟨⟨(R u94 Z705 94),(R Z4982 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1894,(R Z5857 u48 48),Z1894,Z1894⟩,⟨(R u63 Z2814 63),(R Z6864 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,Z7604,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4074 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1095 22),(R Z5232 u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2121,(R Z6205 u104 104),Z2121,Z2121⟩,⟨(R Z3096 u52 52),Z7045,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z291,(R Z4500 u48 48),Z291,Z291⟩,⟨Z1381,(R Z5517 u48 48),Z1381,Z1381⟩,⟨Z2356,(R Z6575 u104 104),Z2356,Z2356⟩,⟨Z3355,Z7196,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z519 15),Z4867,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1761,(R Z5775 u48 48),Z1761,Z1761⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6755,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3553,(R Z7368 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5025 u48 48) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1925,Z5995,Z1925,Z1925⟩,⟨(R (R Z2881 u24 24) u52 52),Z6901,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3749,(R (R Z7653 u92 92) u104 104),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z150,Z4160,Z150,Z150⟩,⟨Z1168,(R (R Z5273 u48 48) u84 84),Z1168,Z1168⟩,⟨Z2224,Z6280,Z2224,Z2224⟩,⟨(R u127 Z3164 127),Z7078,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4624 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1410,(R (R Z5569 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2394,(R Z6631 u104 104),Z2394,Z2394⟩,⟨Z3412,(R Z7232 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z585,(R Z4900 u48 48),Z585,Z585⟩,⟨Z1812,(R Z5812 u48 48),Z1812,Z1812⟩,⟨(R u116 Z2678 116),(R Z6781 u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3595,(R Z7428 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5051 u48 48) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,Z6063,Z1941,Z1941⟩,⟨(R u113 Z2947 113),Z6926,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3832,(R (R Z7683 u92 92) u118 118),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R Z7741 u104 104),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1957,(R Z6075 u104 104),Z1957,Z1957⟩,⟨(R u113 Z2958 113),Z6937,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z161,(R Z4196 u84 84),Z161,Z161⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5281 u48 48) u84 84),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2236,Z6320,Z2236,Z2236⟩,⟨Z3182,Z7098,Z3182,Z3182⟩⟩,⟨⟨Z366,(R (R Z4652 u42 42) u106 106),Z366,Z366⟩,⟨Z1447,(R Z5583 u48 48),Z1447,Z1447⟩,⟨(R Z2399 u106 106),(R (R Z6648 u104 104) u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3433,Z7248,Z3433,Z3433⟩⟩,⟨⟨Z591,(R (R Z4917 u48 48) u76 76),Z591,Z591⟩,⟨Z1818,(R (R Z5820 u42 42) u106 106),Z1818,Z1818⟩,⟨(R u116 Z2687 116),Z6788,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3635,Z7445,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R Z7789 u118 118),(R u65 Z30 65)⟩,⟨Z943,(R Z5161 u48 48),Z943,Z943⟩,⟨Z2016,(R Z6124 u92 92),Z2016,Z2016⟩,⟨Z3004,Z6993,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4240 u48 48) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1286,(R (R Z5308 u48 48) u84 84),Z1286,Z1286⟩,⟨Z2285,Z6448,Z2285,Z2285⟩,⟨(R u63 Z3235 63),Z7136,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4712 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1533 94),(R (R Z5637 u42 42) u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2515 49),(R Z6712 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R Z7285 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z671,(R Z4956 u76 76),Z671,Z671⟩,⟨(R u116 Z1854 116),(R (R Z5842 u42 42) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2744 113),Z6840,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,(R Z7484 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z5208 u84 84),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2049,Z6175,Z2049,Z2049⟩,⟨(R u127 Z3056 127),(R Z7021 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4406 u48 48),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1324,Z5486,Z1324,Z1324⟩,⟨Z2331,(R Z6543 u104 104),Z2331,Z2331⟩,⟨(R u63 Z3266 63),(R Z7181 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4782 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5758,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6736 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3527,(R Z7335 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u94 Z716 94),(R Z4990 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1905,(R Z5871 u48 48),Z1905,Z1905⟩,⟨(R u127 Z2837 127),Z6877,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3725,Z7626,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4092 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1150 u24 24),(R Z5241 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),Z6216,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u116 Z3111 116),Z7052,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4562 u42 42) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5548,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2372 u48 48),(R Z6595 u118 118),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3368,(R Z7215 u92 92),Z3368,Z3368⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4883 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1786,(R Z5792 u48 48),Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z6760,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z7386 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z748 79),(R Z5031 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,Z6012,Z1930,Z1930⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6910 u104 104),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3773,(R Z7663 u92 92),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R Z7748 u104 104),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5098 u48 48),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1972 u104 104),Z6087,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2969,Z6945,Z2969,Z2969⟩⟩,⟨⟨Z165,(R Z4206 u84 84),Z165,Z165⟩,⟨Z1235,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1235,Z1235⟩,⟨Z2241,Z6335,Z2241,Z2241⟩,⟨(R Z3199 u30 30),Z7106,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4661 u42 42) u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1471 u30 30),Z5608,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6667 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3439,Z7256,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4923 u76 76) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1823,(R Z5824 u48 48),Z1823,Z1823⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6813,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3642,Z7453,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3885,(R Z7810 u118 118),Z35⟩,⟨(R Z965 u84 84),(R (R Z5173 u42 42) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2027 u104 104),Z6140,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3014 u106 106),(R Z6999 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z218,(R Z4250 u84 84),Z218,Z218⟩,⟨Z1291,(R Z5312 u84 84),Z1291,Z1291⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6464 u92 92),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3241 63),(R Z7152 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4733 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5652,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2526 113),Z6718,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R Z7292 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R Z694 u30 30),(R Z4969 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u116 Z1864 116),(R (R (R Z5847 u42 42) u48 48) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2767,Z6847,Z2767,Z2767⟩,⟨Z3691,(R Z7573 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1071 u86 86),(R Z5222 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2055 u48 48),(R Z6188 u92 92),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u127 Z3063 127),(R Z7036 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4444 u42 42) u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1334,(R (R Z5491 u42 42) u106 106),Z1334,Z1334⟩,⟨Z2341,Z6555,Z2341,Z2341⟩,⟨Z3320,Z7187,Z3320,Z3320⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4819 u42 42) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1734 u42 42),(R Z5764 u48 48),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2547 49),(R Z6746 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3533,(R Z7339 u92 92),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z727 15),(R Z5012 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,Z5960,Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6886,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3733,(R Z7644 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4108 u48 48) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),(R Z5246 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2204,(R Z6228 u118 118),Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R Z7066 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4594 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1397,Z5556,Z1397,Z1397⟩,⟨Z2378,Z6611,Z2378,Z2378⟩,⟨Z3395,Z7222,Z3395,Z3395⟩⟩,⟨⟨Z568,(R (R Z4887 u42 42) u106 106),Z568,Z568⟩,⟨Z1791,(R (R Z5799 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6767 u92 92),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3585,Z7415,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1934,Z6027,Z1934,Z1934⟩,⟨(R u49 Z2920 49),(R Z6915 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3823,(R (R Z7669 u92 92) u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7753 u104 104),(R u65 Z22 65)⟩,⟨(R Z915 u86 86),(R Z5123 u48 48),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1977,Z6099,Z1977,Z1977⟩,⟨Z2987,(R Z6972 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z180,(R Z4218 u84 84),Z180,Z180⟩,⟨Z1260,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1260,Z1260⟩,⟨Z2262,Z6347,Z2262,Z2262⟩,⟨Z3209,(R (R Z7111 u92 92) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4672 u42 42) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1481 94),(R Z5621 u48 48),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6676,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,Z7264,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4928 u76 76) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1831,(R Z5833 u48 48),Z1831,Z1831⟩,⟨Z2700,(R Z6820 u92 92),Z2700,Z2700⟩,⟨Z3649,Z7463,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u84 84),(R (R Z7828 u104 104) u118 118),(R u1 Z39 1)⟩,⟨Z972,(R (R Z5177 u42 42) u106 106),Z972,Z972⟩,⟨Z2033,Z6152,Z2033,Z2033⟩,⟨Z3018,(R Z7009 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4342 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1298,(R (R Z5447 u42 42) u106 106),Z1298,Z1298⟩,⟨Z2300,(R Z6476 u92 92),Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z7165 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4749 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5685,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6724 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,Z7302,Z3505,Z3505⟩⟩,⟨⟨Z702,(R Z4976 u76 76),Z702,Z702⟩,⟨Z1874,(R (R Z5851 u42 42) u106 106),Z1874,Z1874⟩,⟨Z2806,(R Z6856 u104 104),Z2806,Z2806⟩,⟨Z3699,Z7592,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4066 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1082 22),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2107 u42 42),Z6200,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3093 u52 52),(R Z7041 u92 92),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z284,Z4468,Z284,Z284⟩,⟨Z1363,Z5511,Z1363,Z1363⟩,⟨Z2345,Z6567,Z2345,Z2345⟩,⟨Z3328,Z7193,Z3328,Z3328⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4859,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1751,(R (R Z5771 u42 42) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2551 49),Z6751,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3539,Z7357,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z732 15),(R Z5019 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1922,(R Z5981 u92 92),Z1922,Z1922⟩,⟨Z2855,Z6896,Z2855,Z2855⟩,⟨Z3745,(R Z7648 u92 92),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z141,(R Z4124 u84 84),Z141,Z141⟩,⟨(R u88 Z1162 88),(R Z5268 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2218,(R Z6248 u92 92),Z2218,Z2218⟩,⟨(R u127 Z3153 127),Z7074,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4608 u48 48),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1404,(R (R Z5566 u42 42) u106 106),Z1404,Z1404⟩,⟨Z2388,(R Z6624 u118 118),Z2388,Z2388⟩,⟨Z3405,(R Z7229 u92 92),Z3405,Z3405⟩⟩,⟨⟨Z580,(R Z4894 u48 48),Z580,Z580⟩,⟨Z1800,(R Z5803 u48 48),Z1800,Z1800⟩,⟨(R u113 Z2634 113),Z6775,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,(R Z7425 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1938,Z6036,Z1938,Z1938⟩,⟨(R u113 Z2940 113),(R Z6920 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3829,(R Z7678 u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R Z7777 u104 104),(R u65 Z26 65)⟩,⟨Z937,Z5152,Z937,Z937⟩,⟨Z1989,Z6108,Z1989,Z1989⟩,⟨(R Z2991 u42 42),(R Z6976 u92 92),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4230 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1273,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1273,Z1273⟩,⟨(R Z2266 u42 42),Z6420,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3224 u118 118) u128 128),(R (R Z7116 u92 92) u118 118),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4692,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1499 u95 95),(R (R Z5632 u42 42) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6696 u118 118),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3462,(R (R Z7276 u104 104) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4933 u48 48) u76 76) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u116 Z1847 116),(R (R Z5838 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2719 49),(R Z6825 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R (R Z7472 u104 104) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4020,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z991 u24 24),(R Z5188 u48 48),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2040,(R Z6164 u118 118),Z2040,Z2040⟩,⟨(R u127 Z3045 127),(R Z7016 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4374,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1308,(R (R Z5474 u42 42) u106 106),Z1308,Z1308⟩,⟨Z2319,(R Z6491 u92 92),Z2319,Z2319⟩,⟨(R u127 Z3258 127),Z7173,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z471,Z4766,Z471,Z471⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5692 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6731,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3510,(R Z7330 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z706,(R (R (R Z4984 u42 42) u76 76) u106 106),Z706,Z706⟩,⟨Z1896,(R Z5863 u48 48),Z1896,Z1896⟩,⟨(R u63 Z2815 63),(R Z6865 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3706,Z7611,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4076 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z5234 u84 84),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2122,(R Z6207 u104 104),Z2122,Z2122⟩,⟨(R Z3097 u52 52),(R Z7046 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z294 u86 86),Z4504,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1382,Z5542,Z1382,Z1382⟩,⟨Z2358,Z6579,Z2358,Z2358⟩,⟨Z3357,Z7197,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4869 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1762 u106 106),(R Z5779 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2575 113),Z6756,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3559,(R Z7377 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z738 15),(R Z5026 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1926,Z5999,Z1926,Z1926⟩,⟨(R (R Z2882 u24 24) u52 52),Z6904,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3756,(R Z7655 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4164 u42 42) u106 106),Z155,Z155⟩,⟨Z1171,(R Z5274 u84 84),Z1171,Z1171⟩,⟨Z2225,(R Z6287 u118 118),Z2225,Z2225⟩,⟨(R u127 Z3165 127),(R Z7080 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4634 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1414,(R (R Z5570 u42 42) u106 106),Z1414,Z1414⟩,⟨(R Z2395 u106 106),(R Z6635 u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3417,(R Z7233 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z587,Z4902,Z587,Z587⟩,⟨Z1813,(R Z5813 u48 48),Z1813,Z1813⟩,⟨(R u116 Z2679 116),Z6783,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3613,(R Z7429 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5052 u48 48) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,Z6064,Z1942,Z1942⟩,⟨(R u113 Z2952 113),Z6927,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3842,(R (R Z7687 u92 92) u118 118),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,Z7743,(R u1 Z8 1)⟩,⟨Z864,(R (R Z5069 u48 48) u84 84),Z864,Z864⟩,⟨Z1959,Z6079,Z1959,Z1959⟩,⟨Z2961,(R Z6939 u104 104),Z2961,Z2961⟩⟩,⟨⟨Z162,(R Z4198 u84 84),Z162,Z162⟩,⟨(R u88 Z1218 88),(R Z5282 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2237,(R Z6323 u104 104),Z2237,Z2237⟩,⟨Z3188,(R Z7100 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4656 u42 42) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1468 u30 30),Z5585,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2400 u106 106),(R Z6651 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3434,(R Z7250 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z618,(R Z4919 u76 76),Z618,Z618⟩,⟨Z1819,(R (R Z5821 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u116 Z2690 116),(R Z6791 u118 118),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3637,(R Z7446 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R Z7792 u118 118),(R u65 Z31 65)⟩,⟨Z960,(R (R Z5165 u42 42) u106 106),Z960,Z960⟩,⟨Z2019,Z6131,Z2019,Z2019⟩,⟨Z3006,(R Z6994 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z201 1),(R Z4242 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,(R (R Z5309 u48 48) u84 84),Z1287,Z1287⟩,⟨(R Z2289 u106 106),(R Z6455 u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3237 63),(R Z7138 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4714 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1536 94),(R Z5643 u48 48),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2518 49),Z6713,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,Z7286,Z3489,Z3489⟩⟩,⟨⟨Z676,(R (R (R Z4959 u42 42) u76 76) u106 106),Z676,Z676⟩,⟨(R u116 Z1858 116),(R (R (R Z5843 u42 42) u48 48) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2745 113),(R Z6841 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3688,(R Z7488 u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4034 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5213 u84 84),Z1023,Z1023⟩,⟨(R Z2051 u48 48),Z6176,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u127 Z3057 127),(R Z7025 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4412,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u94 Z1331 94),(R (R Z5488 u42 42) u106 106),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2338,Z6547,Z2338,Z2338⟩,⟨(R u63 Z3269 63),Z7183,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z491,(R (R Z4806 u42 42) u106 106),Z491,Z491⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5760,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6739,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3528,(R (R Z7336 u92 92) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u94 Z717 94),(R Z4992 u76 76),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1906,Z5938,Z1906,Z1906⟩,⟨(R u127 Z2840 127),(R Z6879 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3726,Z7629,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4094 u42 42) u76 76) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1151 u24 24),(R (R Z5243 u48 48) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,Z6219,Z2135,Z2135⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7056 u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4564 u42 42) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5550,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R Z2374 u42 42) u48 48),Z6599,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3392,Z7217,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4884 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1787,(R (R Z5796 u42 42) u106 106),Z1787,Z1787⟩,⟨(R Z2619 u52 52),(R Z6762 u118 118),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3577,(R Z7390 u118 118),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5032 u48 48) u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,Z6015,Z1931,Z1931⟩,⟨Z2912,Z6911,Z2912,Z2912⟩,⟨Z3787,(R (R Z7665 u92 92) u118 118),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R Z7749 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5108 u42 42) u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6088,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2976,(R Z6959 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z166,(R Z4208 u84 84),Z166,Z166⟩,⟨Z1236,(R Z5287 u84 84),Z1236,Z1236⟩,⟨Z2242,Z6336,Z2242,Z2242⟩,⟨(R Z3200 u30 30),(R Z7108 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4663 u42 42) u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 Z1478 94),(R Z5613 u48 48),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6668 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,(R Z7258 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4924 u76 76) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1825,(R Z5828 u48 48),Z1825,Z1825⟩,⟨(R u116 (R Z2697 u84 84) 116),(R Z6816 u118 118),(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,⟨Z3644,(R Z7454 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R Z7813 u118 118),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5174 u42 42) u48 48) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2028 u104 104),(R Z6143 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3015 u106 106),Z7000,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4252 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,(R (R Z5424 u42 42) u106 106),Z1292,Z1292⟩,⟨(R Z2293 u76 76),(R (R Z6465 u92 92) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3242 63),(R Z7153 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4737 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1545 94),Z5663,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2527 113),(R Z6719 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,Z7294,Z3498,Z3498⟩⟩,⟨⟨(R Z695 u30 30),(R Z4970 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1866 u104 104),(R (R (R Z5848 u42 42) u48 48) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u22 Z2768 22),(R Z6849 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3694,(R (R Z7576 u92 92) u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4052 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),(R Z5223 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2056 u48 48),Z6195,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3068,Z7037,Z3068,Z3068⟩⟩,⟨⟨Z275,Z4458,Z275,Z275⟩,⟨(R Z1338 u92 92),(R (R Z5492 u42 42) u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2342,Z6556,Z2342,Z2342⟩,⟨Z3324,Z7189,Z3324,Z3324⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4822 u48 48),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1735,(R (R Z5768 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2548 49),Z6747,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3534,(R (R Z7341 u92 92) u118 118),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z728 15),(R Z5013 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1918,Z5963,Z1918,Z1918⟩,⟨(R u127 Z2849 127),(R Z6889 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,(R (R Z7645 u92 92) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4112 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R Z5249 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2212,Z6231,Z2212,Z2212⟩,⟨(R u63 Z3140 63),Z7067,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4596 u42 42) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1398,Z5558,Z1398,Z1398⟩,⟨Z2382,Z6615,Z2382,Z2382⟩,⟨Z3397,(R Z7225 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z573,(R (R Z4888 u42 42) u106 106),Z573,Z573⟩,⟨Z1796,(R (R Z5800 u42 42) u106 106),Z1796,Z1796⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6769,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3586,(R Z7416 u104 104),Z3586,Z3586⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R (R Z5038 u42 42) u48 48) u76 76) u106 106),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1935,Z6028,Z1935,Z1935⟩,⟨(R u49 Z2921 49),Z6916,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3826,(R (R (R Z7671 u92 92) u104 104) u118 118),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R Z7761 u118 118),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5131 u42 42) u106 106),Z917,Z917⟩,⟨Z1978,Z6103,Z1978,Z1978⟩,⟨(R Z2988 u42 42),(R Z6973 u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4222 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1262,(R (R (R (R Z5294 u42 42) u48 48) u84 84) u106 106),Z1262,Z1262⟩,⟨(R (R Z2263 u42 42) u48 48),Z6348,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u94 Z3210 94),(R Z7112 u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u88 Z391 88),Z4676,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1482 94),Z5622,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6683 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,Z7267,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4929 u76 76) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1833,(R Z5834 u48 48),Z1833,Z1833⟩,⟨(R u49 Z2701 49),(R Z6821 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3651,(R Z7466 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3996,(R (R Z7832 u104 104) u118 118),(R u1 Z40 1)⟩,⟨Z973,(R Z5179 u48 48),Z973,Z973⟩,⟨Z2034,Z6155,Z2034,Z2034⟩,⟨(R u63 Z3024 63),Z7011,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4344 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1302,Z5464,Z1302,Z1302⟩,⟨Z2312,(R Z6479 u92 92),Z2312,Z2312⟩,⟨(R u127 Z3254 127),Z7166,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z455,(R Z4750 u76 76),Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5689 u42 42) u48 48) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6726,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,(R Z7305 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u94 Z703 94),(R Z4978 u76 76),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1892,(R (R Z5852 u42 42) u106 106),Z1892,Z1892⟩,⟨(R u63 Z2808 63),Z6858,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3701,Z7596,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z87,(R Z4068 u76 76),Z87,Z87⟩,⟨(R u22 Z1083 22),(R Z5230 u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2108 u42 42),Z6203,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3094,Z7043,Z3094,Z3094⟩⟩,⟨⟨Z286,Z4484,Z286,Z286⟩,⟨Z1364,Z5512,Z1364,Z1364⟩,⟨Z2347,Z6568,Z2347,Z2347⟩,⟨Z3351,Z7194,Z3351,Z3351⟩⟩,⟨⟨Z512,(R (R Z4861 u42 42) u106 106),Z512,Z512⟩,⟨(R Z1759 u106 106),(R (R Z5773 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6752 u92 92),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3540,(R Z7360 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z734 15),(R Z5020 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,(R Z5984 u92 92),Z1923,Z1923⟩,⟨Z2859,(R Z6899 u118 118),Z2859,Z2859⟩,⟨Z3746,(R (R Z7650 u92 92) u118 118),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z147,Z4136,Z147,Z147⟩,⟨(R u88 Z1165 88),(R (R (R Z5270 u42 42) u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2219,Z6255,Z2219,Z2219⟩,⟨(R u127 Z3162 127),(R Z7075 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4610,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1408,(R (R Z5567 u42 42) u106 106),Z1408,Z1408⟩,⟨Z2389,Z6627,Z2389,Z2389⟩,⟨Z3408,(R Z7230 u92 92),Z3408,Z3408⟩⟩,⟨⟨Z581,(R Z4898 u48 48),Z581,Z581⟩,⟨Z1808,(R Z5807 u48 48),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z6777 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3593,(R Z7426 u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5043 u48 48) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1939,Z6043,Z1939,Z1939⟩,⟨(R u113 Z2943 113),Z6922,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3830,(R (R Z7680 u92 92) u118 118),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R Z7778 u104 104),(R u65 Z27 65)⟩,⟨Z938,(R Z5153 u48 48),Z938,Z938⟩,⟨Z2001,Z6112,Z2001,Z2001⟩,⟨Z2992,(R Z6977 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4234 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1282,(R (R Z5299 u48 48) u84 84),Z1282,Z1282⟩,⟨Z2273,(R Z6423 u104 104),Z2273,Z2273⟩,⟨(R u63 Z3232 63),(R Z7117 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4694 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z5633 u42 42) u106 106),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u49 Z2509 49),Z6699,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3464,(R Z7277 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4934 u76 76) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1848,(R (R (R Z5839 u42 42) u48 48) u106 106),Z1848,Z1848⟩,⟨(R u113 Z2738 113),(R (R Z6827 u92 92) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3666,(R Z7473 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4021 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z5189 u48 48),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2042,Z6167,Z2042,Z2042⟩,⟨(R u127 Z3049 127),(R Z7017 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4396 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1319 94),(R Z5477 u48 48),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2326,(R Z6492 u92 92),Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R Z7176 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4770 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5703 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z6732,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3512,Z7331,Z3512,Z3512⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4987 u48 48) u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1899,(R Z5864 u48 48),Z1899,Z1899⟩,⟨(R u63 Z2820 63),(R (R Z6867 u104 104) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3716,(R Z7617 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4084 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5237 u84 84),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R Z2130 u106 106),Z6211,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u116 Z3099 116),Z7048,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z295,Z4512,Z295,Z295⟩,⟨Z1387,(R (R Z5544 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2368,Z6583,Z2368,Z2368⟩,⟨Z3359,Z7198,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z550 79),(R Z4872 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1763 u106 106),(R Z5783 u48 48),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2576 113),(R Z6757 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3560,(R Z7378 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z739 15),(R Z5027 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1927,(R Z6003 u104 104),Z1927,Z1927⟩,⟨(R Z2883 u24 24),(R Z6905 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3763,(R (R Z7658 u92 92) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z158,(R Z4174 u48 48),Z158,Z158⟩,⟨Z1174,(R Z5275 u84 84),Z1174,Z1174⟩,⟨Z2229,Z6291,Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z7081,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4636 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1416 u32 32),(R (R Z5571 u42 42) u106 106),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R Z2396 u106 106),(R Z6639 u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3418,(R Z7234 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z588,(R (R Z4904 u76 76) u84 84),Z588,Z588⟩,⟨Z1814,(R (R Z5817 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u116 Z2681 116),Z6784,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3620,(R Z7430 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5053 u48 48) u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1943,Z6067,Z1943,Z1943⟩,⟨(R u113 Z2953 113),(R Z6930 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3847,(R Z7734 u104 104),Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31445 ok31445)
