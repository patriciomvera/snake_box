import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25534 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113260637044788) (lf 57349) (lf 57349)) (node (lf 56628003282983) (lf 1080963973643763766) (lf 56628003282983) (lf 56628003282983)) (node (lf 8120901657) (lf 9002812823478508863496) (lf 8120901657) (lf 8120901657)) (node (lf 1056891) (lf 120958627971128) (lf 1056891) (lf 1056891))) (node (node (lf 5033517067) (lf 6862873421732043227152) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 81370235961356) (lf 64325255864341) (lf 64325255864341)) (node (lf 1925283) (lf 1098979471933243404) (lf 1925283) (lf 1925283)) (lf 3277077)) (node (node (lf 702645114753925252) (lf 963853888912785432) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 2072733) (lf 122606687125542) (lf 2072733) (lf 2072733)) (node (lf 7584211023) (lf 945837291514511380) (lf 7584211023) (lf 7584211023)) (lf 3440975)) (node (node (lf 10477894764999764770828) (lf 102258876825640) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16040714439) (lf 111063493083210) (lf 16040714439) (lf 16040714439)) (node (lf 16712130803) (lf 828753595465138214) (lf 16712130803) (lf 16712130803)) (lf 819744752043212816))) (node (node (node (lf 1335443) (lf 1008913531129298998) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 1080981565829988416) (lf 31338833158153) (lf 31338833158153)) (node (lf 9224371956933029675210) (lf 1044909887320686600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 1098993765584617540) (lf 2023663) (lf 2023663))) (node (node (lf 9731956871) (lf 79169132494864) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 6376062988) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892455) (lf 127550328864780) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 12282159239) (lf 9150548914451132366872) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 891817741525762098) (lf 680003) (lf 680003)) (node (lf 62129856946281) (lf 828753594659684388) (lf 62129856946281) (lf 62129856946281)) (lf 3539291)) (node (node (lf 221207) (lf 1135020364117164072) (lf 221207) (lf 221207)) (node (lf 7718199315) (lf 12818677848) (lf 7718199315) (lf 7718199315)) (node (lf 113643749955258445950943288) (lf 9002956955159259398182) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107212584779800))) (node (node (node (lf 1006706695) (lf 131952334995520) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 9298276019115222040654) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778331) (lf 1044916484389896204) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 1044946171472969802) (lf 8657838145) (lf 8657838145))) (node (node (lf 1187983) (lf 819734301314039824) (lf 1187983) (lf 1187983)) (node (lf 66524816023607) (lf 1004411578487455764) (lf 66524816023607) (lf 66524816023607)) (node (lf 62129454227497) (lf 81371108507668) (lf 62129454227497) (lf 62129454227497)) (lf 3506479)) (node (node (lf 84122774184073) (lf 1080949679992504348) (lf 84122774184073) (lf 84122774184073)) (node (lf 15637995657) (lf 122607895412792) (lf 15637995657) (lf 15637995657)) (node (lf 8255332403) (lf 101160975794212) (lf 8255332403) (lf 8255332403)) (lf 3309929)) (node (node (lf 1564815) (lf 1008901980485582894) (lf 1564815) (lf 1564815)) (node (lf 7852466245) (lf 801715503818178568) (lf 7852466245) (lf 7852466245)) (node (lf 1153058410315186360) (lf 891810587452407858) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 963877533110681628))) (node (node (node (lf 22541666164743) (lf 1080981571400237142) (lf 22541666164743) (lf 22541666164743)) (node (lf 92487031301390908245950482) (lf 105012487815176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1153045214564941984) (lf 91265370996748) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326211)) (node (node (lf 12013756563) (lf 702645109048705048) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 122607492284452) (lf 16644513974) (lf 16644513974)) (node (lf 1117024664621465828) (lf 828743699860488212) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506497)) (node (node (lf 6107144219) (lf 927837185984806952) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 127556167467076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 14764671012) (lf 68727597867061) (lf 68727597867061)) (lf 3187075)) (node (node (lf 10805780625) (lf 981897974504865844) (lf 10805780625) (lf 10805780625)) (node (lf 118211661586583) (lf 828737101985251336) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 909828284765208632) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 819750800632234030)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156241842228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1008908577555349562) (lf 127005875364007) (lf 127005875364007)) (node (lf 12765696389844703002698) (lf 828737105475076104) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007727) (lf 909835981346619460) (lf 1007727) (lf 1007727))) (node (node (lf 15944059559947) (lf 8043465042451602014224) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363716797751741530132) (lf 122606686879756) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 7315726437) (lf 14764507148) (lf 7315726437) (lf 7315726437)) (lf 3473689)) (node (node (lf 85771907383428) (lf 1134990677303001112) (lf 85771907383428) (lf 85771907383428)) (node (lf 516151) (lf 105014501408806) (lf 516151) (lf 516151)) (node (lf 7449731119) (lf 9002956945263654748180) (lf 7449731119) (lf 7449731119)) (lf 3162451)) (node (node (lf 1279039888305586188) (lf 113254932676648) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1843407) (lf 122609640079442) (lf 1843407) (lf 1843407)) (node (lf 16577880279) (lf 828753598149492774) (lf 16577880279) (lf 16577880279)) (lf 927831143100301328))) (node (node (node (lf 1409359877) (lf 927843788759089210) (lf 1409359877) (lf 1409359877)) (node (lf 10920724715757726105608) (lf 1080983764853276736) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9224371956382669815962) (lf 120955406745608) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 134148203937860) (lf 1958079) (lf 1958079))) (node (node (lf 13892706439) (lf 1008885487810969616) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 127556167467020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6912794663) (lf 14764834828) (lf 6912794663) (lf 6912794663)) (lf 3309861)) (node (node (lf 1253401) (lf 85766202261532) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 105015306715186) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723048) (lf 120957419438116) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440993)) (node (node (lf 1319067) (lf 1135024762163740712) (lf 1319067) (lf 1319067)) (node (lf 133605361344659) (lf 127558315901032) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955257345633878072) (lf 1044956070969933862) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 981891931351760920))) (node (node (node (lf 9597689991) (lf 136347495456832) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 9298276025712291807322) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827035) (lf 97859890610188) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 1098993765584666706) (lf 17249018097) (lf 17249018097))) (node (node (lf 3422724115) (lf 981863889644290064) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 1004418175557320724) (lf 35737953542185) (lf 35737953542185)) (node (lf 108807751488355205487820840) (lf 747678906567671828) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359031)) (node (node (lf 101715631349909) (lf 837755296893321244) (lf 101715631349909) (lf 101715631349909)) (node (lf 6107553867) (lf 122608834625604) (lf 6107553867) (lf 6107553867)) (node (lf 16443662547) (lf 1098979471933243428) (lf 16443662547) (lf 16443662547)) (lf 3408241)) (node (node (lf 2214830105) (lf 1008906378532012084) (lf 2214830105) (lf 2214830105)) (node (lf 1531287650886631444) (lf 120955405959176) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 8389615675) (lf 120958224990258) (lf 8389615675) (lf 8389615675)) (lf 10939170856))) (node (node (node (lf 9740061023700435124228) (lf 1080983768276009050) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1089973376620322978) (lf 1004411577682149384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 106994141370981130044981282) (lf 828760191729549324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227913)) (node (node (lf 1220629) (lf 83566373699608) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 14965833764) (lf 1531963) (lf 1531963)) (node (lf 8255266891) (lf 8560117993903508357140) (lf 8255266891) (lf 8255266891)) (lf 3211591)) (node (node (lf 10537361547) (lf 4295393320) (lf 10537361547) (lf 10537361547)) (node (lf 7315431437) (lf 7248535620) (lf 7315431437) (lf 7315431437)) (node (lf 139104933028083) (lf 14764834852) (lf 139104933028083) (lf 139104933028083)) (lf 3416479)) (node (node (lf 303139) (lf 1135020364117164084) (lf 303139) (lf 303139)) (node (lf 999917328870719638) (lf 1044909887320260616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711438235534573684) (lf 1044936275599589432) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 963865988708352046)))) (node (node (node (node (lf 1335429) (lf 138551552344116) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 8855419042361449857082) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510733439179) (lf 120955406417928) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 120959835652164) (lf 2105595) (lf 2105595))) (node (node (lf 9887580933094851559428) (lf 9297843639466133225488) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 6375899148) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852630117) (lf 945866977925742604) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 5838675991) (lf 927825091357048856) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 6375899178) (lf 1564847) (lf 1564847)) (node (lf 16175194287) (lf 1098959680724205588) (lf 16175194287) (lf 16175194287)) (lf 3359063)) (node (node (lf 10805813397) (lf 131948912050216) (lf 10805813397) (lf 10805813397)) (node (lf 1843345) (lf 115455969452114) (lf 1843345) (lf 1843345)) (node (lf 16577650871) (lf 120957419683878) (lf 16577650871) (lf 16577650871)) (lf 1080953530431176720))) (node (node (node (lf 2483134469) (lf 117658683621440) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 1117015860944044096) (lf 58827831894059) (lf 58827831894059)) (node (lf 139103322218653) (lf 747678904554258444) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 127550597431364) (lf 8658067569) (lf 8658067569))) (node (node (lf 9346855575561) (lf 819734300642934800) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 122605478903828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911047) (lf 134148204101644) (lf 16040911047) (lf 16040911047)) (lf 3326247)) (node (node (lf 48932092846101) (lf 1116978477548240924) (lf 48932092846101) (lf 48932092846101)) (node (lf 12027736550504384708614) (lf 101161445654584) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974511) (lf 127550328487972) (lf 1974511) (lf 1974511)) (lf 3539297)) (node (node (lf 1826977) (lf 1117015860944044072) (lf 1826977) (lf 1826977)) (node (lf 1089990970752647314) (lf 127556167499880) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283625) (lf 97861098684458) (lf 141303956283625) (lf 141303956283625)) (lf 783715955829489692))) (node (node (node (lf 11208351879) (lf 138551552344128) (lf 11208351879) (lf 11208351879)) (node (lf 1974417) (lf 1004384089891045384) (lf 1974417) (lf 1974417)) (node (lf 1585337444088922200) (lf 14764245004) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3162371) (lf 14764834904) (lf 3162371) (lf 3162371))) (node (node (lf 5570453523) (lf 1134986279256588304) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 1044957719029415956) (lf 66524279119913) (lf 66524279119913)) (node (lf 13282196226605860028456) (lf 747678909252026388) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359035)) (node (node (lf 720660063086346376) (lf 1008892084880932892) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 129207314800843) (lf 115455096930372) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 14764507172) (lf 16846315731) (lf 16846315731)) (lf 3506545)) (node (node (lf 2214797329) (lf 1008908577555300404) (lf 2214797329) (lf 2214797329)) (node (lf 65426915254343) (lf 6567707497755597504520) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599019) (lf 120958225154098) (lf 16980599019) (lf 16980599019)) (lf 10939269160))) (node (node (node (lf 84122371432583) (lf 1117015865977405536) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339638579237) (lf 122604674023432) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876163) (lf 1098976173398310924) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 29139004497941) (lf 963853888912687128) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824091) (lf 14965997604) (lf 12550824091) (lf 12550824091)) (node (lf 137454927306954) (lf 945837291111743508) (lf 137454927306954) (lf 137454927306954)) (lf 3162443)) (node (node (lf 14698111123) (lf 123151745187880) (lf 14698111123) (lf 14698111123)) (node (lf 182526178525196) (lf 134155384815684) (lf 182526178525196) (lf 182526178525196)) (node (lf 138555110105330) (lf 134148204101668) (lf 138555110105330) (lf 138555110105330)) (lf 3359103)) (node (node (lf 1368227) (lf 1135026961187029044) (lf 1368227) (lf 1368227)) (node (lf 6510288983) (lf 747672309497905160) (lf 6510288983) (lf 6510288983)) (node (lf 139105067245789) (lf 909828287046959160) (lf 139105067245789) (lf 139105067245789)) (lf 1135002774548742190)))) (node (node (node (node (lf 1335431) (lf 927841589735833654) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1080977167783411776) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510733373595) (lf 909801898767892488) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 115454627168324) (lf 2105535) (lf 2105535))) (node (node (lf 3154255887) (lf 8264843985735028801552) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 111057050353676) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564517) (lf 1098989367538040844) (lf 7852564517) (lf 7852564517)) (lf 3522845)) (node (node (lf 12282175639) (lf 1080947480969347096) (lf 12282175639) (lf 12282175639)) (node (lf 1441222253865320480) (lf 97861098790962) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911023) (lf 9003056024455457079316) (lf 16040911023) (lf 16040911023)) (lf 3359067)) (node (node (lf 990879889489084564) (lf 981897974504865832) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6107619411) (lf 14764728408) (lf 6107619411) (lf 6107619411)) (node (lf 66528306077753) (lf 8560199068592405823526) (lf 66528306077753) (lf 66528306077753)) (lf 89620398637080))) (node (node (node (lf 4630814725) (lf 123151745286179) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 1135043453861691456) (lf 25841409253391) (lf 25841409253391)) (node (lf 1135030266232520860) (lf 909808493555515404) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034785) (lf 990907380299087946) (lf 8658034785) (lf 8658034785))) (node (node (lf 1224996691971784716) (lf 1008885487811067920) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772813337) (lf 1004403881905946644) (lf 31339772813337) (lf 31339772813337)) (node (lf 15503777959) (lf 81368424153108) (lf 15503777959) (lf 15503777959)) (lf 3260715)) (node (node (lf 84628054252200188107210772) (lf 85766202359836) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14430036103) (lf 105015709204536) (lf 14430036103) (lf 14430036103)) (node (lf 1990771) (lf 120958224842788) (lf 1990771) (lf 1990771)) (lf 3309923)) (node (node (lf 1826971) (lf 1135043453861691432) (lf 1826971) (lf 1826971)) (node (lf 5973368853) (lf 134155384815724) (lf 5973368853) (lf 5973368853)) (node (lf 1153058410315284712) (lf 828760192534904882) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 85766202220572))) (node (node (node (lf 13356032135) (lf 1117005968225271886) (lf 13356032135) (lf 13356032135)) (node (lf 32439150206995) (lf 105012487602184) (lf 32439150206995) (lf 32439150206995)) (node (lf 12987084341976450662432) (lf 801731996492808204) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3260675) (lf 134148204101720) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 9298275985030361579536) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 1099000914557960212) (lf 66524816023577) (lf 66524816023577)) (node (lf 136905372803301) (lf 7748434233061047418900) (lf 136905372803301) (lf 136905372803301)) (lf 3375425)) (node (node (lf 828750302635262088) (lf 8043708243428550230044) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1053962173398212802) (lf 14965997636) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 111057922768932) (lf 2007157) (lf 2007157)) (lf 3424633)) (node (node (lf 6509830161) (lf 123151745286196) (lf 6509830161) (lf 6509830161)) (node (lf 103367511432038939215151126) (lf 666607518889443336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 1044932977333436466) (lf 16846315707) (lf 16846315707)) (lf 123156241842216))) (node (node (node (lf 684626317392527492) (lf 5756068777307456864272) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64324987412517) (lf 122604674187272) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892547) (lf 101160975794188) (lf 1892547) (lf 1892547)) (lf 3457297)) (node (node (lf 3556941829) (lf 1134990677302902808) (lf 3556941829) (lf 3556941829)) (node (lf 1126004372998078618) (lf 134153237332004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389533805) (lf 81371108769812) (lf 8389533805) (lf 8389533805)) (lf 3391821)) (node (node (lf 8043618171440365453450) (lf 963870381587218472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12322920488879339913230) (lf 108864469827654) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023543) (lf 990889785696862246) (lf 2023543) (lf 2023543)) (lf 734172510832263184)) (node (node (lf 10773348927598900822020) (lf 1117024657037197364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 53332287348761) (lf 747672312182259720) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050869) (lf 9002956965054864048184) (lf 17249050869) (lf 17249050869)) (lf 4295393315))))) (node (node (node (node (node (lf 155655) (lf 117658683621428) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 1116992771199598646) (lf 30239724199943) (lf 30239724199943)) (node (lf 66526963769369) (lf 828737102790721544) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056887) (lf 1098999267706437688) (lf 1056887) (lf 1056887))) (node (node (lf 13624270987) (lf 684626312492679184) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 122605478772748) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990851) (lf 111055641018380) (lf 1990851) (lf 1990851)) (lf 3375385)) (node (node (lf 702645114753925252) (lf 1008889885857579032) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16912957596) (lf 1004418176765280294) (lf 16912957596) (lf 16912957596)) (node (lf 7584210991) (lf 990907376675209236) (lf 7584210991) (lf 7584210991)) (lf 3457359)) (node (node (lf 1279039888305635348) (lf 963872580610506792) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13893165199) (lf 111057922941002) (lf 13893165199) (lf 13893165199)) (node (lf 16712130791) (lf 828753596807315494) (lf 16712130791) (lf 16712130791)) (lf 837759150552727568))) (node (node (node (lf 1597587) (lf 1080963977066709046) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 1117010363385823296) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191345281055680184474) (lf 74774039166984) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 14764671044) (lf 2023647) (lf 2023647))) (node (node (lf 11745222795) (lf 927820693310341136) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 14965997580) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274567) (lf 7248478220) (lf 7047274567) (lf 7047274567)) (lf 3195173)) (node (node (lf 14429642887) (lf 9150593950447406153752) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 1004418177570586674) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323242088) (lf 91264028819492) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163)) (node (node (lf 221199) (lf 1008923970718318632) (lf 221199) (lf 221199)) (node (lf 102158438020456222074355730) (lf 7248535640) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445950812216) (lf 1044926379995103270) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927848735823216664))) (node (node (node (lf 2617319431) (lf 131954482479168) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 9298140915524447191126) (lf 11745419407) (lf 11745419407)) (node (lf 778327) (lf 81371108376588) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 1098989367538319434) (lf 17249050873) (lf 17249050873))) (node (node (lf 1187977) (lf 837748699823554576) (lf 1187977) (lf 1187977)) (node (lf 31339772715033) (lf 1004413777510744084) (lf 31339772715033) (lf 31339772715033)) (node (lf 66527500738601) (lf 1098959680723779604) (lf 66527500738601) (lf 66527500738601)) (lf 3162419)) (node (node (lf 101715094462613) (lf 1116978477548339228) (lf 101715094462613) (lf 101715094462613)) (node (lf 1908873) (lf 1099000916973879352) (lf 1908873) (lf 1908873)) (node (lf 7718199347) (lf 120958627545124) (lf 7718199347) (lf 7718199347)) (lf 3342697)) (node (node (lf 1826959) (lf 1116988373153087534) (lf 1826959) (lf 1826959)) (node (lf 5973254165) (lf 828737101985054728) (lf 5973254165) (lf 5973254165)) (node (lf 1153058410180968632) (lf 909824986230325298) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 981874339434151964))) (node (node (node (lf 22541129293829) (lf 1117010368419266646) (lf 22541129293829) (lf 22541129293829)) (node (lf 92487031319406406267060242) (lf 74773166587912) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 843877) (lf 1044926379994693644) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 14161240211) (lf 8264843990133075312664) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 105015708942372) (lf 136351858475160) (lf 136351858475160)) (node (lf 1925227) (lf 7748461254658811691028) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 3959644179) (lf 1008901980485435432) (lf 3959644179) (lf 3959644179)) (node (lf 7315480645) (lf 127550328922180) (lf 7315480645) (lf 7315480645)) (node (lf 8121131109) (lf 127550328864804) (lf 8121131109) (lf 8121131109)) (lf 3219847)) (node (node (lf 15100813465) (lf 1008919572671742004) (lf 15100813465) (lf 15100813465)) (node (lf 135804116164759) (lf 74771354386440) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 945857082321043512) (lf 2072701) (lf 2072701)) (lf 837765199141748782)))) (node (node (node (node (lf 1106053) (lf 123151745310772) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1080966172667019322) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12765570287405265141786) (lf 909801896486141960) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 974959) (lf 945864778902454340) (lf 974959) (lf 974959))) (node (node (lf 1140957195) (lf 8264825971336519286800) (lf 1140957195) (lf 1140957195)) (node (lf 11363716797751741415444) (lf 105015306240012) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 7852597349) (lf 127550328700940) (lf 7852597349) (lf 7852597349)) (lf 3490073)) (node (node (lf 85772108734596) (lf 819738699360550936) (lf 85772108734596) (lf 85772108734596)) (node (lf 516143) (lf 122606687453222) (lf 516143) (lf 516143)) (node (lf 16175194347) (lf 120956211888148) (lf 16175194347) (lf 16175194347)) (lf 3391829)) (node (node (lf 10537361557) (lf 117653516058664) (lf 10537361557) (lf 10537361557)) (node (lf 1974479) (lf 122610312167506) (lf 1974479) (lf 1974479)) (node (lf 16577880247) (lf 909818389160558630) (lf 16577880247) (lf 16577880247)) (lf 963859940119330832))) (node (node (node (lf 2483101701) (lf 1080966176089964602) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378440740) (lf 1117012562409111616) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 139103322218715) (lf 1044909887589253128) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 127558113624132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892968591) (lf 1080943082922639376) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 7248535564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16040927463) (lf 134155183489036) (lf 16040927463) (lf 16040927463)) (lf 3326245)) (node (node (lf 48929945346069) (lf 927827290380107804) (lf 48929945346069) (lf 48929945346069)) (node (lf 12027736550504854511682) (lf 122607492759602) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1657395039200706664) (lf 1044926379994693668) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3473761)) (node (node (lf 1319063) (lf 1008926169741606952) (lf 1319063) (lf 1319063)) (node (lf 1089990970954113218) (lf 14765514860) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554793) (lf 1098999266498478118) (lf 136905775554793) (lf 136905775554793)) (lf 1008895936929988632))) (node (node (node (lf 10134560903) (lf 136352529055808) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 9150666047623862812768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827031) (lf 101158828146700) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 1098999269451268178) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570207763) (lf 1008885487811166224) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542169) (lf 81370236518420) (lf 35737953542169) (lf 35737953542169)) (node (lf 13282160193960349040680) (lf 747678907909849108) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408183)) (node (node (lf 101715094446217) (lf 927827290380304412) (lf 101715094446217) (lf 101715094446217)) (node (lf 7181295691) (lf 111057050353732) (lf 7181295691) (lf 7181295691)) (node (lf 16443662515) (lf 111055641018404) (lf 16443662515) (lf 16443662515)) (lf 3441009)) (node (node (lf 2214830097) (lf 1116992771199516724) (lf 2214830097) (lf 2214830097)) (node (lf 1531287650483863572) (lf 1044909887320064008) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 8255332443) (lf 1044932977064706098) (lf 8255332443) (lf 8255332443)) (lf 4496719912))) (node (node (node (lf 9740061028098481635332) (lf 1117012567442522202) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1089971177395601554) (lf 909832137216704520) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892581) (lf 97861098684428) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 29139004465171) (lf 819738698689347608) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 122608834625572) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181262891) (lf 828743702544842772) (lf 7181262891) (lf 7181262891)) (lf 3260743)) (node (node (lf 12550643867) (lf 113254932578344) (lf 12550643867) (lf 12550643867)) (node (lf 182526178574404) (lf 14966161476) (lf 182526178574404) (lf 182526178574404)) (node (lf 139104933028069) (lf 134155183489060) (lf 139104933028069) (lf 139104933028069)) (lf 3441021)) (node (node (lf 319523) (lf 1008923970718318644) (lf 319523) (lf 319523)) (node (lf 1108007568553951382) (lf 74774038741000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711438235534573676) (lf 101162318069816) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 981880387217866798)))) (node (node (node (node (lf 1597573) (lf 837769597188259894) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 9150566947541339553850) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 138003542139091) (lf 1044909887320522760) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 1044946171204288580) (lf 2105591) (lf 2105591))) (node (node (lf 1171471) (lf 702640709391581200) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 14965833740) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315693637) (lf 111056580591628) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 5838921751) (lf 963853888912883736) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047669792) (lf 14965833770) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040943823) (lf 120956212051988) (lf 16040943823) (lf 16040943823)) (lf 3424599)) (node (node (lf 121506840682645) (lf 136347495432232) (lf 121506840682645) (lf 121506840682645)) (node (lf 1974417) (lf 122609640243282) (lf 1974417) (lf 1974417)) (node (lf 9150697582724241866934) (lf 1044926379994939430) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116982327450206224))) (node (node (node (lf 4630618117) (lf 117660831105088) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 1135030259721961536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138553499295962) (lf 801722100888010764) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067553) (lf 1099005860212703300) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143082815497) (lf 79169132593168) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 1004393986301149204) (lf 1515577) (lf 1515577)) (node (lf 16040911015) (lf 747678904554389524) (lf 16040911015) (lf 16040911015)) (lf 3424553)) (node (node (lf 48932092846089) (lf 1134992876326158364) (lf 48932092846089) (lf 48932092846089)) (node (lf 98531217821735768159698950) (lf 122607895085112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248952553) (lf 828760191729549348) (lf 17248952553) (lf 17248952553)) (lf 3162467)) (node (node (lf 1269911) (lf 1135030259721961512) (lf 1269911) (lf 1269911)) (node (lf 8929206034056095482002) (lf 1099005865245966440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 101159633616938) (lf 141303956283577) (lf 141303956283577)) (lf 89620667072540))) (node (node (node (lf 13355835527) (lf 981897979403911246) (lf 13355835527) (lf 13355835527)) (node (lf 16107552912) (lf 105012487553032) (lf 16107552912) (lf 16107552912)) (node (lf 1585320401457315872) (lf 127550328438796) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3187075) (lf 134155183489112) (lf 3187075) (lf 3187075))) (node (node (lf 82814444134824463330082835) (lf 8855364976076177129488) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279119897) (lf 105013293449236) (lf 66524279119897) (lf 66524279119897)) (node (lf 136905372803303) (lf 9002758786880050085908) (lf 136905372803303) (lf 136905372803303)) (lf 3440955)) (node (node (lf 828750302635278484) (lf 1080949679992602652) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 120410416439435) (lf 122609640030276) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 127550328700964) (lf 16846315699) (lf 16846315699)) (lf 3539313)) (node (node (lf 4362346521) (lf 113254932676660) (lf 4362346521) (lf 4362346521)) (node (lf 48934106488855) (lf 666607516205088776) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599003) (lf 1044932977064869938) (lf 16980599003) (lf 16980599003)) (lf 4496818216))) (node (node (node (lf 10268778631) (lf 1117024659922944112) (lf 10268778631) (lf 10268778631)) (node (lf 31339638579221) (lf 120959097962504) (lf 31339638579221) (lf 31339638579221)) (node (lf 1876131) (lf 101159633616908) (lf 1876131) (lf 1876131)) (lf 3375377)) (node (node (lf 1946361877) (lf 1008889885857480728) (lf 1946361877) (lf 1946361877)) (node (lf 16845856947) (lf 127556167467044) (lf 16845856947) (lf 16845856947)) (node (lf 7584194667) (lf 81369766592532) (lf 7584194667) (lf 7584194667)) (lf 3293515)) (node (node (lf 12550627467) (lf 131948911951912) (lf 12550627467) (lf 12550627467)) (node (lf 1695823) (lf 1004418178912763974) (lf 1695823) (lf 1695823)) (node (lf 136355885498596) (lf 1044926379994726438) (lf 136355885498596) (lf 136355885498596)) (lf 3383707)) (node (node (lf 1466531) (lf 1080987063388209204) (lf 1466531) (lf 1466531)) (node (lf 8120901719) (lf 747672310840082440) (lf 8120901719) (lf 8120901719)) (node (lf 16980599029) (lf 945857082723811384) (lf 16980599029) (lf 16980599029)) (lf 100066497314868)))) (node (node (node (node (lf 1597575) (lf 963877534855512118) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 1117005965339246656) (lf 31338833174537) (lf 31338833174537)) (node (lf 138003407855819) (lf 945830694444744712) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 120960372588612) (lf 2056439) (lf 2056439))) (node (node (lf 5301739535) (lf 8855139796094808195088) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 115455096930316) (lf 101717107957911) (lf 101717107957911)) (node (lf 6778560549) (lf 115454627168268) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 14429659287) (lf 1116976278525181976) (lf 14429659287) (lf 14429659287)) (node (lf 565315) (lf 105015306387506) (lf 565315) (lf 565315)) (node (lf 16040714415) (lf 1098959680724369428) (lf 16040714415) (lf 16040714415)) (lf 3391835)) (node (node (lf 270363) (lf 1008919572671741992) (lf 270363) (lf 270363)) (node (lf 7718232147) (lf 14967079000) (lf 7718232147) (lf 7718232147)) (node (lf 66528305946681) (lf 909818391442309158) (lf 66528305946681) (lf 66528305946681)) (lf 83567178965016))) (node (node (node (lf 10000343173) (lf 123156241842240) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 9298122896727891165262) (lf 61026049810471) (lf 61026049810471)) (node (lf 138553297944732) (lf 945837291111350284) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 9002956974950468698186) (lf 8658034753) (lf 8658034753))) (node (node (lf 1224996691971784712) (lf 1080943082922737680) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136309) (lf 105013293121556) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076870068535266164902) (lf 945837291111481364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309867)) (node (node (lf 84628054252196339615170568) (lf 927827290380206108) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8486466157489704943750) (lf 122607895248952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679251) (lf 1044932977064558628) (lf 7852679251) (lf 7852679251)) (lf 3342691)) (node (node (lf 1237135) (lf 819750793317351470) (lf 1237135) (lf 1237135)) (node (lf 7852417093) (lf 666607512983797768) (lf 7852417093) (lf 7852417093)) (node (lf 9445854497302812360888) (lf 828760193877082162) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 89620667170844))) (node (node (node (lf 7305658333200028598407) (lf 1135020366734786638) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 63225878454323) (lf 860285394489851912) (lf 63225878454323) (lf 63225878454323)) (node (lf 17248821469) (lf 828753594659684364) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 127558113656936) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 6420169582758764707864) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 122606686879780) (lf 66524279021593) (lf 66524279021593)) (node (lf 16175145189) (lf 801722103438393364) (lf 16175145189) (lf 16175145189)) (lf 3408193)) (node (node (lf 1269787) (lf 8855364982673246896156) (lf 1269787) (lf 1269787)) (node (lf 981897982089117834) (lf 14765514820) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121131123) (lf 115454627168292) (lf 8121131123) (lf 8121131123)) (lf 3449251)) (node (node (lf 6510092321) (lf 131948912050228) (lf 6510092321) (lf 6510092321)) (node (lf 103367511432038939215052822) (lf 9002677715489687502856) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 9003056040948131495986) (lf 16846250203) (lf 16846250203)) (lf 123158389325864))) (node (node (node (lf 1138699) (lf 684626310882066448) (lf 1138699) (lf 1138699)) (node (lf 64324987412501) (lf 1098983321566609416) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892515) (lf 120958627545100) (lf 1892515) (lf 1892515)) (lf 3490065)) (node (node (lf 83417800140907063963435012) (lf 783709901536215064) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1532061) (lf 134155384815652) (lf 1532061) (lf 1532061)) (node (lf 1957999) (lf 1098959680724041748) (lf 1957999) (lf 1957999)) (lf 3490125)) (node (node (lf 1286173) (lf 1008906378532012072) (lf 1286173) (lf 1286173)) (node (lf 13893198023) (lf 122608834936902) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 8560090982201348735014) (lf 8121147479) (lf 8121147479)) (lf 89619861667856)) (node (node (lf 1368103) (lf 1135039055815114804) (lf 1368103) (lf 1368103)) (node (lf 66526426882073) (lf 801715505026449416) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249050845) (lf 101162318233656) (lf 17249050845) (lf 17249050845)) (lf 10939269172))))) (node (node (node (node (node (lf 548871) (lf 117660831105076) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 9150593966940080570422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12691900407449987498008) (lf 828737104132898824) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1056879) (lf 1044936275868319800) (lf 1056879) (lf 1056879))) (node (node (lf 13624369291) (lf 7600743184681767469072) (lf 13624369291) (lf 13624369291)) (node (lf 11363446580124630417428) (lf 12818087948) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1990819) (lf 115454224400396) (lf 1990819) (lf 1990819)) (lf 3408153)) (node (node (lf 85772108734610) (lf 1080947480969248792) (lf 85772108734610) (lf 85772108734610)) (node (lf 532543) (lf 122606687289382) (lf 532543) (lf 532543)) (node (lf 7449960495) (lf 8560235087493820203028) (lf 7449960495) (lf 7449960495)) (lf 3490127)) (node (node (lf 1279039888305635340) (lf 1008908577555300392) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 131405532717255) (lf 1099000918181838922) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 990893084231794726) (lf 16712130775) (lf 16712130775)) (lf 89619861864464))) (node (node (node (lf 7158066364012550996100) (lf 1135007172595253302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1135024762163740736) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956933029675162) (lf 1098953083654438920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 127550328864836) (lf 2023615) (lf 2023615))) (node (node (lf 13892706443) (lf 963849490866176016) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418983) (lf 14765514764) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274535) (lf 134148203937804) (lf 7047274535) (lf 7047274535)) (lf 3227941)) (node (node (lf 14429905047) (lf 9150666008041444212760) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 122607492595762) (lf 1663171) (lf 1663171)) (node (lf 1657386792662171752) (lf 945847186716147748) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375457)) (node (node (lf 188431) (lf 1080981565829988392) (lf 188431) (lf 188431)) (node (lf 120410953375891) (lf 14966161496) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643491687329514818043960) (lf 91266713583654) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 963859940656201752))) (node (node (node (lf 4764803079) (lf 136347495432227) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 9150593984532266614870) (lf 16040452263) (lf 16040452263)) (node (lf 778319) (lf 1098959680723648524) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 120960372637778) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319057) (lf 927820693310537744) (lf 1319057) (lf 1319057)) (node (lf 66524279136297) (lf 945860935041040404) (lf 66524279136297) (lf 66524279136297)) (node (lf 66528037642281) (lf 747678904822841364) (lf 66528037642281) (lf 66528037642281)) (lf 3277107)) (node (node (lf 101715094462601) (lf 1134992876326256668) (lf 101715094462601) (lf 101715094462601)) (node (lf 15570878600) (lf 108864469516356) (lf 15570878600) (lf 15570878600)) (node (lf 16577896691) (lf 1044936275599491108) (lf 16577896691) (lf 16577896691)) (lf 3285391)) (node (node (lf 8191210140627507527822) (lf 1135002771931004974) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7852466197) (lf 74771354189832) (lf 7852466197) (lf 7852466197)) (node (lf 2056315) (lf 945853783786160178) (lf 2056315) (lf 2056315)) (lf 1080953531236483100))) (node (node (node (lf 22541666230281) (lf 1135024766928781398) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213631667) (lf 122604673859592) (lf 133603213631667) (lf 133603213631667)) (node (lf 876645) (lf 91266713174028) (lf 876645) (lf 876645)) (lf 3178761)) (node (node (lf 14161436819) (lf 8855139800492854706200) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475160) (lf 12818350116) (lf 136351858475160) (lf 136351858475160)) (node (lf 7315742795) (lf 828743701202665492) (lf 7315742795) (lf 7315742795)) (lf 3547567)) (node (node (lf 6107389979) (lf 1116988373152940072) (lf 6107389979) (lf 6107389979)) (node (lf 5033730061) (lf 127558314950724) (lf 5033730061) (lf 5033730061)) (node (lf 8121131061) (lf 134148203937828) (lf 8121131061) (lf 8121131061)) (lf 3375485)) (node (node (lf 1008894837687255184) (lf 1080977167783411764) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 135804116066455) (lf 74772696563720) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619436) (lf 101160975892536) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 95668450885678)))) (node (node (node (node (lf 1138821) (lf 123158389325876) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 1116994970222854202) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12765696389844703002650) (lf 945830694041976840) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 909375) (lf 945866977925742660) (lf 909375) (lf 909375))) (node (node (lf 1140957189) (lf 8855121781696298680336) (lf 1140957189) (lf 1140957189)) (node (lf 1499191) (lf 105015708942348) (lf 1499191) (lf 1499191)) (node (lf 7047258181) (lf 7248314380) (lf 7047258181) (lf 7047258181)) (lf 3522841)) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1099000915765919782) (lf 1564859) (lf 1564859)) (node (lf 16175194343) (lf 1044916484390453268) (lf 16175194343) (lf 16175194343)) (lf 3424597)) (node (node (lf 121506572230805) (lf 119852807749672) (lf 121506572230805) (lf 121506572230805)) (node (lf 1695889) (lf 1044957723190165586) (lf 1695889) (lf 1695889)) (node (lf 16577781975) (lf 945847186716393510) (lf 16577781975) (lf 16577781975)) (lf 981874338628845584))) (node (node (node (lf 4630585349) (lf 113260637044800) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 1135026961187029056) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 123709890977949) (lf 1098953083654602760) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 14764834884) (lf 2105473) (lf 2105473))) (node (node (lf 7600842263877932630150) (lf 1116971880478474256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 134153237331980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577798375) (lf 127550597431308) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 31337759285257) (lf 1008892084880736284) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027664488512300269574) (lf 1099000916571226162) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194345) (lf 91266713174052) (lf 16175194345) (lf 16175194345)) (lf 3490145)) (node (node (lf 1319055) (lf 1080983764853276712) (lf 1319055) (lf 1319055)) (node (lf 981902380672499858) (lf 14764834911) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554745) (lf 1044926380263669798) (lf 136905775554745) (lf 136905775554745)) (lf 1008913529116033048))) (node (node (node (lf 11208302727) (lf 138546787123235) (lf 11208302727) (lf 11208302727)) (node (lf 1433745) (lf 9298276037806919712880) (lf 1433745) (lf 1433745)) (node (lf 1827023) (lf 4563697676) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 9003056058540317540434) (lf 17248952545) (lf 17248952545))) (node (node (lf 3422740499) (lf 1080943082922835984) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023605) (lf 122605479329812) (lf 66524816023605) (lf 66524816023605)) (node (lf 13282196222757368004648) (lf 990883187419037716) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424567)) (node (node (lf 101715631349897) (lf 963856087936139292) (lf 101715631349897) (lf 101715631349897)) (node (lf 58829174300683) (lf 122609103093828) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577880275) (lf 115454224400420) (lf 16577880275) (lf 16577880275)) (lf 3457393)) (node (node (lf 4362346525) (lf 1135007169977434164) (lf 4362346525) (lf 4362346525)) (node (lf 1761367) (lf 74774038544392) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 97863783186482) (lf 8255135803) (lf 8255135803)) (lf 100066497314856))) (node (node (node (lf 9740061028098951421958) (lf 1080987066810892384) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1089973376418857106) (lf 945860934235734024) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925349) (lf 120958224842764) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 1946329107) (lf 83567179005976) (lf 1946329107) (lf 1946329107)) (node (lf 11585104751532957843482) (lf 111063492804644) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040943819) (lf 9002839851673342902292) (lf 16040943819) (lf 16040943819)) (lf 3293511)) (node (node (lf 14698127515) (lf 117653515960360) (lf 14698127515) (lf 14698127515)) (node (lf 182523896823820) (lf 134153237332036) (lf 182523896823820) (lf 182523896823820)) (node (lf 1135043461982863588) (lf 127550597431332) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506557)) (node (node (lf 352291) (lf 1080981565829988404) (lf 352291) (lf 352291)) (node (lf 1108007568553853078) (lf 1098953083654012936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711436586065756268) (lf 1098979471933341752) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1080959579020197934)))) (node (node (node (node (lf 1138823) (lf 100066497396790) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 981897974504865856) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510733439131) (lf 74774039003144) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 111057922768964) (lf 2105583) (lf 2105583))) (node (node (lf 1140973579) (lf 702640710196887568) (lf 1140973579) (lf 1140973579)) (node (lf 93696104730989123407855638) (lf 108864469516300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693605) (lf 120959835652108) (lf 7315693605) (lf 7315693605)) (lf 3473693)) (node (node (lf 10268893331) (lf 981868287690801176) (lf 10268893331) (lf 10268893331)) (node (lf 1441222253865320504) (lf 14967078954) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040943791) (lf 1098999265290518548) (lf 16040943791) (lf 16040943791)) (lf 3490135)) (node (node (lf 14832378013) (lf 138546787123240) (lf 14832378013) (lf 14832378013)) (node (lf 131956429406352) (lf 1098993770618060882) (lf 131956429406352) (lf 131956429406352)) (node (lf 2039929) (lf 91266713419814) (lf 2039929) (lf 2039929)) (lf 1134996725959720976))) (node (node (node (lf 2483200005) (lf 119857706909760) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 1117024657037197376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123160135155868) (lf 828743699054886924) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067521) (lf 134148204101700) (lf 8658067521) (lf 8658067521))) (node (node (lf 10035172900632860393480) (lf 927820693310439440) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558581) (lf 122605478952980) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577781959) (lf 801722100888141844) (lf 16577781959) (lf 16577781959)) (lf 3162411)) (node (node (lf 84626873552489231146975240) (lf 783712100559470620) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 14430101703) (lf 1004413779926663224) (lf 14430101703) (lf 14430101703)) (node (lf 1974505) (lf 97861098684452) (lf 1974505) (lf 1974505)) (lf 3195235)) (node (node (lf 1269903) (lf 1117024657037197352) (lf 1269903) (lf 1269903)) (node (lf 5973368901) (lf 1099005867393450088) (lf 5973368901) (lf 5973368901)) (node (lf 136905641238713) (lf 115454224400426) (lf 136905641238713) (lf 136905641238713)) (lf 819744752848519196))) (node (node (node (lf 11208417415) (lf 1008919577168183374) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 122604673597448) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450662432) (lf 7248052236) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195139) (lf 127550597431384) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 9298086833846011674640) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 122605479493652) (lf 35737953443865) (lf 35737953443865)) (node (lf 16175145191) (lf 6789203541226405904404) (lf 16175145191) (lf 16175145191)) (lf 3522875)) (node (node (lf 828746454143238280) (lf 1116978477548437532) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 129206509461643) (lf 12818513988) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 7248314404) (lf 16309182643) (lf 16309182643)) (lf 3252619)) (node (node (lf 6509830169) (lf 117653516058676) (lf 6509830169) (lf 6509830169)) (node (lf 103367511432038939215151174) (lf 7748299118475156291592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980598971) (lf 1098976173398622258) (lf 16980598971) (lf 16980598971)) (lf 13086752808))) (node (node (node (lf 10268778629) (lf 1135039058432458864) (lf 10268778629) (lf 10268778629)) (node (lf 64325255864371) (lf 1044940126038065160) (lf 64325255864371) (lf 64325255864371)) (node (lf 1925351) (lf 909828284765110284) (lf 1925351) (lf 1925351)) (lf 3408145)) (node (node (lf 3556974613) (lf 1080947480969150488) (lf 3556974613) (lf 3556974613)) (node (lf 16845856923) (lf 12818677796) (lf 16845856923) (lf 16845856923)) (node (lf 68727060930661) (lf 120956211724308) (lf 68727060930661) (lf 68727060930661)) (lf 3342667)) (node (node (lf 14698111115) (lf 138546787024936) (lf 14698111115) (lf 14698111115)) (node (lf 12322848423038629232654) (lf 122608834773062) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 138554908754148) (lf 801731997700866086) (lf 138554908754148) (lf 138554908754148)) (lf 3473791)) (node (node (lf 10773348921001831055364) (lf 1117015860944044084) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973401625) (lf 990883186613731336) (lf 5973401625) (lf 5973401625)) (node (lf 16980599005) (lf 990907379091128376) (lf 16980599005) (lf 16980599005)) (lf 100060054863924)))) (node (node (node (node (lf 1204363) (lf 981884785264377910) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 1135020364117164096) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410684874907) (lf 990907375869902856) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1044950569250865220) (lf 2056431) (lf 2056431))) (node (node (lf 5301985295) (lf 79168327188496) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 122609640030220) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443580645) (lf 1098993765584617484) (lf 16443580645) (lf 16443580645)) (lf 3440927)) (node (node (lf 12282159251) (lf 1134990677303099416) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 97862910771250) (lf 581699) (lf 581699)) (node (lf 8855513644349823500462) (lf 91262283989028) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473755)) (node (node (lf 270359) (lf 1080977167783411752) (lf 270359) (lf 270359)) (node (lf 7718264915) (lf 127550328922200) (lf 7718264915) (lf 7718264915)) (node (lf 66527500640313) (lf 9002920926362240368678) (lf 66527500640313) (lf 66527500640313)) (lf 89620398735384))) (node (node (node (lf 9933226117) (lf 123151745310784) (lf 9933226117) (lf 9933226117)) (node (lf 11142112669538808283150) (lf 8855419053356566134862) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138553499295900) (lf 81369766199308) (lf 138553499295900) (lf 138553499295900)) (node (lf 8657969249) (lf 111057922883658) (lf 8657969249) (lf 8657969249))) (node (node (lf 1224996691971768328) (lf 1116971880478572560) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558569) (lf 81370236354580) (lf 35737953558569) (lf 35737953558569)) (node (lf 1908841) (lf 81369766330388) (lf 1908841) (lf 1908841)) (lf 3326251)) (node (node (lf 84628054252200188107210760) (lf 963856087936040988) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1908935) (lf 1044940129259290680) (lf 1908935) (lf 1908935)) (node (lf 7852679219) (lf 97863783039012) (lf 7852679219) (lf 7852679219)) (lf 3178857)) (node (node (lf 1564823) (lf 95661807009838) (lf 1564823) (lf 1564823)) (node (lf 5570600981) (lf 74769206706184) (lf 5570600981) (lf 5570600981)) (node (lf 1153058410315284664) (lf 990893085037101106) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 107212853215260))) (node (node (node (lf 1122313) (lf 1008923975214694486) (lf 1122313) (lf 1122313)) (node (lf 32439284424723) (lf 860288693024784392) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101304993) (lf 91264028819468) (lf 15101304993) (lf 15101304993)) (node (lf 3293443) (lf 134155183489132) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 702645108243398680) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297241) (lf 12818137124) (lf 136901614297241) (lf 136901614297241)) (node (lf 16712016101) (lf 8560090972305744085012) (lf 16712016101) (lf 16712016101)) (lf 3440961)) (node (node (lf 1946378259) (lf 9298086840443081441308) (lf 1946378259) (lf 1946378259)) (node (lf 1053955576127045770) (lf 14764728388) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389566579) (lf 120960372588580) (lf 8389566579) (lf 8389566579)) (lf 3506553)) (node (node (lf 10805813401) (lf 136347495432244) (lf 10805813401) (lf 10805813401)) (node (lf 103367511432038389123694614) (lf 747672307484622856) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846250171) (lf 1098976173398786098) (lf 16846250171) (lf 16846250171)) (lf 131952334995496))) (node (node (node (lf 2885787659) (lf 684626311687372816) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 1099000913752653832) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990891) (lf 1044936275599491084) (lf 1990891) (lf 1990891)) (lf 3522833)) (node (node (lf 86321931657363) (lf 819738698689445912) (lf 86321931657363) (lf 86321931657363)) (node (lf 2072763) (lf 105014501081126) (lf 2072763) (lf 2072763)) (node (lf 7584211051) (lf 7748542319452104507412) (lf 7584211051) (lf 7584211051)) (lf 3359055)) (node (node (lf 18143888187405) (lf 1080963973643681832) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040714443) (lf 1099000917913403462) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 801732000385220646) (lf 8121147447) (lf 8121147447)) (lf 783715955024183312)) (node (node (lf 30239724216359) (lf 1135043453861691444) (lf 30239724216359) (lf 30239724216359)) (node (lf 8120967257) (lf 801715506368626696) (lf 8120967257) (lf 8120967257)) (node (lf 16980549853) (lf 1098979471933505592) (lf 16980549853) (lf 16980549853)) (lf 4496818228))))) (node (node (node (node (node (lf 548883) (lf 123151745187875) (lf 548883) (lf 548883)) (node (lf 88859811120682653817520134) (lf 981886979388473402) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1794139) (lf 8560117987306438590472) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 1098979471933669432) (lf 1007735) (lf 1007735))) (node (node (lf 111061010333835) (lf 7895891089861657165840) (lf 111061010333835) (lf 111061010333835)) (node (lf 11363716797751741530148) (lf 105014500835340) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8929278100447367282850) (lf 5906137100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537)) (node (node (lf 83572884127876) (lf 1116976278525083672) (lf 83572884127876) (lf 83572884127876)) (node (lf 516155) (lf 1044957720237375526) (lf 516155) (lf 516155)) (node (lf 7449927727) (lf 945837292856688660) (lf 7449927727) (lf 7449927727)) (lf 3539279)) (node (node (lf 1279038238836817932) (lf 1080966172666970152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8781650092016033906830) (lf 115455096979538) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 8560118003799113007142) (lf 16712130743) (lf 16712130743)) (lf 107212047908880))) (node (node (node (lf 872488965) (lf 107214866481210) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 1008926169741606976) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956933029609626) (lf 1044956068956667912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 7248478276) (lf 1958111) (lf 1958111))) (node (node (lf 11745222791) (lf 981863889644093456) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 14764728332) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986798631) (lf 127558113624076) (lf 7986798631) (lf 7986798631)) (lf 3260709)) (node (node (lf 7896026202252887867526) (lf 819740897712603164) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728707) (lf 1044940128856637490) (lf 1728707) (lf 1728707)) (node (lf 1657395039200723052) (lf 91265370996772) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408225)) (node (node (lf 86441664369572614215221262) (lf 1117010363385823272) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605092909203) (lf 134155384815704) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445145505848) (lf 1098969576328855590) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 963877532842246168))) (node (node (node (lf 4765048839) (lf 136350381572160) (lf 4765048839) (lf 4765048839)) (node (lf 16040452239) (lf 9298239994716249522262) (lf 16040452239) (lf 16040452239)) (node (lf 1843423) (lf 91262015537164) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 115455969394770) (lf 17249050849) (lf 17249050849))) (node (node (lf 1204243) (lf 963849490866372624) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 945837291984273428) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282196226605860044900) (lf 6567788569145960087572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424565)) (node (node (lf 88520954912905) (lf 819740898383806492) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663051) (lf 108858027065412) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 101162317971492) (lf 16846332147) (lf 16846332147)) (lf 3375473)) (node (node (lf 1318945) (lf 100059853537332) (lf 1318945) (lf 1318945)) (node (lf 7852302357) (lf 909801896485683208) (lf 7852302357) (lf 7852302357)) (node (lf 8389615707) (lf 97862441009202) (lf 8389615707) (lf 8389615707)) (lf 1134996726765027356))) (node (node (node (lf 9739988966106397196292) (lf 1008926176385433690) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837769598262853778) (lf 891817738707189768) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 876647) (lf 1098969576328445964) (lf 876647) (lf 876647)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 9150287705672744402968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513944) (lf 6375899172) (lf 16644513944) (lf 16644513944)) (node (lf 7315742763) (lf 990893083023835156) (lf 7315742763) (lf 7315742763)) (lf 3162439)) (node (node (lf 10537361555) (lf 100059182432296) (lf 10537361555) (lf 10537361555)) (node (lf 7315480589) (lf 12818677828) (lf 7315480589) (lf 7315480589)) (node (lf 8389566517) (lf 127558113624100) (lf 8389566517) (lf 8389566517)) (lf 3391869)) (node (node (lf 1335331) (lf 1117005965339246644) (lf 1335331) (lf 1335331)) (node (lf 1108007568553951430) (lf 120955406155784) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227619436) (lf 120958627643448) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 107214061174830)))) (node (node (node (node (lf 1204357) (lf 138549404860468) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1135009369000771642) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12765696389844702937114) (lf 74772696825864) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 115457138689183988937637950) (lf 111056580591684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946296333) (lf 9150269686876188377104) (lf 1946296333) (lf 1946296333)) (node (lf 31339772796967) (lf 12818350092) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258149) (lf 134148203773964) (lf 7047258149) (lf 7047258149)) (lf 3375389)) (node (node (lf 3691192343) (lf 837753097870065688) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 12818350122) (lf 1564855) (lf 1564855)) (node (lf 16175194319) (lf 81371108933652) (lf 16175194319) (lf 16175194319)) (lf 3539285)) (node (node (lf 14832345243) (lf 123151745286184) (lf 14832345243) (lf 14832345243)) (node (lf 1974497) (lf 115461539594322) (lf 1974497) (lf 1974497)) (node (lf 16577781943) (lf 91265371242534) (lf 16577781943) (lf 16577781943)) (lf 1008895936393117712))) (node (node (node (lf 1409392645) (lf 113262784528448) (lf 1409392645) (lf 1409392645)) (node (lf 32438747488267) (lf 1080987063388209216) (lf 32438747488267) (lf 32438747488267)) (node (lf 139103053766813) (lf 81366276538380) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 134155183489092) (lf 8658067577) (lf 8658067577))) (node (node (lf 1187857) (lf 1134986279256391696) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 134148203995148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638257831) (lf 1099005860212703244) (lf 15638257831) (lf 15638257831)) (lf 3211559)) (node (node (lf 48929945329673) (lf 1080949679992406044) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027736546106338197510) (lf 105015709040696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194345) (lf 1098969576328445988) (lf 16175194345) (lf 16175194345)) (lf 3514795)) (node (node (lf 1564833) (lf 1080987063388209192) (lf 1564833) (lf 1564833)) (node (lf 1089988771729391762) (lf 134155385667700) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456441) (lf 1098969576329019430) (lf 136905775456441) (lf 136905775456441)) (lf 1116999920173121560))) (node (node (node (lf 13355786375) (lf 138549404860480) (lf 13355786375) (lf 13355786375)) (node (lf 1974447) (lf 105012487356424) (lf 1974447) (lf 1974447)) (node (lf 1843297) (lf 111055640756236) (lf 1843297) (lf 1843297)) (node (lf 1157563659344281824) (lf 1098993765584830546) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 5570256915) (lf 1116971880478670864) (lf 5570256915) (lf 5570256915)) (node (lf 31339638497305) (lf 122610311659540) (lf 31339638497305) (lf 31339638497305)) (node (lf 13282196226605860044840) (lf 8560036929110215540756) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506487)) (node (node (lf 6789122479188201341064) (lf 981870486714056732) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99740291233317385788735498) (lf 115461539381316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 5906137124) (lf 16577880243) (lf 16577880243)) (lf 3482023)) (node (node (lf 6509830173) (lf 102258876825652) (lf 6509830173) (lf 6509830173)) (node (lf 48934106587207) (lf 666607514057605128) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 1098976173398458418) (lf 16980599027) (lf 16980599027)) (lf 4295295011))) (node (node (node (lf 9740061028098951421956) (lf 1117015863829921888) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8929061901273685835922) (lf 1004418174752014344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990885) (lf 1044932977064558604) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 3556941843) (lf 927825091356852248) (lf 3556941843) (lf 3556941843)) (node (lf 94905178124557991190806554) (lf 122609640030244) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16846250187) (lf 909808493555908628) (lf 16846250187) (lf 16846250187)) (lf 3342663)) (node (node (lf 12550627475) (lf 119852807651368) (lf 12550627475) (lf 12550627475)) (node (lf 182526178574348) (lf 134148203995204) (lf 182526178574348) (lf 182526178574348)) (node (lf 1135043461982863588) (lf 1099005860212703268) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539325)) (node (node (lf 417827) (lf 1117012562409111604) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 6789149491433807593480) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711438235534524524) (lf 990902981044551736) (lf 1711438235534524524) (lf 1711438235534524524)) (lf 1116988376039227438)))) (node (node (node (node (lf 1204359) (lf 107214598045750) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1008919572671742016) (lf 22542605918217) (lf 22542605918217)) (node (lf 138003542139083) (lf 1098953083654275080) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105567) (lf 1098989367538040900) (lf 2105567) (lf 2105567))) (node (node (lf 1140973575) (lf 702640711002193936) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 122608834625548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564549) (lf 1044946171204288524) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 10268893319) (lf 1008889885857677336) (lf 10268893319) (lf 10268893319)) (node (lf 11806492703664705568800) (lf 1004403883919212594) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911055) (lf 1044916484659019796) (lf 16040911055) (lf 16040911055)) (lf 3277145)) (node (node (lf 14832345237) (lf 963883575726948392) (lf 14832345237) (lf 14832345237)) (node (lf 1728595) (lf 1099000918718709842) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 1098969576328691750) (lf 66528306077785) (lf 66528306077785)) (lf 783715955561054232))) (node (node (node (lf 4630683653) (lf 119859854393408) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 1135039055815114816) (lf 1433647) (lf 1433647)) (node (lf 1135030266232520860) (lf 81368424022028) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 108858899628102) (lf 8658034801) (lf 8658034801))) (node (node (lf 1224988445433233416) (lf 963849490866274320) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772813353) (lf 1004400583371014164) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577781927) (lf 828743699055018004) (lf 16577781927) (lf 16577781927)) (lf 3195179)) (node (node (lf 84628054144109948558278664) (lf 819740897712701468) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 15503909063) (lf 1004418177973239864) (lf 15503909063) (lf 15503909063)) (node (lf 2105585) (lf 97862440861732) (lf 2105585) (lf 2105585)) (lf 3260771)) (node (node (lf 1564827) (lf 1135039055815114792) (lf 1564827) (lf 1564827)) (node (lf 7852466259) (lf 134148204101727) (lf 7852466259) (lf 7852466259)) (node (lf 141303956185273) (lf 7248314410) (lf 141303956185273) (lf 141303956185273)) (lf 837759151358033948))) (node (node (node (lf 13355901063) (lf 1080977171206242382) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 1004393985495842824) (lf 32439284441139) (lf 32439284441139)) (node (lf 1585337444088922144) (lf 134148203511820) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3219847) (lf 1099005860212703320) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 9298122862643030704144) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 1098983322371915796) (lf 66524816023593) (lf 66524816023593)) (node (lf 16712016103) (lf 801722102096216084) (lf 16712016103) (lf 16712016103)) (lf 3350935)) (node (node (lf 828750302635278472) (lf 1134992876326354972) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 129207314768011) (lf 6376063044) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224480056519836713138) (lf 134148203773988) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3408249)) (node (node (lf 4362346513) (lf 119852807749684) (lf 4362346513) (lf 4362346513)) (node (lf 103366625961301253300994070) (lf 666607517547266056) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315739) (lf 120958225317938) (lf 16846315739) (lf 16846315739)) (lf 117660831105064))) (node (node (node (lf 10268844169) (lf 1135043458626453624) (lf 10268844169) (lf 10268844169)) (node (lf 29140480991253) (lf 105012488142856) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990887) (lf 945857082320945164) (lf 1990887) (lf 1990887)) (lf 3440913)) (node (node (lf 3557007381) (lf 1116976278524985368) (lf 3557007381) (lf 3557007381)) (node (lf 138001260109979) (lf 14966161444) (lf 138001260109979) (lf 138001260109979)) (node (lf 7584194661) (lf 1044916484390289428) (lf 7584194661) (lf 7584194661)) (lf 3375437)) (node (node (lf 14698373275) (lf 100059853537320) (lf 14698373275) (lf 14698373275)) (node (lf 12322920488879339945998) (lf 122610312069190) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138555110105316) (lf 801731999043043366) (lf 138555110105316) (lf 138555110105316)) (lf 10939293748)) (node (node (lf 88255274414891845003001860) (lf 1135030259721961524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 66526963769431) (lf 8560036922513145774088) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719069) (lf 945857084065988664) (lf 141304224719069) (lf 141304224719069)) (lf 102265520603188)))) (node (node (node (node (lf 1335435) (lf 1008906383028650038) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 1008923970718318656) (lf 57727112241161) (lf 57727112241161)) (node (lf 138003407790235) (lf 9002956938666584981512) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 115455969345604) (lf 2056383) (lf 2056383))) (node (node (lf 9731956875) (lf 819734300642836496) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 12818513932) (lf 101717107859607) (lf 101717107859607)) (node (lf 16376463589) (lf 14764670988) (lf 16376463589) (lf 16376463589)) (lf 3522847)) (node (node (lf 14429642899) (lf 8265105198911463276568) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 122607492431922) (lf 614467) (lf 614467)) (node (lf 1974385) (lf 801731996492808228) (lf 1974385) (lf 1974385)) (lf 3490139)) (node (node (lf 270351) (lf 1117005965339246632) (lf 270351) (lf 270351)) (node (lf 6107586579) (lf 127558314950744) (lf 6107586579) (lf 6107586579)) (node (lf 113643749955258445950943320) (lf 990907377883168806) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 83567380529176))) (node (node (node (lf 1105927) (lf 123158389325888) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 9298140911126400680014) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 794719) (lf 120956211331084) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 120959835930698) (lf 8657969217) (lf 8657969217))) (node (node (lf 9731956873) (lf 1134986279256490000) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558553) (lf 122605479165972) (lf 35737953558553) (lf 35737953558553)) (node (lf 62129454243881) (lf 1044916484390027284) (lf 62129454243881) (lf 62129454243881)) (lf 3359023)) (node (node (lf 84628054252200188107194376) (lf 1008892084880834588) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1630345) (lf 105015709368376) (lf 1630345) (lf 1630345)) (node (lf 7986896947) (lf 101159633616932) (lf 7986896947) (lf 7986896947)) (lf 3211625)) (node (node (lf 1826967) (lf 1008901980485484590) (lf 1826967) (lf 1826967)) (node (lf 7852417045) (lf 747672307484426248) (lf 7852417045) (lf 7852417045)) (node (lf 1121531563521933496) (lf 828760195219259442) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 927831143905607708))) (node (node (node (lf 22541129293831) (lf 1008923977362178134) (lf 22541129293831) (lf 22541129293831)) (node (lf 63225878437907) (lf 1004403881100640264) (lf 63225878437907) (lf 63225878437907)) (node (lf 141302345474209) (lf 909818389160312844) (lf 141302345474209) (lf 141302345474209)) (node (lf 3318163) (lf 1099005860212736104) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 6715317487938654404632) (lf 14161207443) (lf 14161207443)) (node (lf 12416630936) (lf 105015306240036) (lf 12416630936) (lf 12416630936)) (node (lf 16712081641) (lf 801722104780570644) (lf 16712081641) (lf 16712081641)) (lf 3473729)) (node (node (lf 3959660571) (lf 95661806960680) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173196812426) (lf 14967078980) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389599349) (lf 1098993765584617508) (lf 8389599349) (lf 8389599349)) (lf 3539321)) (node (node (lf 15100813469) (lf 138546787123252) (lf 15100813469) (lf 15100813469)) (node (lf 135804116164807) (lf 801715503818375176) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 891813885987291192) (lf 16846119099) (lf 16846119099)) (lf 95668450787374))) (node (node (node (lf 2885902347) (lf 6715299469142098378768) (lf 2885902347) (lf 2885902347)) (node (lf 64325255864357) (lf 105013292728332) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925315) (lf 101162317971468) (lf 1925315) (lf 1925315)) (lf 3424531)) (node (node (lf 86321931657349) (lf 83567179104280) (lf 86321931657349) (lf 86321931657349)) (node (lf 16980074653) (lf 91265841004582) (lf 16980074653) (lf 16980074653)) (node (lf 7584211047) (lf 909808495837659156) (lf 7584211047) (lf 7584211047)) (lf 3408207)) (node (node (lf 10477894764999764770828) (lf 1116992771199516712) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13893197967) (lf 1004418179181199434) (lf 13893197967) (lf 13893197967)) (node (lf 7986667575) (lf 9002812839971183280166) (lf 7986667575) (lf 7986667575)) (lf 89619861766160)) (node (node (lf 25841275035655) (lf 1008906378532094006) (lf 25841275035655) (lf 25841275035655)) (node (lf 6510288921) (lf 801715507710803976) (lf 6510288921) (lf 6510288921)) (node (lf 1153060609606975708) (lf 1044956072177893432) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 13086752820))))))
set_option maxRecDepth 524288 in
private def p25534 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaaa157c30f055d0ac618782b087570c9c1d542f9861a0be2108c1f1042108360f8820c842707c4109426783e6099a135c1f304d50ece19383b2875b0c9c1d6420b83e2082a1f7c44b07dd0fb622583ec87d7112c1f542a9861e0aa2156c30f055909be0f9826e84d307cc134426d83e609b219dc32306750d76192835c86bf0c941af43b1864e0ec21f3c44b07cd0fa622583e888c3111c2304429889210a2212c4490849108e2248422884f11242134f5186463d42679c2dd19e53c561938f148d4f112c3534ea783e63a9a74ac30f1d293a1e0f88e869ec712742b74f61832e04127afc7290d0f1d6c3434f5d9cd208442578344841f12e41074d8f9b1e334c6d383c31b2d3d6e24e84e11eb311dc2b746b38eb61aca38ac72f0e291b363ad86cc9eaf014470c8ebe9eab078c0ab4f5382ea042a2eac04d0ba90926315824903893d4602c84b90675386605380a30049340623c801b1d7d33ce187858702320ab222ac43f0c821152678ccf3076e0f141e08cf099e734041df83bb19e5340668083c71c310ebe19383ae9b1f3d446c783c719953d461e283c119913cb608d8f2c9e9f07340af81829e9b0efc70d4f4b878e0efc70e4f398c720ff479c8f49839e1cc40c186998dca1a627a3c1db1e4d3d160b285cd073210327a1c3fd07e6287a22cc43f08b13d061fe83f31345247e20083fd07e6247a285c50d0a16121a79fc30f02320aa279ec43f0c723bbc2cf8f3b8e521d663ad87589e7310fc0e784549e6f3cdc79c88ed058223aa79cc2d9058e25da79bc2db058a0b5c4854f35895e1382799c04d007601e264cc36306d23262710ccfb1c520ee47104f319a2a38bc1de8e4a9e5f184c30d85fe875f15541d74f2d8896163419b83ec9e572b645cb83bd16e10ebe07283ae9e530d141bd833a9e4f10fc32084551d5e0c62205c1610732102a792c44703c6191c2304f2383c61182790c4e700fa11a4119873b0d7b1b5c35e4f1f81b60ec278ec013003601e278dc03b02063c6600b80789e2f01341084f158892112c1d54f13896e12cc315426183de0982788c3b9077a303a787c32701b60eba755c6451d553c3619383ae9e1701ac784c7410cd71c8c3354f0783c2055a378c1f1095e083235fc6f10d7d129e04c82408523129c29f829108d2081c331873a9e0b18bc2b085e8995312342664c958a3214542434c8983da01f411a49ef868a0e0419d49cb93f227bc77689fc921b325464483631951241e48689071e0a271c16c89ca9e0b0afc16389dc920f243448388fd058223fa781c61b0c221702780c6310bd13bfe08d83ea9dfb0c342a3854b05f138b61b28e2c9df706a40d981509df306a40d981569def14cc297862a9deb07cc08b80dd042211dc1354ef38bfa15c2734c4b91cd13bc607b81829ddf0ff422a4eed8c62171c27c85eb0a4e3bae3b387690e913ba631a83169dcf10fc31e84569dcb125427381ed00fa3a5c11986b50d413b8e76186430c553b86191844d08960cea76fc5af0b6e18aa76ec08104651b0e3b086c29db73b6c110821b1a453b6e6c082171a7d05660ac8499092a38d20accd550922355a0aac1550356056276cc0e507650a5618482949cc30c147304ed78646014c055833a841f07c402c8245041d3b5614c8e689da705b40b4835a9da31b64767c7730d7d3b3621f845703023b2e39386918ed21a42764c11b02ad3b1e2948ec58de21bf2761c5d10b9e121a760c4ed0a393afe0f8820e9cd307c47344ebd89de0d741ac801f0bae121a75dc49d0b6a138275cc1a301713ade0b0840e9d6b140c2944eb38a0607f41204eb1887e076c73084571d5f1b84396c72f0e593ab62e6816505d53aae285862a9d53112418685df0c553a9e2aa80e504d53a9624781f69d4712a402383309d43085c0fa8e9f80d21d8e35186678ec6199a74ec1e90d421cf40fb856509993a6e25e83448bab01641a245c38baa18aa2dfc5c30c2616fa388c6450bfd1a0e38887730d053a6611281f49d2f07a401881f89bf707740a94c799bca37ec1b48c789d2b164409282ac9d27051c0a081c49d23154c2ef826c9d1f126414181f88d4f164409283ea8d031a9c3a286809d1b16ac2d8862a9d1704442bd813d0b4e3a26345872f0eb9042e2e98424820b042c00781049d0f12bc14f805504213a16742814902013a1606a81c50286040206ac0d701aa0712733c44d0a360e1a358c1f31ccd198e33186b08ddb1c8c37646f18ee61d1a373c7610de1194e32986e69d071b9c3b0873c8d6b1d8435a4e81803a042239fc11b03891b16251832e8caf195c39f465b8cb61b12374c6570dd139fe016802b1cfb009c62646af8ec61aba379c0d90211197e32f86f29cf71abc3b186b68d5b1d843564e7983aa10fc03284571cef02f473ac72b0cf31d3c33c4e73823e048c0124e71824204740124e6f822e04540124e6d8ba605b42124e6b813202ea734c05904210c6618283188aef036413545718aee11bc2b8497f9cd20b3415a82c912fd39a67348a03056e264a734c2bb05a225da486c90d1cd20b4c15d890a9cd3243450182b91235243616682b505962432490c3ff07fa0fc44904e6781b2152c1354def9bce0d946f74e6583ba04640ab4df19cca37c41b48de09ccb0d9c1b28dea83eb07a40fa4e63876a340a64fce5106d2327a730c1db062d) (q (ReplayFast.packedGroup 6 0x40de07881c9030540d60e78fd2a067171c2f54e9184da3a442aa8424a063154c21247038e061caa817c2571d5940b606c8266a05704941f650299e023da47b2502782360fb2812c45920473da42f44f9f8c663e7a810c327064a108a80fc57f0529407600b8100834f069c383501b9eee02ea509c5c90b8e284a80cc6990309272e0af85c913960612755c72b0c123aaa80bc11b1d9940560b0840ca027195c3995011846a010c32e86ba9f6b03ac7da500f8076012c012500d809601e2805c11902a54026236847d0ae53f667ec8376a00f12742b950058e361c9a801c6d7081d40060e88fff80ca02ea7fec3191ff706147fcc6970dc13fde04d80b89feb147c12946598cb619627f9c16702d200927f8c5491e1d3fbe0e282a304953fb638d86fe9f8b0194088813d1f8a02ea7f5c4591ebe04fa7f4cfd11ec93f9e1a486fd06ed3f962c4862a9fc70d247f0c50906ed153e2a7862a9fbf13347eec6570d453f6e35081f89fb33ddc05c4fd7813202e27eac62104953f4e31984569fa31cac39c86790e4a3b3c04c85031d6a129c10f80ba8e7f112c39f4fcf8c6a3f3618c85eb1f971cdc36d4fc981fe03f40124fc788b23d7c09e4faf8c7e3eba7e2c6870ced3f0e0d18fb09f8339d422c4fbf8b9a0d242074fbd8d1604f27ddc09d06f13ee60e68f449f6f177c2144fb582ba060a7d9c11905593e262808f889f630c647ca80b89f5f279c3a985269f2713e431881610b8e0d242f58f93081d272e2f586998d321dba45ec8bd13953eb60c28f6f01713eae0b2840e9f53065c0aa8f8b9f1605427d3c1ad037605427d2c119055d3e8e0268ebe9f431a5c3674f9f9ed6115a7cec4af1d7d22f61c788bc9f37044409e49fd8c6a0c624fcc16d084d277628083769287171c20748bd9396250c31689f90c8e27f44ee84f9072222f40eb83190db61b7c39b87391f313e4e36b876c93eb026c28080bb044a14a2295c0f30305149629586050a49279e0e68ef49287250c4e5cf9313e9250e4fc89cb13ce0c044a149e7872222f40e5808f13ce19e436f89dd1deb18fc18c49cb93963bd27ccc5eb0c12149a7cbc0bb1f2b19ec3704f9393ba3e460ed8f449f1f190418c4ecb9d9606127a2c6411e893e360aa8f8b82320b827c4c09b06ed3e1e33c80ba9f0b1ce42944f83830a3b2c22b49e78712279c05c47538dc61d4a7c0c6910d091a2e34586e09eff0e642064f7d8a0214a27bdc4571ef31cb43a84f778dfa19ca7bac50904813dce2578f169ee302ec77485289edf19e434a4f6d8376055a7b5c5eb1ed31cdc3934f679eca3d7673a80ba9eaf1cdc2f54ef593fa3bd44a149e78136279a4e5c1df13953d1618c86e10e5a115a794c6bd0d39012e024804b03893c8632e869a939711841c4838f085a272a75cceb9030939de73b8f649deb0e241c7839113ce27e445e809b0a02023c27c863103963bbe05c85271dd319f43a94edd802a01e2766c33507d93af62e3873a9d6f026c05d4eb18c661162755c7390a4d272e4f389f90a02272a752c0e50aaa09b2750c00b002e042274ec4971d39092618882489d1f0c947944e8b83da3c82735c1f11eb90a460f582909c5b073c7664e2180563a823bac3fb1d151dce0f88f568ee333c4710440b8882102a3b4c6391ddd1d9e1828eb08ec311047a2475b86ce38b23aac5d11d55129e18584a68e9f046477a474d860a3ba23a2c4eb1db91cee2208eb68d8b0c74362472f806a3a3a391c1e91d491c7e1928ebc847f0c2c11f423583da08d2119c1ed04650d3e18f834e8dcb075c7354457887e115a195c31d06550cc618e8330852f0c2414b420783d6081a102c1eb040909061858240847b0c2c11e429386120a4a0fbc1e903ed07e60f481f884c707bc1314317860a0c5a18ac30506290c4e1828312865b0c74196432f863a0cba199c31d06650e8e19083a2881f11042074377888a0dda204c4410811069e37281a68dc71b9437146d58dca1b52346c6e50d1919f6372867c8d2f1cbc34b46fb8e5e1bea382c72f0e091b5e397871e8cf71cbc33d468b8e5e1a2a004c6d700111aae36b86aa8cbb1c8c32e46718e4619c239cc74f0e991c0e3a7870281a71d6c069470d8eb61c32363c75b0d8d1c4e3ad87128e6f1da43b3471b8ed21c6a385c7690e151be63b486f88e6b1dcc39a46618ee6198238cc7730e311bf63b986fc8da31dcc36846c98ee61b2238bc7450e2d19be3aa866e8d3f1d8434f46518ec21942384c7610e11183e3ba860e8e6b1dc430744698e6e11a2399c73508d11a7e39984688d3b1cec234469b8e7211a20d3c69f034d19fe34e81a68cc31a6c0d340d38cfe034a004c6610011197632e80088cb3196400446558caa0022328c65100110bbe18382ee85d70c1c17542ed860e0bb2206c44108190f5622183d487b3110c1ec43dd88860f721ebc44307ad0f6e22183da86eb11141ba4379888a0de2228c43f08a1114e21f84529cc70f0c7314f5388923d4a22ac1db08a9042e224810a9e47111c7914f1783e23c5a77fc44b1dfd3c7e1938f1e9dab12e476a4f6583b23b9a730c6411cc13b4e1928ed29db3155476c4e97892a3a5a748c1f31d213ab61838eac9d470c747514e6d885e39b2125c31104950e1e2268386884311242104361864a0d821adc32506b50d6619283588aef07cc2bb42ab861e) (ReplayFast.packedGroup 6 0x42fe23e83b2a17b036485dc54b04d942e606c8106a16f152c2ba50b5888e1124859c1970bfa10da858c1cf215f429c22b40cb819614ec79050ad878e0ef45da907f171942ae8518316a15318f47b290a79ef214a2852c63f0629428e7c286dea1433f2c2f4509fa11a01ba84ec3b5210a2a7284dc04d0076052c84cc0c300f1425e06d83b2a1170f0c551508588961124839507f8a923c52839c0db075941c61938ed8952f2a5c7a88a889ffb191c21890509f87023c0e586311f863ff2837c43f0abe1da479d85a2a07319242e045c38c8a170a7fac59d043a13327eec04704092f462578bb0979f2f4413c827b179d2f465e8828317bd3f1e1c7843c9ddf3f740fa4e9d886610f40b684289953128c022832e9767139c6444bb1853208425cac4a520712e3e14c826a970316447e34b61802a0d725a7c03100562f1253ac1ef061e086410b82df05c2052c2da8a74968b2a94576c30d032e2bb2594c549164f104478f4a7f94fe2a3a590c2610d861a8253fca7f07862a7a584c1cd1ff92bb62fe830295bf04bc035475f8dc61d7a56ec63b0b461d7c3718316869711b41a54ad78d5a0812562c30d061e40b254ac4f91ddd2a1e186830f205a2a1c83f830d061e2a5456283bb20fa2b5a54aca87078e41fc186830f04d2152c1de8b94950f41fc5a78255061a0c3c8168bb3077e2aea535c31104a5299e25184ca94c3152478641ef950e42240f74a5b80fa2c3a52cc6ed0d3507be0f78a5394a6123c2468ae494a72d8424d8af283df07bc543467f8d9a19fa391c111121a1ba674481388d8b147c265452188220eaa279d07312cd0d2e23e856e863704a4654426f8016005c0834213861e41c20f7c26f03de084c18d834b15e609e4593434b84261564187834b15be09d48388ae28697084c845830f062209e42908b2086372b9413c8b1a83df422c18881ef168a2d8457284a320de29840228225005607dc35486a30cd6195c0348ff5099507be137908b0dd22a545aa84f315ea299c251853d03de0c6c02282250e46194c34f832f07760dcc1a58bab171e2e04208908489e72d54251853d03de0c6c187831109e641bc52980450416083400a847515ba139c1b1869b15da1bb4535835c89e714f4279822520de1b142738a588dd31ba41098b268dd3084c52d44f3807207a4251831b03ee3a7435186571612132c2ad84f30d3d09be186830f06221ba45d88a5b1652005c137847704192ca618783110415296e845830f06222c6c5908adf0a432ca41058039009a296c112852084270c34187831104d2099c23b801704252ece186830f16da41f458d4bb1861a0c3c5d9907d164d1ba63748b7996c22d565d88369155129ce0848a6d860215d2535c373065d1ba65aa86e920de2982374c6e914cf41bc53b46e98dd2139c5bc46e986c6299c36285430dd1299e8378a6a8dd30c3c188820b041a41bc00a847514da0d7c2088a728d8b0d8c18d909703de1ccc374908b061e0c44105820d20de00fc00a847514ce29ac1ae83730d89425e845830f062212842518213009a299a5bcd06f14b12d565aa822521292d568458b55168a2a565bc908b06d22a525aacb55212b2b947eccaf506d22a125aac4a3008a00ac7ec81f50d421aa435186530cd6195c198806b099a0fec5aa4fd980564254290c36906c607d425180450d421aa435186530cd6195c362806b00d2132c0e8809b0a423f6284ac02b094601140fa86a90d4619ac32b806b099a10045d047238056128c022830f0cca1a8439e806b0e46133409482d30b2a0b8c59f5013a0261332849cfdd09954246273869ea11f123c7ef8722a11b1d8c0fa508b861e0c4425c80590425422618783110de1421e26f85b8a10b0c3c188835906b611d400a8212a107128c1955081882210ca83fc30d061e03942aa826ea0fb152c13446a58cde1a9283dc549200d41e62cb88bc995316541714b09894632a257ec0db020d2a1e5438b0906d22bf2838d07105c13fd60578ff4a0ef0c4406190758a6a094a839d073057a0b0c47f507391d20afc4b450718c3218942dc506f861e0c44836c04d041541ae2818526a0d30c1c2e48734a0cf18fc7d8c1d71f610fbe1d383ee9c730c9c4178833106e0e641a48e388a9f154c2a745eb8b9217aa832c08f03960612831c1e30236118430983ec9fc302747f0506182360542811d0231fa5417e0158221093209fc82ec06b0ec607da82dc1390d0e1ca422c505982ee177c21250258c664092050c64b0b79027e04f80a10049415e3259050a0ab3e5418b50538b1e0ac2828c1df08c1413e0ec8ff6a09b076422c42978afe044c14b46d38d9a1b4a7b4cf690bdd412e28085269d973b2c22c5049a09238142cd8e5ea093165c2ce8e069efb13147be4fc7824a0fba71fc1d51f8d38460ea813c921b15ec2d1475b921a1d6c70883691c7d38f607180df0389328e71e8ca306ca389a64fcc9f1c45411e31c81d508063f1a508c5c90b8e2842822c1d30c6a0b2c18b4fcd8c6a171c7e65043861a05ac0e2501f8226407a820c19101a93e3e0ed8f8ea07f17347d54eab89f218c40e78fd31d563e7a75cc1cb0cf61a5c75c503d811e40f27f4c1cb0c7a3fa281ec1cb1fa640ee73a80b88257076421f80bb0ce619e4330872b02561162818d03102e2099a81cc043040d40c6753903104d1))) (q (q (ReplayFast.packedGroup 6 0x1cdc3ab509f8c7a1162744c63d08a132fe5c98cbe9be300ac84f4c7f9d1204f263acdf118fe31cc1b18c74a1c705dc0b783b09fbb04941574ad795ae1a826bbce750169334e2548fdc995b390465683651c61331e663827919a5332e66582771aed438668682771ba541be070906ea1bf07343a64ca19caa32841b48e2497b31c6c36d4bcf97b209dc5ff419b81e204d20c3cbcf17b609dc600413f830e066c0c4413b827e067409d4f3981ee3ce2500c2c5140143764c882c112f9435e16d8918a19701541084d599d4a0ac262acd5518aa0d946ac50c791ea0ffc4d750c592360ffc51850c182ee0be2856c0591d7d400e02a9002a13b0da46235091979e2fb2837c2f104d9417631c81d508061162815ccb31cf709ec68f42059cf60812801c29f04213fae1b383769fc703540804f099e1201a27ebc5991cb13f3686284589c873cec22c4d4b8eb21d2a627cc4f1a960d9c6264c4f86d20d8c6274cb19c6a390c1b28cb09f7f03245814f6982ce039a595c63516551c8e1fd87229db307547f54bb98b123b62490c1d717711c0e3178702923f247c4904b7b83b22dea561c48f15853d1601881f48b870c342e14f33813a3f8a795c1651f7d3ace0eb8fd69d3307647a24769887e1da2185c30b1d6539b60158e98972b087c5ca4b4f80722d3a1f7c58907dd27f60e689fc8e8b07b43a2472f83d21cba583c4491cd913962728b069e2b01f427382329dc310441af4ed9890a120c739802506720fb2768c0d5021139de2c8902a9c4312ac256862a8e070ff483742958afa0a521bcc4570e060de26edc63d09f23da481a4cdd82da1092644c1b303560662029c05303890dd604d837497730c4c76884a697272e4c6ed828319b92e4e13c82771a312cf60f78219042a2cf25c2c54f04d91e9e0e981388f4b1e943d3848696fb07340eb81d310f12c2e1fb8b0a948b291407b80f311fd291647080f512712486490892312420fd452245138a26121a5bdc09920763d923b3c6410ecd2dde04d850106f12dd6042841906bd2dce30a861d0bfd2d3632185b89657171c8198fcd0eda066c8014b138a0242a2544c3b9078a0f0c5448b70961b073c0c14185839e0612585c63912192c0e29e826094af0a0c13d8ae0869b12f41a68a7909c6295c84e8aa296033e444d84a89a0fe2d4a52bc34d097a138c549456f8a9615ba272ca89097a138c1a6cb03069911a61de8b88869b2c2c01a848f03d2295c18e8a690896112422684e516022dc414183bf16a60c9c76c83ad1e2a2c7c063801d08ee14e423e8361169a0d345328f17051a098432d846909d62c4a272cb0b091e07a40748a57063a29a42258449089a0f1c7958b0d064e3b641d68f15165a031c00e801708ee14e423e827706c22e142728261051a08421a6c48f03d20c740228ac30d42194c328869f069a32a2272c65b08d213945dc4b0b96062ba41e38afa96072c0c83f8b5307862e22581c3bd07722d6257bc6ed0d51295e52b8a97889611348654a57952e295c5ba4acf85320b8252bcacf14ae04bc11280e9036206fc0a8844708962b5647983f111e12b3e19f8b4916ea0f0c19f8acf097a29e485a8b76959f2df45678a968d8b1b141ca4acf878a2dd254bc4bd152d2b0e11281f694d3128c2528b75094612945618b7d20fe29a41da90ac9587128c25284bd076e0f14534908514f129a6225844d16063d445b94a57889611345348f5114ad2a5e271844b089a2a5a55ac219044a295a541c04320b929e62718a828cdb076473b453b83da122484844e38a76138c1b48ae88a772bdc271cac315a22ad45678ad50a76138c8428b928a77112c22684a509462dea271c66d091e07a4224844d0a76138c1ac466d80fa00c42478449089a19b435081f51d32088c10c8a7916822c2c01d814b1e6602bc048817b06b62c5600e81008a770c8435a869f1912150c29d82e9165642f45dc4acf95862b4458a90c70062123c224844d06b60d6400a84751c42147c1278ebf156608645674e21888e11341ca80af0186093475f8a5115662e960218e20962b2ad45618ad108921134860835b06b2005423a8ee106d200c424781e9169242b45a9831d162a1a840fa8e990446086486b4b1589ce1ad434f8bb30a8614ec1748b1f217a2dc255acab5174a2c54849c447089210d25d2c19716292dfe0a58100959f424c0fa4ac3959e2b0c5d2836716fd436e8428aef15f60edc57850d980763c6408350d794ca2ccc84d8b0096ff42d48428b7ea1ab065c869c14b02093a662478e98a1a3065c08450cf8296041a5d2d08517262e941da8b6a96f72dec7a88b0aa19b09fc45e50cb95b63d445754b7f96fe2d341dd8b849d5f076c32083171d5e1152561cac306ca2afa864c5fd08652e2e2fe8574959f2e2c56750c78896113425284a315663d4456041a7834e0dda861c70506ed42ce04d81d91f833f0405d50ad8896113425284a316023d445a44bb5a10a2d4a5bac44b089a2c147a88b749753030c7994b7d889611345868f5116f92e2e5d4908517162ebc1db8b9a97532d7c5c6d07f17160ed45cd4b6581b209b2568cb65171a111c22490ad15a242cc5d44b9f808e12a41974b8d976a2e3456883c5173d2e365da908521862e32862cf3b0b4d1dd616d8774809f013c77050c3876e2e7a860c44b089211341ad8359003a) (ReplayFast.packedGroup 6 0x14a28d2cc2f04f631221d4c569169901be2c283ec80db0ea4214400180de000403651a3896a18aa8cdc5652335468677d8198a33f192c230519d81fe03f41888e19038a05a47e4519b917a159c4dc519983e2092a8cbc1d71b0d3f567ea82b0a32b075c18c46c18a123f843608240a3270e647254681a0aa02e20fbc03503ee03ee34080faa32315241d54d199a3238ca8c7c5011b0d352e6a58528a31b13bc1ac4d59824a39dc35390ad1ab1462e1738e94a31313642698ec2a30f046417346c18e0a1b028c2c34d15a142c631e90b0a3070d24280863109f2171c29187510dae1c14207918183460dda8bfc63d0c6628da8becd4b0b3d124e24d8492a27f18e489f514b83a2452a898c6372261199e16386669f7714247dd4ac380562b0a8acc4951e8943d62e990f49fbb16447ee50ad897242b21f7c11f07dd069e22281a69c730c9471c4fef86223fba4f7d15913dd457e8af909ea2f745ec111821d1a4d45ee6b182151b4537fe10e82231a5136166c28dff0432350a1f0c3e1076545e620a81788a3b13b41ac44ab895614728b7c3351ced34263b88cf107860ed46845169827a1a2c1894e4d809a45ba68cce4d077a3462661d17922d2330a8bcc3bb078e32ea8bbce330432365a8b9ccb91992086467b4d9198ba313410c8c8a97ef36446a882191c55248e16b8922940b45cc15e82d714092fd65fa8bf7044a085c6d444b3896608327bdc3f914413ca62758f290e892fe631e8f7b0a4d268e1fa89a297d72fe46a3917717d52fe68bc9177042a2fe28bccc09042e36228bbc221043634b2615cc2117e608645f24be997d236b46b6821718552fa65f48beb04322fe25f4c22517d1361e6c38ef4a2eb361c189517394620b144ff5171931e25ec16089b0a2bb076c0e789289b0f1d4c8ae4c27878a2f4a5facbf517ce08646134d4598a6085c6314d2b977e08645e54c0798a6087c6234bf79ace087c6944bef876a357a5f4cd2d043e35b25f0cce119da0eec6714bdd9a422fbc5f48bdd043a2f825f7cbef044608545fb4bef97de301a690cd21044e086c1108d2a9a43361c690821f1a89361e11282171b0d124e249848d1ad938c62478495093638c28b7c4b31d7d45b625982451d7d2fbe10c8beea2d7129410c908e983f307c1e383bd1bf1307e6f683bf1bc52f6e60f8bd317aa0eec5ed4c1fa2d60f1c1de8c1ea2d7305c1df8c0ca2d30ef46af4e9f842e3a7a6c1cd531a46087c5f14d419a9a32e41df8d56980b30146a082171b0542be31e90ae9ae73d1c4c84d319a62087c1128d1c9a6334c410b8d729d3f010c0158e9f03ed0e161c28ec0a2cf39bc0ab5165876a0f0460f4e4f9c9e389c71a83b71c3d393e8b283b50782393a8b2ce590776391a072c55501c9238e24981588c53238c314515f8c7a429a851c63f2146279a896c15f161144760e982d922754316862840122bd18a6896911c8c4f18a431391639c7a0eb28b0c1db03a61eaa681cd03077633d2586c1611619457e1fe8916a2bb18fc2934e899d12456e7bc8524a2b30c8c1a248e3a25a074c0e688e2a02b171c80a51578df21c9a1c0c6210701390e0e58ef0961718e41fb8e43161545560d981bb010e39ba8a9c4ed06fa0d6214ac29503420baa7c1c1d91f0540962af83fd20492f665ec8f2aa187430c3704f83811e3e0a8a8cea5170131fe0888c7f1219453e27c85eaa29b10b44fc513f8c7644fa0c4c0f10311452e0e981c9112d281e2e38a06a2931cdc2f2514781ea159c1e44d779aee115a7e6c6390af60fdc7e640e581ca0ec28a2c42b0bfd450e8a19145119e0b4c441514585960b344475143917a22cc16c887ca28318cc1bc43818702409a846d08d00d544fe3178a32a27b381463e83691bd144ee31f8316a27311ec240851ca26f13e472e513589620cea7cfc36519f134f627c8f9e9983330413d8d3ca267152c13551318c7218ec5174cdf84f2337a897c017067544b60ed81cf03aa2382870d0e11ac516a688685a8a23b245c0e4895093df27bc2588344831344747fc81889ff707347fd911ca25713b41ae512980160034056512781c20bc4133512584ae407a891c8e301ee240a887c1110af61004169910ea24309dc6ec505b8c66416a88fc7050dc144760e68316a23711dc23e851c8dd3043c2be86e8a2330b2c45e4121855a0aac0908ebea22f18743108265222e0ac2778c15f1de1416e0ea83ff01ea416a88bc1b305f144560f881f30555444e3b285e88a2f1b8434b8f4e8a27145c28951118c5e157c2d14f5f81e6114c7af81369a0f341c1da8cf8a21f03d42b286e8a21b0c9c19183e6a21707cc1938555090d442608c82dd1e0d34de13d8d368c0717340b2840c8b5339cc1f645a58b52180c2d251078c661142882c16d0331440e2af85e8a203073c44b50eb87da43ac1f350ff9e563fb4799493581ea03cc49a50fd8b8e058434cc5e90d32060a87dc567117943e62b385eea1ef18bc2af85eea1eb10bc4fc50e5a1ca168a374c6e90b453dbe7b7813ea1e718e422c50f1803a005c05650ef824a0ac2089c11307b143b607980f512811c8e079855f0e453d2630a86210b7134ee13c8c32997f3d2422b4b93972632fc69d8d6ea123061c8484d3b84f60a0c69d50eb823e0ec2333c10f052919563338654a1d3109c21081711e19439e2bd83daa1cb)) (q (ReplayFast.packedGroup 6 0xfc00580c51b9211740d681a9000e2c7c0ca81e5025234d474b905f124a3a146dc4521800e2c7c6e78c9d1d1a3cd202dc369018a372422e83671b86016c6e0833f067a0dec5fd8dc71b960e5401384890a3e1d0202dc1fb06a60da40628dc908ba06b40d5832900b601cc0ca81e4898f0e541ad851f082214846e2435386d20d4c5fd833f1b82131c6ba80470686372c25180c50a720dcc1c5832f0dde198c12982371a6a0864669453986d2131c6ba835317f60d0c6e5833f1b82371c0628dc908ba001c58f83671b860e5428f85310a6e14846e284111eea47041ad452189120f3c75186530e7a299c10c8d34898f0da40628007163e37241b38dc3098e094c75f838b0a6e11d4789841706b1131e1b4835317f60cfc6e083431b96128c244831d1b8e03146e4845d06ce370c11b8e471b621aec35b8e8b0dda195c29c852106e60e5428f84c70b2a16746dc814d05cd1486251832b079a0f3c2908dc486a70da40628dc908ba0d9c6e19005072a0dcc1bd8dc1008a0d4c006800f04a6391c35d86ed065a0f346e383cf1b8a104485f8ee086a70da41b38dc3018a372422e9005072a0df40d68353195203141294ca983f6092a1a9c36906ce370c0628dc908ba40141ca837b1b8201141b98d7506a6082c1088e4709421aec376832e86a70da41b38dc3018a372422e9005072a0dec6e08d75008a06ac80d825303e20da41b38dc306f63704022831d06fa0dcc0138325000e2c7c7238db10d7607b403e86ed0cba32a419680c71b9600941a98dc7079e37141d9846f1eea153479a85b70559406e1b483671b8603146e4845d072a0dec6e08373079a0cb437782530d7a391a802c02700ba0da40038b1f1b920d9c6e1851f0a6a14c41c585371b9612247f28dc11b8e1d046ba8f511cd61644353862b082246323a0c4a50086087c265873d0e821ab43358b9500d60a34094813305be36e27f2c53500ba0ca41a24f9586ce0da43608f949c8f0da47234f959e2a36c2772c369002a3afc723cdb1046e3c5270fc4ef082e0d7a6f9cf7507613796041837f06b5341e20b918c99cb152420883b0993b12746e74c1f8b0e46c25f0c3f30b4d19fe7ca80b68ccf043c33f8666975f454474a452d8c8614b48e74ba188da11f42ba4a9f800e2e841b48a9e973711f41d84b8d88963f925b6c63115290f96257819f84863afa05ec3e5067502de05b819f01792d9e31b86dd0dbe1d6439c91a70b4d2d7e6b583c51ac12d6e0d781bd02a12c2631a816116112cbe04d90669657026c80d8b769637115c802840e961f18c48a74ae588d611dc2ba4ad7a2b63d920cec19d01712aee2c385c0951f18f4853904c94eb104c1d54a5b983e2f824ddc55f12e908b6262822c81a303448df49258d26373c13b8cfa8feb0ed41e08c9c8d4b00c40fc86a501211f2e6f28df3077a3392364c2d721ad119e49282d51469097e1a48b2a84bb11d423684e0840711ec23984e084031a9c73441ff9cee42b47ee41eb8b0e0ab2003c00708ce2b945878a8f16ce2ecc35a86a11d2e456413b827904e22aec5b68a75165d001e2338ae5061a2a3c018800704ee09e455d8b6d03d60c0c2fe8b5a83d7065c5ad4007800e07bc57281eb161e2a3c5b38a5b1d2e3b9435081ff040607f43e5865083ff2b945478b671d2e1a845878ee514b607bc0f5830f0fea19440ff8966800f0c4418781ef15ca119c0f5800704ba097c4dd8b0f151e2d9c11884951d2e1a8434f820112cd119e5438b1a88cb035401d8ed1020e0634749428f851e343c71383bd1c8d0a3e68383c30772387a130c1d303ae222a103c4a5051e0874266873d0d5a1b0c103800304c10aee5af82bb171a2eba15dc3c11735081603e82bb08ca118c1028232857707d415d86a108ce1ad411942bb95ae07d214ac2bb04ae1724317856122261b243688294a3af16141f351cd862214643154ecb839e3b2a0bac1752399475608d91d383ba054280cd0190bd14746181843d20b1062616581889d9b1614766475f8ebe16828e6c17100492e665cc83c1076e2d742088b5097332d5c1dd8b8708222e625ced1cd1739473e8c4862aa39b0f045b151cb8ba610a27dbc1771f6d47262eb85db090d2c560068b14a38f13e45b444ad895a162424344eb849a42b2040c44508820204275834ea38b19248e1c5850b714706208801d0761420e2228443210508d6022832c80ff1ad403f823502c619428dfc54304c146e620a83b1075a3c1e2c4902680e301c47834f298c963c8a360c09d0d811dd60f68f288a2715a42b585128d2b0c3c2c3862a89b30744032877489a7136426984868d2746e4141827919ad04d60e880f1011e04fc34986950d0e19e405ac135034a02d28decc5104f231b28ddc58d07d946e665c827b1a6921de2a78268902343ec43b8565102143ee2af90fa9eeb15442a6862a8a8f12bc10845458a8e15143154b3b8b6a3bca59cc09d1ee91a0e59d8b39038904e607983f502721a0c1ec51b78d221b6c18951b58b061604243505583ae41528d9cdf31bfa0eec6f251b185ba3e928d7c1d700ca415682a80baa1cf04441fd90e68d171a2c89d51ad89ae46b22e7c5d30b9e186c5a6856b21d60cdc761504d8c7a41328d6c4dd1d8546ae32185fe8617131431b80991d6a1afc18551a98c6e4134394872b0eb21ce42cf91a78c16) (ReplayFast.packedGroup 6 0x171c40b83090a4f1ce427c8526902f210c42584c523050c26318805d173620bc2808445064e315411c8c4f10660b7440b83090afe183a5cdc51b1735313e3188327047220cc221805d064a1404627883f088e0d0c3298f030b8213e434a85792096205c3a38739061241a43078c9d904e171c7db8836993707647b34c558c2a192c5cd883f105e313e0ec8b9f81363d9a5cdc323064a02ac1c34b758f0e1e8403287d49637391471183bb1ca52c660b6902094cf02ac73349a7a1763a94070810a924b15441d546e98abe100437448e589be471244fc2dd20151d0627c8bf88e7b07748214733989e3152380c1dd220905960b28b1a8ddb355c6f6827d19f51b4e74981988d27073c65f40698d2601a2284c2cb057225da04ec09d0a120de235dc2d312d11ade6888cbd04f2336a357d0ed11ca03dc48246718c86170229cc53911e9199e48c8f7b145d19966a78d5b077a32f2103c11f040d198e2a483b08cbb020c27846538c4218542e044939c62124c6aa84891aa519462b4856b090d14ee7eb8e548a7326d416989728a430c4405180850389131e1fe83f1134d12a66f183b71bd911962328d0f0782346a232c3c3078e39621f1c7f519360eec65243e1896a161419d43d38076433a1a9c58705610cde67b83c51c650cc61918337023e0fac1d38486865b049419d432191420b0444f423b9d4a3a5211cc11b040f16141f54201839e115a0f6c4af019d069e16289c682fb3de475a40d383b243ca067c119219502ce29e8275040d01fe2c890ee80d324946ab40678822039202dc257205e1b4c80f404580b60da40038b1f1b920d9c6e1806717f6371c0348dc5008a020c1dc846519ad01161b4806717f60cfc6e080451b96128c6e380691b8a0f3c1b38dc300fe0d741b9832b0dde1af41c6838b0d6d01fe059836900ce2fec6e380691b8a016c1b38dc3064a001c58f8475090201fc1ab80cf1aea3e8c1dc8cd7201e090c06a40cf86ce0da46e1807f06ae0d4427784ed08fa11b40338bfb1b8e01146e58489067e37040348dc5076e373c1e784a3000e2c7c6e48ea30ca6030c39e84c71fea116c2158db90c5616b42b6407f86ce0da46e18475000e016c0338bfb163e02cc025833f1b82371c0348dc5079e37940e2807f06b600340698d751d463a0c06740d39e2e046484c40cf86d2001c02d806717f62c7c059804b008a372c19f8dc10946371c2448ff51b72030c0a2807880ff0da46d8806717f60cfc6e08dc700d237141e780451b96128c03f40b386d2019c5fd8dc7008a372c19f8dc100d237141e784a31b920d9c6e18419010a0d6c6d8807f86e60e2c1c680d3065501a61b4805b000e2c7c6e483671b8610446f28e3d00d22e6c5ba406986d20d9c6e18dc9163e001c02d84111bca38f40338bfb038a012c034835f06b200341c6807902360eb2034c369000e016c0338bfb163e0d9c6e18dc9082237940e28e3d22a60cfc23a847d09de0ecc73b83e31e2e18ac12580c30a6e094a033c04500b60da40038b1f1b920d9c6e1805d00ce37142088de51c7a0d141bd835b06b2021423e83e10389019e022805d068a0da41908397004e01146e58b19163a0d9c6e1837b1b62019c0f6807d1aea010c034807f0742194203fc6a11cda34d2034c043043e1294273807d03da0c8401384890a763a2c399869b0cca1cf411c86af0cba01a403584cd172a033c059866680cf08047a8404586d237241b38dc31b6214d403380af00fe011420891531bca04061258252808b0da419e8dc11b6201fc6ba84a900ce02bc29a834317f601146e38dc5079e0cc4069c6ef0d7a3c54063c23704a501fe1b4853500fa07b419e8dc1063a0d0c5fd8045004e371c02d8007163e37241b38dc300fe1aec376866b0cba031c06982450202104420b8dc5076e1482080c4af0a6a0cf46e0834317f601146e381011cd6432c00a835b06be0dcc23e825d065a01bc1e783b31b89040658f80070a6a034c1228243067a37041a18bfb008a371c0808e871b7204cc03582211a6904060e2808516ea387c12e8edf03d5034e25786f11d7e005402a80511c3e071420c8b7522a6097434a85b703d501fe03380af0a6a1ada033c4e700fa07b41b4833d1b820c741a18bfb008a009c6e38b191b920d9c6e180670cca19a435a865300fe19443378f151766031c048823705d205ec0698d751f2a12bc3788101065a39dc09083cf0b16198c6e240d3973e3a8c11c823b1fc20f4c1e781a70e0205f4069410180b60da40038b1f1b920d9c6e184af1d0e3b941a98ebe80cf0da429a833d1b820d0c5fd8045004e371c02d8007163e37241b38dc300d2019c0998db91a6a085c6ba8e87020209745ba81c507cb01441f2410186d20d0c5fd8dc7067a3704022802700ce04cc6dc8069025e335c69a82171aea12bc094807d03da0c7458f8dc906ce370c2db85390d7619c432e8091018e05ec080800b001a0b7c75f8e1f048a1a5229cc4af06d214d458f8dc906ce370c7238ee50de2387c34a837d1d810d4e02881c5083205e202dc36906a6016c6ba8059009a0d1429c835306d2016c6ba804d00b203146e08bfb1fca1ad435bce4704a5198e20883b28a730da41b38dc31b920d4c00a8e1f00b635d402c8dc1009a2fec7f280c508ba0e541be85210d42156402d836906a635d40268bfb002e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f8e3e1808f03961f7c41688290c7e44b23efc50101362cbc05c88351fce19ca3e1c7bf0f861eec280809b0692075c8618ef48f6310ac3ad479785aa46ba3bec19704011d36055851b23311a661a4869883071f943a687b1039a060c3f882fd0fc61f7c41083130dc21a5c77840f181e204ee032813a83071d342f181830fe11d3617d87e30f2e0c043f887df0e9a09443be474d8b921f9431a81d70e9a1b6c39b87e18ace17a23cbc7970fc20c043d847e18fbe03dc3f287df039a1fb431f8821062e1b8434b879705fa3d3c3f147978fe2206c0c1c7b10fbe060c3f587a30605060e3f281cd0e9a1b6c39b86e10dae1a5c36e86cd104207c40b085c710a23c1464e8183081a1fbc3cb827b072e307c11c87e1203e1fa240dc81b0fbe20863f281f105960b3415a87970fde307c3f0481b90361b6c39b87ed0fe20bec3f187df0ace1724780481b8fca42943f6476f8ede1b8c4fe474d8fca07cc0f8874d208a0acc15a87971e7e1f82408c53509c11e8e0bb87a2901b11cc2428574900b18ec82a45ef83aa0ffc22c447f88fe16fc2c382de8bdb17bc30085ec8a5b004c29647ff8a3644aa05ac1d101691f6e280857e8faf087c1128d268f830ef46fa4771894a123c10c84cc8977160c25d420199e21dc468482008f5f18d48508314870706ec1c1806e8f5b190482a44d3802617642ee84d28f530f041db8e1a8f4b073c0e681cb11951e8e0f985df05f11a2e0e681cb0f0919b60e7808f1aed195621484230ba610f22bfc63f2155004e00987fe8adb074c34587a68907030c5ee447f8c92421a089c57f022511e604d8fc088e318e422844219bde31ea193ccb11932385c1b38c8e864b195403541138732044a191c0f116190c2616782db117906160ec8f5c80471c1436b83492302250a00dd1490e4d004e00d8013084219b43d7401b86460c9c00983e9035620bc886861308c2108433687ad080221c2009c01b0046004c084882f064e040e7318cf50772386a00dc325020620bc82b801b10be0c2440d87d7100a0adc3b3818486131f5c60f8d01061220141648766803720bc82b8b1908e220bc19383f110ce20341cc87db00360b7460f8d0106120b246fa401b8fb620bc00d8479064e208410882b71bea35746cf814b042e3072238c82f20ae2c6419383f11cc6219c1cc8e1a864b040c19283f1105e2c642418471064e15cc1f9887110d63c944089192864b040c417848308e20c9c65f885f1e4a0e3c432856d10c1040e417848308e211fc23c8cab064a1e9442f810320ae218a081c3250f8211fc23c847109061e94417802300260c9c08180f31cc633d2192c82f0046004c5cd8c071906040c325838908c206a481083f50f520c943d14b9b980e20bc82b8c82864b0c94193839906922e6c1e18cfc90c7100443144a989520f041da8df88f5f0ffc3d74cbf87fa218a655c44f090611c423f847919060ffc3d24ca98c6a4152651c63f0a512e6e1918325064e2e6a603c3f3180d1ebe1fe87ae993b40dc7fc904490c3218427c8e4e99070fc41fa87ac980f0fd43d74b9b9c1a0f3c7044b0786923af2428c5c70c6a17a2417c02300260c9c41790d11a11210e0dc862a907f353c6ad83bb1ac920de1f18c86905f120c2388b8a904f161c15543a3888611041d146f580121bd41a747ff864a1ef23f3c3031f6e10ea3decca30f7a383c1b38c868f7b0d8c3de4205806208123dec36919251e1e24d81f48dff186c30885bc8ceb046416e8f54886318f48268501214d080668883bd1c9106160c2838d0f0e20fc4218851064a0c9c10088371f6e2c1c41387bd039e10c422987270d223bc43ff44319086214433a81b30f0e20fc191832707e210c2100c787105e20fc421885106121f9c1a48f3321fe1bfc37e88270e361c9410082ff0f79080639d860104011e1e1c881858612094c0c2838b105d19d61928327239506163c3838f107e210c42883090fce061441b90ff05fa209a0c2c84310a20c941938fb7160e1ef4047904f104e057c33a869103092dd60ec80b89087320c603883f0c662dd4421878703b2408a421cb9b04a213e44214c838ace1ffa62ac1d92076115a627cf6b08a1301e1c7884309f22e6e2f1848308e20c9c2ba8e4e96eb0c9419385c919390c261268308909718dc04d8501098a3dc2419c2a10421205e60382251a89136631b84c509b11f566b58d3904ea350a3d0d1bd19551a664ee8fed0e7519b62c2910c8613093c184460f8cf2413a2f5c0f70ace1a62218c3e910650c2618487d488430c8c193840782360fa2184c843080e21443188309173620bc2808323064a0c9c1a284bd09f2460c29488370e923edc39b85eb104d101e5cd8325064e101c41b85d3084210ac1ca44078612210c3c38b9b105e0c8c2038b75086220fc1a284bd162510c63c38325064e3c9421887bd0692023c6488c93076a320a203c40710862e6c417809b0646326c41f834913ba1c1c33e80bb039607443de87a10862418c71c430990861e1c5cd882f0136017478e830910a2183c41b8c9b107e3ff43de81cb069202ec7bb89dc8c1f0c9419390f50ba61ef4210842b107e149e047866c8613210c5cd882f0a0211141918325064e18c440b88371f6e209c18385c90a4e0c24307884b0af215ec81388328a4f18c4293481790862e6c41786310a02) (ReplayFast.packedGroup 6 0x12142398d2d1afa22f413c85731b5d094624182b30522211c2a090a5062621cc0eb82510f2515062418847056600640c182370dc21b643828ecf167221641c683890f0a094a148c48305c21afc148443183e607c46238c59186210c4633453d83e607c46968d7d19a236bc218c0c90e5e14f459042918906060c11b825303e207cc03f80190a8210c46238d2d071e07c41598291106220ec1fb8d26852318ec14886e10e0a1e161c5881a8863120c173801903e21e142188be90296369466883c31b291e16241801903e21ec40a58c6118621b061e18d908863120c0c182b30032007c24081f10f0a0d741b386c11b3220b43c4822508621b923c5c36706d2362a3c2c183046e0e2c12946bf83e2094410180c30f622fa41c8838d04a2120c15991310d7e0a44370870510351afe00c8183108220b459c86bf1ef9120e00c81f109061e143c58d2d06d2348a3c5c4830f0a00640f882210f162fac1b48bf08f17088c3c2801903e20d0c6d683691b251e1600c81f1188e08841118bbf0686318a241c01903e20c166c48c5b06d2360200cc019060a060c11b838f04a50c161c8801882fb16e403cc5f50ae900660f881f3090601fc03c82b303060064418883b0f0a0944420863d0f161e7418287c7022238fc22c821f02f91e2e03c801910761e1412888410c7a060c28181f103e6120c03f88310566046460f82b1108e15e41fb84c51a96169a3c2c079003220ec0f881f3090601fc41882b303061e1404c81d90f16307c423863907ee3f3422c821f1eb91e2e41d878503b2060c04c883105661e743e38fc4803301e40c1801903e207cc241807f05661eac60f881f0f1602643d6880510dd1e2e3c787930f160fdc7a3481f890607c40f9807900321eac08c82b10af2307c03f82b3043e207c7c8878e903f075c18986dd0eb23e44437885d0c762f823d5c1f103e601fc159830506261b8433d881f1f221eaa40fc183103e0194372481f8f1e1e2c1fc8f468033120c03c82b30306094400c82e7060a0d4c189810d0dbe1ce440f8f470f5621b42a1821f0ee9207e00c848303e207cc03f8f910f560fd442e481d82160c0a40dc18306ce1d9c7f08854803309440f881f3090601fc00c847b183e080c03b838d06760d123c0c4c516cd120e03c82b3030607f440a848304a2208c85286e10e5a0e4440f81db1dcd120e03c818303fa20543f982b30f02075c18986e10db619ec39b848305f60c0440988250b9218d43f04483902a1e043da8183011e3aca03cc18303fa01e43f98483059220522f5c15f0b9217aa241c079030607f424181f10a82348440b818303fa1ed43f980210022042407b8ce9043232da40bc1830f0202641808815195220923f4c0c7030515060c1823720e9120e03c818303fa20543f982c903e2120c40a8251104618fc18a86df0e72060c281854080f307cc0f8882700f20944101848280f307cc0f88f3f0022006403c8bdd08e6209c3f4454383a645a2131c54304c51fc60f78af3043a2b8a3f7c4df0b0a40e23c3cc5b043231f20dbc1b710850d4e0f981f106a518161ff86048efb075c18b477b839e3bc23bac50319451dbe01c8786817b12d405e42618aa229d2038c11700e105c60ed826080db05c403643a98b020ea23a6c64122fd1cd6009823703063862302c1c91ebd14ae0e4852a8313074c0c4453f9b9a0114635443183ae19cc33c8ecf0dbe129c302831685db1b8418942eb904a0bac3b787b485d7204c42887a3103908c6175823105d90c168b0883b03aa1e72148c1f303e20c6418a8f8f03a60acc3ec83050f5508c6118829083071df4218818310750c1615e8f3f103d060e182877d03061d342188855088a09343c7809b03ae093c436863f1dea1b8436c86df0cf61c1439c853f0fb110c60c1824d086111e61e08326886310c43bd81d90e6a3c9c3e844318e6a11e425e85351e8e1cd40c1874d0f0a20b4218884088f31cd40f887ef17ba0acc757878503b2060c3a6882d0eea210431e904d0a0211e439587d71f091fbe39a81830e9a07c402e917b1d5e1e1441681d908f21dd431e88408fdb086c69347e988f620423f2c4c50a511cd60c1874d1f221cd40ec882d0eea21043f287ed0fd201745cf47ed84060cf43f583f110611fae08d806e8fd33e4439a87751082060c3a6882d0a0218f404d81d9068a0ca41bc47e587fe1e723bac24f03051cd67c887848a8312f4294453f817607cc0f8850116ee412c4ee89f50a520c7425e8489097e087c6988d1f0eea14fc2a087348fc718d48ca47df82be3e0a3e3c83b0f3a0fe441847c5813641523e1cd891c0a08646a347bf83ae44ea3ddc2d7098a15fa3bec183071e1df23d8c1f10f2b205c6958bbc8efb0e44240874d003e0d7434583010f06120400f835d090a008423983b10aea1df43ad478d8a023bb23c1d14d085a184482847798b920d247d5468b8902007c1ae868b0f22215c42087c50136075c04780b91f6219cc30286350dfa21d41bb87b1069221a2345c481003e0d7434587b10f061e243ca87790f0a140427c8fae8f071e0c3df87c70f7613e40eb918e8f07023c0e587830a02026c5978b6d109d1e0e42d8fc310591a2e34582fd0f061f0c04781cb0fbe216c4298b0910591e0e3c487950f1a3e4c3bc468b8fc61e243c687790f0a1e0c3458bd91de9)) (q (ReplayFast.packedGroup 6 0xacc31181bf02620ab42a5880f0bfa0aea098c805230a41fc15981bf089606c4226880102a6204c7a88f7302622b345648ac114a20f3c09988f0826320148c2880110263dcc15981b1037e054c83f844b04fa2bc45778a9702620f3c4784813956609f456d48058576201440485fd102609f41388a79156e127485b48138566201415d88090bfa2ac41398ae10a96203e30b86230ae21dfc2e0480d877a2ba2404c80915f60a04558480984fa09fc56c48058566188c40086170b7a0acc31181bf03f60abc4bf480380760422400d0b505751fee2ea8210825b070c0df81b1037204b23fbcaf104fa2b323f9c2f906051fc61e78ea28fd3112422587b120e21ecc564412d8d0629c40968acc8fc714d479a4131825e04c452f47d983f62ad410f8a548fa3138c54e47cd80e600923e3c5bd123d1ede5cb827916451ed6592827715e11ece5cb828315dd1ec63d68ad9156209e455b47ad94ae2cb413b8afa8f570b742c38c1f0b8212bc7d18ebf02aa399475046f784da0ac2207c16106920db437b86fd0e320ddc304840e8f4f2cf43f847a399820a0c66f479d8c6a023c0c447998f320ff41ff88f68f3323cc20089b089a342b473b411f89a2047c1f4456f893a16d42b747939d4e3eda3c8c5030e811e3e8c382b08f13312c640827918d11e0e1418cd48903120415a87d08d5b16142de448180321f32146ce6d00561a8435486a30d5a19ac32b8b95051a12023bcc161206d007e3f4838b003d1a2e04c8c9a818f13e48ba401f8306007c28f80c68903133418d806a803f007c24080190fb112067c88480803f0e3c345838f003d120600c87d0803f120400f830106ba0bec3c88857105621d442087e30dc21b5c3c1877910d11e1617581508eff12742ba405380ae014a3bbc4dd09ae098a3b9c08f1d711d5e24381988e5f1ae40cc447f89be11fa054c0a9004904f60d2813c8d87076481244d187ce39dc2c4826a865f296419742f585ea0c0a011c5010045133e31884f92065118e2688463099d00a60148ade8ca312c48d145a58b4a0f2438587568027004c32846bf80264722256c013095905d600981748d73004c7f9465b802646b22e7c0130b9d196600991888bcb004c8da454380264672289c0130a25150600991668a7b004c8aa409f8026027a28bc0131f91142e0098c94890f004c807448380261dca239c0130a1510c60098ee28707004c7614353802639c2175c0131cdd0a4e0098e72804b004c01242638026121a03ed0df1f9617b2030c50109f218c42e380230eda1792010d1a518ad006600c848300c20a3403e82e104c62034242802108e607c400885fd14e63332131c2630526203417e80f70fed0a4e40682fd06021eda131c1f10b6a13942d985ad056607cc131880d06021ecc12b829198b201146be426385d207bc0bd83030be618ac27d826301ee1fea131c183039a0c4c49086dd0db21b347678b390482069414982570efe0e34400407d80c20a34241807d05c1079e28b831480fb01841468483056600640c1807d03ce0a4416f87fb0f66073418986dd0db21b3476782971672200c40082518b0a405a0f3c07d09060acc00c81e7004207c400881090ff61ecc6688cb3186233140e68e9706261a8437086b50d2e3d3c5d941e78042004408481e680fb0184241801906020944148807c84a30a3416f81dd056607bc0c1848500421fec4078635062a1b7436c86cd1d9e0a5c59c8803100208e41d8816d07061cfa03ec01903ce065c0f981f10a8200640f88daa80c3120c159801900420044128806105ba20543f9807d0522079c08482fb0602204c41285c90ace1eba03ec2510906018416e87f3003207c403e826319660d4c406426384a2120c2da806105ba1fcc00c81f303e20bac13b8d7b044a098c1a9c30101ee1ed2175c07d04a2120c2da801903e2333c11282630bfa3332131c2510906156403082dd102a0acc00c8183104a18d418a86d91d9e2ce440c8263071a205a131c81506060ba4175407d890a0084239801114e501861288483003207cc0f882df00fe0d4c08680611a5a35f40688cd104ee200c3cc807d0a7901860f88019004200440308263020e30c2131c01903e207cc62c8c4704a2120c16f8353021a01fc07482770862200c03e879880c3120c00c82df03e207cc03f80610a860344131848508e615d40f881f30bfa35e413b8ccc84c707cc0f88d1f1966032432c8263060617f4694426383e207cc68f8d1d090a008417487a317660ecc35c8d250cb6098a32cc48508e629b22a1c01900420044148810703cd15066bc82791a510a460f981f1052234bc13b8d7e852307cc0f882831cf5079e0f981f1198e32ca068c0210022041a030c25109060b7c1a9810d03e207cc03f80210022200c3cc807d020e018203ec1830032120c3fd82b303a60c4c36c8ecf167220040f885b500fa150c3eb8da280fb0fe41c4880880c3006424182510ff60acc3cc81d306261b74359868703e207cc16f807f10061ddc1a9810d00c23a5c35086c306ce01f406881e71f7e0fd43d341e7890a00840f88da11b3a0ecc2088daa80fb07cc022406189060acc00c81f303ce07c468e8d1f196634bc114807d005e0324030865916050946148854104a200640f881f318b2311c2428473117a09e42b98c668a830a4400c81f103e6) (ReplayFast.packedGroup 6 0x194476b453ba09214ea433c6c510cb15bc78648638bf60aea430cf9f19fd217e61b8c4306c630e242ec1dd0331216e6f383c71c0521661e183c51c5d162e2c7858b04c5215e27782ba90ab119471348538b5a16cc15d46d383ba1b4a423c7b501cd15ce2b981910316211a419cca5187a0f1c64340b38b32122c05944b7896e20ca427c99307ee262a2e1c5c31d5210ca423c1270389210e0ee873e90830364414483b8bca10c241ac14d028a07121ebc6b903890f5639487250e261c641ea83d70c0e06842064831906221f407b8878906303cc07a8894905f06d40dd80e687070e0c2ff43e985d637ea149c29307d120b631286190b7920ae04280830c5520a62a7826a904b13bc1b044278d7e109a269c30d09a60aea411c6b7050609dc6ea482184ee09f46dd481f82e605bc012481b8b7a16041354819861e04640e247ab85ba161c32186710b7a135c26e8013086214543d5481780ca074416a8fbd0f7d2056323842b08c1203e86e82d7140120360f188058236054a400c73504951fc602a80510389041e00e81068f6700ec3d947e99a0634523ecc35d06b613bc21247d18b0a17023e3c33f07d9014e4bf8967117a0b044b440038006014a3dbc0032019194600186508eaf000c3ab452d800614b23dac00310ed1ece0018fe28a43000c29046d380061b4a3d8c0031be51cf6001873c8f5b000c8e647638006458a3aac0031709150e00185428d8b000c7ba45458006151234ac0030d291a0e0018ed08c57000c74946238006388230bc0031ded170e00185c28a9f000c2a74573800641022b7c0031c79121e001848689c7000c7f7404b8006012a124c003049112660018754889b000c789444b80063b7a218c003086111260018e8c888f000c74240d58006035215dc0030c55071600181c483ef18bc88141bf82be172480c41b983ba32240a941b1922e0fc4489414f95aa0ffc4d1412d8c96470a027c031005e32da001c12d009e000c1a1814f17120ef42718aa2829f04b4027907f210a2e9c1e38acc825b04b402781b9076a2a2483f87d082670ffc4f5404f96b206e40278801157d04b61a18002809f2a245ac4003800629940018a7102660acc0df81b102ae185c223844b0c461f1c0018a7120fe0ed453740038c4604cc1598617089a16f40df81b102ae053c110804f0576111c2258449123e10d45d3817b093215bc0968acd20be000c0fb456f832e0aea226c2bb088e1124864414f8576053c55890b515e204cc15981bf0362055c30b84470896188c3e3414f95e204cc15981bf0362055c2b78814826704cc0a78a7115e2111c226857316b21a0c568853507291a0e24d804f088e1134534822515861a8c32b86c48ae72d641c980af14e22bc4027844b089a126c74f8b051ea20d142578ebb174e0eec1e38b89210a2b320a7c133029e1d8c53e857314aa013c2ca85b515a21a0c534908f007229923b1c763078a29423b1d085076e29ba341cad10fb246120a7c133029e15ce02788bd009e111c225834d87fa0fcc4f541c388de13820a7c14f0b6a06e654481b916e22b641da9085172d06e654483c1076e2ed455f414f8b2a013c30b862315a216e4534834d0fb21ed4015908e826706c40df813301d2053c0e181bf036206e4341856f07722cda2b7c617088e112c311907f0f8d04ce0e181bf036206e455c81330d0513960158217150504ce15d81bf0c2e111c22581b10c46055c48f90b50b7904b6099812c88d30fc448041319f3a093c79a406b88ee15ca027c06b009e0aec0988f610fd104c603582bb1ec211a409883b5009e2dc41418abe82631394234406b80d604c2272c817009e203c57d41318892111c15d81bf036204c40a844698576111c2248469159a04c60cb843480d704c43d882bb00d613945928acd01b2065c01d8b7e89cb01ac02784e50fd20edc56c44e58262435415d406b868611a402786170c4616e4035880488d3013c5d3828315e101ae30b804f0c4616e43d6813100d62b3c272406b95a2086402788170f660efc57d404fa0fe15bc027880d15dd013e0278819230a2b442b782bb216a41fc10c806b21160da4147406b94ca2a4c5ac8b6b025e45643b1806a809f20648c28ad1043241fc2348a9316a62d643db846b009e2dac5a4915915ee1fc23dbc4690f621edc58f44698ade41fc2348a890add206615d8b3b026115be15d85fd216a04c43d88a790ade2ada035c02b0086085c0354817872e41fc84287e8826304c4224844b0f622c5c8388b37102e2d0c1dd8b32902f04c43d88b17057606fc3118449089a152c40b918503f60abc135801d0bfa42dc236836116662d041b18b34902f04c43d88b17093a1ede2a58b8b05751ed683f8aef15e20ed457447b18f6e09dc07482550f6241fc3da881587722bba3dbc25502620aec3db8ab914f22cec3d847b7857642d43db90da9027002c80e480f876e2bba3dbc279057642d45d38255210a1edc15d90b5076a2dc2404c49d200e11dc4084805888e112c263cf41098e26c23fbc87f056a220a098c80f0fee2014400880520fe20540988817101209f4225844d10263d4456483cf1581205e10e821b042a2b445778a55079e0d04575481582620b2416782b3037e112c0d8880f02a6244a407c8011009202657783cf152d04c6098880590120aec0cb90928263))) (q (q (ReplayFast.packedGroup 6 0x15dc6df48fd8fde053a475c64316d5142628488ea8587242c16188ff057a23f2161c2d50586271a3f6cab10fd92ed6734834496b3140c8584a4b89ba292a58cc7f11f392a7673490cb00dd292e2d885ab086215143bf412383fe082c856820d024646ea3f6c7ed17c91f9e552826c840f09ac75382068f5744ec18b9131149501e603c830f05bd12ee1dc8e0d06ce32121e9c3c510bd01e6173833f00f239dc16f407981860cfc00f834300f20ea416f8587169a15ac1e98a9d04a50f4e2c384ba840b374468582771ac101e658c8ba101862b2453083d3067e2c7c1a18bb9020601e41c78b5904a608dc3f387ab048a217c1e183b91a9a382c6428d8d1c3a36d4023821904091eae21682fb0bc101e60618ac907a62c645308bb902060a3c2d9833f163e0d0c0a78bb50716093c2ed80790f56217c6c883b906ce38325dccbb901862c7c1a18b590f7917862d985450bc12ee664f8b1901860cfc58f8bb50716176c3de4bb584a60e54533837d1c3e214a5a1c30314aa10da58cc0c315920f4c1a18b4308fe030c129833f159208041ca8a670ee2216658c8465193e21645d5c369187d12ee28584ba974f322415847b78432334413b8d7c8327330c6a0418d8076064c0c687b6922705d456143f592260fcc1fa891a9227288c2008912897712ec21845e18bc2214a5cfc1bb04952e6e14d82f103892e565ca8d56972f0edc6424b959a9e0edc6a64195832a063c0e2479183aa1e425c6c26d22361d52552c0dd1549186631286190b812aee3258aba97170b9c16f864b1713161c2dc48eb91d60ad4476486185e2063c1814509859e142242fc85f10c20d9c1b48cee8977082425d4b85891e3f7c0fa4b7f89da0d625b8c47d06b1249e4b48eaf12e1038607080dd124e09a25b5c7d1029d2d9e276835e96b30b7c18783890bb62d0a485c2cf05920adc48545bb8c8616ea03ccfa308d611dc03c844c8027004c21b436199ca104400e8ba106c12d4e2ba8857a2361512276c4ed10ad2cde8958b368ee310441d646bb8ee2123c77742498f5a400c12441a78612069c35d82d922311aee35d8992916322c416f4b498be62cb25a2c69510fd04ce1fa813296873d2432585bf165a1a5416f4b41850641e2597c039165d2cf66ca878b18b92cee3048fce9673192c2dc4b378e3e0aea2edd12b06ba0d6c2ed8852966b192c1ca45398b1e3e8a233c5390d92119a599ce251a1a0f1c72b4037806600da597c031006a30da596c61b0c2216e20e1c47703852b260078f188f570f0c1da8c3b06ca33f237bc30f0f551bd608c86f68b9f18cc3f042c78c5e0b1a2a1c1dd0a8504e60e481388aa7196c2e740bd8aa62b2202bc057017901b62eb806c889b07ec22646e9863e1bd2163c2c70dd104e60888138964b18dc7be40e381c646e2591c5911ab12c860ee91a0963f003476e4b199c46216467a4b0d961a33841dc8de2962f332413b8d74961b0ed41e18ce2960b057c81b4b0395d6245c4ec82cf131d2bee16482cf12392bae57582cb059223ca575c90305aa25c2474c8e915d529c653881f105510dae1b5915708ad2bce55b893905a22552578c35906b611d4577c0151d7d23a647482d505b628c2575c98f13620b6447945558aaa438c7524ae99e1e10a24dec9bd139e275c87f89d2905b20ec009882c954b03840e247c997560da4552448189021f22570cadb1d5e264c4bb8981132a0a544b44adf98060da46044adb92f626cc4b889b1052a261256ccad9178e0d8c5e64ad986d20d9460c48758af62f823f4cf3110ea3d343f44ad58ade1ec204ec64101392b463198c4e803718cc00d8456959b1614338458d8b1a0aea564c2f304d12b0e042835a95831fc475f44db89b6098a55fc2f30ea92ae62a29006956f0b2416b88bc956b42b45ee47d798561f5c6d182171ac52ace76d8c029563088410a8bf2954741641d78a54889b07bc2264a9d861e161c2968b4d075217cc2b584731161134e324852f0b5e134a268c4d100fd2a5e0ba842286a706cc043835295270ebc1004a89968a29fa49ac935131d25fe4d488f907f226ca01bc037185d0c26184897f05920b4448d497f92fe22f2541cd811a7e08646f44a7d843a088c691497f85b60b5c47f47878f0e312a493c30d0389014e4bf8052858324c449382c1125129e602b811b067529d623a833a94e711ac7ac492385d6009406a815291d3248c48b41a791d223b416688f680a7014c45e82d7034d049e2c2812694e3162c1564a6f8b163eca536c1bb035a054a534c15f0d252996743815094bf162c15843ef87be0aea198cbb906620fba49ac8ed07f2262a2ecc5dd0bb21dda47dc6370b4d236e49a88db01ee23ea24bc4970936238c6b8486b85f2176443546158c4218542de4a598bb20be252bc5e50b7129562ef90c082df05bc0e280dd05f12946001833a94031b14786423b84761a9a085c863021527d600e80ac93471fc410549678c360bcc15848638bea218a490d0e907552406028821091e33524699827b196d22c632186948bdb1cdc2f6487f889a084243bc2a10575047e753811e90eb1fa41e38f308b1b2e342c682629047068c33646b78d6e208c69b8d6490e722cc43e82bf116121c61e38ca4836306c41ff83f5143d1b0e0ec86c30c0e1c0a437c38b1ea121b60ea888290d7177413148698622) (ReplayFast.packedGroup 6 0xd9c7094a75802a29d268ecb430eb5329e6538e5b06d238aa688cd111b09207682c881c924f25b44934d1993b61d9c4f94d159cbe09e46ec4d0b9cae09e46e94a59925a258c4c78d0b135d0ece7538a5514b20eca688cd67042a36a2687c11902a1342e28190a29a1335a468982771bad21b68d385a082e305c44364cff82e233fc0e888ca9a0b26bc27c89b2864307241904d039bca2b0c39f4d0192d23e444b8427b84f614fa67fc17110da245a67ec41d06b532ae03a8024982b345c1b48c40981733441b48c30978b305460583671789047e73b811e90db07644364829995620a25becb7d11c133c66f682791b7122de45b88bc9047208c7c1478580e61e12677c0e70352054a65dc3b51975337e26a84b906890fee31783fa9987337c4ec466d8cda068c71648b791720fdc45b4c7f998622f2417c24b105e2002247c34302a90a36247828c957f184455f47dd8c961f42303c01f07261f72146c21f051908c6303823095d31afc574433188de0cc2197c1cb1f590c7618e832e87f70fec63f4abf8c3a2afa29dc2b30a751a7e27e84ff0d3d109e213846f1e1d04ee16d813a99db3abc4814ce996b629425f7c35305592f6e1e08bee85c7462c1714a519df60d148308a5087770eec0c9822517b5338e07283ab076201fc121856e8a87150c12947cd80ea1f3266fc1d911652ad655a834499ab0e54669c33d070d333e28d8394999b07648804cc7868a0e2419d4cc58e6a094a53cca7902ad148e31b8522998724e416c88dc99832a941334cbf9dae3d44125416984860ac2043c169010d213e3b3884e896739a453384b2996f078c0a84427a0e605b4213458b8b160b825d8c2f106052e3e5c78477176132ce0c8818b009532c614e82f3057532ae186826699470c0c1868ca2995333dc13b8dca9947071417a82ba993b305c13c8bfa895b12b481347938f2609a2030c56100c1212e032884a97f318245fc4c9188ee0cea4fac6131dfd0426750868313ea04221f7c6c507dd162e2c5878e884f3c3c8398477084d320e047893285ef0a6c14e82f7036e07125f8c22504322fc263dc32916ed2ac61c48ab0896742b410584b300a20e1a054c76712d1029605280a88f1f1e3c1704c0387c60ed41e083651c7525be8b283b5078225ba4bac06d04cd25be6d082171abd11a61ff8468820f003408343ef9e3e104c1f78c0285ef071417b87e6924b174c492496b917a25d44b9896b12de157c0304c038d8a3c3a3a9c75322752c6e11c86a705c10fae08d83eb0c26300a3d4cb1b0f5238bc1da8e4a98cf13142924c1982da108a608cd57182e085c6cb4c038c3618842c64bf383b23f425f6cbed1ade087c6974b61811e02da56fc50116d91d4e3a9852481c303841354a6f977a089c62949bb86ca0da4720499f877a0d8c1b48c90932f11ac23a847716ca29ba1ddcd191e9634141dd8cf692f725ec15a898e88531afc2144965a33626ec45e41af808612940d749619252023c45047d9838a280404187d88b3f18e42cf48ef81b21d523fbc7f710e523ae23a8b608e4718bc39148e98856265243dcf0d14b521c61b48c1090b72f5c1e38c248efb21c461e461990b6339a265cadf17850d4e0dd835286eb379c63d83691c010c860e5888a83ff37a460182251a7d027604e8535068a093c85641af9e16132a04ec09d035e14d432481551df217042c285830c3207fa0d7c1af013a192429a865305833c0c34a84f2835f027432485350b8216142c18619049e31e45ee81af1df205540ffc3451832000c0ee8ea0835f0e3c32485350b8216141c98935068a0e2c475832912fe1d9c31a88a912c6266c3be911f1f7502761c78c670a6a07fc04e8bf3190606bc62781551df2093c1c9838b06ea0b047d2858f1d423062160d17105820c848ae808f08a639d44b043758e7e3f740e391710582114c39586790642023c4b0409d835e313c77c824f068a0e2c1948bdd098e1cfc7ee81c722e20ff44c98965013a267a0ffcc67049e14d41c988e9120e07fc48f8bf310f607641a2838b0652114c39487250e261bf43de834706ea265c4cf90e711dd25865ba904f01322582633c24f0a6a0e4c63c8c9d1df2313c0d78bdd098e0d141c588430652319c496899b131e22a44b1808f1f763ddc7594c678ece319a64ec53517ba1e6264cc82709e5325625491b2990f1b141d54c019a6a09d46ab4bdf980209fc13a8bde980330041388bec977f36e469f82791bd9142673b8bbe89e70b0c28484f2990b26c44c782cd12e1320e7328052869b0d3445e4c81917a0ff420089029427284c3d74179802e05e263ec59b219931ae2268ac094f329e41a24c6787fa264a630c5fd087906be0d781bd02ad313e0d68f6c86430c84456496d92da22f41fb89708fdf1fbc4374c43823239aa610cc21178530e610a8bf0984331f41128c4a980b087c6c44be197c233841e28dec8fdb1fb46024bf3984230e45f94c2b8a3630aa610c21d0436308261cc2270436368a615c0ab049521ee43d88ad05b2228260ecfdd03763b5c2c782ae90df21bc1a24c19868a0e2c19d4179802a05e43f84c078b160aaa5f0c3c1078633b25ecc49d09c12a7673b8a9c979b065c58a4bc780ca07444254bbfa1960fb25dcd04b1d8a2dda5b5c3ab04012ac67a88344938f057c79c490b9c0e351c141827919d6)) (q (ReplayFast.packedGroup 6 0x7740a98155009616fc0dd8653113e0c040808ae51e2d012e02585b5091d012e0e091d302aa3a1c000825303ba012c44f82fb16b633042d791d509ba007c6448b9f0c3a142c2ab81150002007c3b8853c8683146c5cf41c18096077444f8f7303821854080c00102010706000801f00ea01cc35c81dd028a29ac0e2404b8002012c0558252809707740da81c11f4e012c000801f00ea0bec44f8a6d15c600940dd834100de16dc26b84dd015a091c22586bf106d2b8e051825290a31f2413e827119ae0ed466c454190a226b2243c001003e121c2a0481b8d62206a53eca7d150529760f78ae314ba294c5d24b5980020b9a070c54f01c12d360188b4584321aea590cffd20ae15c487d8e5287bf186c309844d07bd2c36309829d10512be66d782171ae1229e1a48f891d8a2c92030c8af113a22ac45688a300c2229a576cf030ca62d12559c495107d16ee2c385ba94f731c40228ddc94f30b845c08a599d4a01fa4d5cb67003a1ec233fc67f0f7d266e1bd83448ba317442784985813a094a486c90d143d25be07e8f6892c7263c15b89fe90af093c7ce4847a1d62daa41fc043042e00aa1c1c47508da40241c14837990e211a16cc50105b1042e0858836905b00ec0a947f59b0a37fc68847ed9e1a1ea217bc00105bd038617b80e08f931f241e18cba8f9335341dc8cb88f6b3a9c82c90308f432f1c50a471b82c23dfa093c695024d1a961a48f888d073ca42fe85be8cdf1cac0d28f868cd318c427c904a818f14040634627848e189a16cc09b03a20b6488e8667a2ea1b8433d87051fd602e232acffd0209164e88a82ab0a96098a2aacc99034d00de5978036899b0b3c70844b58ade3392258c42d20a1120615d829d0f69037e7868f0f01be054a015c02b2119012602480ac87bf0a84106410b8fea042c64741818396023c0c043858fe212da10dc71b0e91080e1b28d94837b06f40f0c9851336258c87f89aa837b3abc4c0895f131243fc4c641b795b2089439940918122240c0e989d8813f12c41c2409183aa076c47f407b8b0a2d3203bc0010726199a035cbc1008a2ffa00cc3df096a15342c940119e121332000c001002200640cb87c9000d006600081bd03c2030c0a84001871a00041c9806b002209341808f5b0efe16c442b400180ee0044126806b067a0e441c6817b03c202bc17d809f09ae442410681b7164203fc0c5902d018207140a1800100320bac03d8beb02b20dd410d8be717be1a945e44001825234041ba8001090201ec175400186ea2f7c73f80010cd219bc04887a0836f1fac008824d00d607841c9819702aa3e9c0a885b7036d027e0088301049a01ac0f083930406193c7d48b2101fe03f40c5809f0e7e2d643d4406b818601aa29cc1430aa901ae03581e1071a14e453c834508d611dc25a80d68a731a0c03581e102a2004459081171f4e47541c6834519d227bc1f0847710c62194572820080d7004432a838d03c214e47648e6514f211dc0358f0f0f97014c64a465582aa14e600886550a711a0e00886558286078406085558316071229cc1e11f1509ee193885f078e09ea254c555107d108658687ca85530aa429c8fb28767127c52b4213869a1f5a008c0c30726078400881bd04260ecc0ab83e38b6a01ac75d43b3800e2a7c0578159078207bc53d8ba515f1084e06181e1002206f40ab8b5b000e084c57687c88023030c008435586aa0e1a085c3e3172d035e2df86710ae901c63f684a90aaa25bc1108c388023035c1c8838d084207840ab8119189e3b241c9865509ae13741c981e1189e3b240ab811900e204540aa8683001a19541268547097a00442d585b102162cdc3ad401183c20554627839302ae0454341824d14b22fac08c8b95002200347648ef9015e05641d9835d08fa2194559821b22ca30341db8c108767185437f84f1105a0c0c21e83b30f512e563f68a588cab070c029900710ca3252210c38d0722035c62781e102ae04647648ef902aa1a0c53c8345001a11d423b84b506ba219432a84350842014c2df867115c91bd68488b93044a087c8158bec8aab2f6c5ca426b80fe414c19d410b8bfa215c135843a81af0e341c8807703c2030406b910902160cf40f08077049a035c8848393021616dc2da85af204e135c26e855501aa1a0c5ac800d166e1bc45e2455583c20e4c0a881b7822a2d64100410b8216418411c85850e7e1a0c2aa800d19fa34745a685fd0eb5042e1a2810b02863a8434181c507c20cec89a800d224e11d41ae8d1d1692190c0db410b868a054477d8a51022a015c23a847708f612c4432853d06b2042c13540d780ee0784126839305c2046440c815101ae3a84341800d19ce1bd41a281c304ba3e748038f0f06ba2f1605781590f7a300c5e246f5823242b419d8477096a414c17886f499cf1a9c2aa84d08a7b050c29e4bc5967a1ccc5d28ad995b22f12609c5fb0c9d1e8e79d88fa883f088c1108c12810b0df4042841f036d125e3d18ddd1ae209dc68d4159892e056262dc1c3200d1f066f387c119cd2f0e042835c883f107c1af4b5990ca446c500406b88d601aa29ec03d0a7921de122887684d70c0c1358a5484373b6c110821b21392ace55983691786312c5d28c5a94b329647c8892912be2d644c84c7d8f7a31d41938c7d0e65348610a8d929a3f106456149bb9376) (ReplayFast.packedGroup 6 0x62c77d86130f8d0e9e1e983150002007c23783a708fa0faa1d3c1dd036a0c5408d858907da000c000838f003e150c18a83a7071e00048ea807519890f4e18a81dd07a6065c78f89f508c10f4e18a811b05f6475440680730f8e0cfc25b858514f10c561c78ffd062a065c410864d1bca0c9c1e987bc8c9b3ff41c78315032e20840ee876304010c56397838903ba11843168f2905f600041c7864d1ffa15c446c8315114e25aa18acffd062a0b44166899491b33ff445e8ad513722adc18a464d9ffa3ca42b8838f21f62c8446c8e5d1c06193427c82c9059a26d2453c9f113f627a445388be91b322f47fe857121f62c8472e83f309f227b218acffd0ae20c547fe85711642394c2b28ad5148223642528a4c8e5f0e3c7948001003e1cbc508c1dd000203f407f8cc50a711cbe46b807300ea1cba46bcf8d23a51e1600580150f090c5657683150dc21b6c382873714260fcc50888d7148e28ec3528a42942343e478284f91421284e52490fb1425292646c8a4d14921a945204b198f7e447c5bb4af58f7a0c9c1b38369076e383207dc03501f607e2340c1d70d0121460cb90569043012c2b841c18842070442882711042336a3c3c78714f919367fe857103ba1184309864d15c62bb656a83f3144a27545108561226d2b8e08d87c71d912b5645e8a39146a159c89b4ad39ffa15c2560c389067a0cfc674482d823607741eb882d1d912ae615d85d3149d272e31889ca955b316c322831091e317cc15d478391e21e0c4808a8384ee29ea3c1c2790f0529f65418a7d15c508565608215044636b23c3c787155a2ae41b48ac19ada08746964ab998a6087462347878f860da43c34aad842a088c63183691b5926ae6188c2f04323102003c0071355260e00389828b83001c2e04835800e20d2243c007090d1f2600387c89057001c4154aa9800e32ca552c00715d91206003848081c3001c0704a9f800e2e6a25ac007096914e6003853890ef001c43b4a8d800e3302545c0071a052a260038cb0950f001c56043ef800e0fba1f5c00707d50426003810891df001c4774a85800e321a3ecc0070fb129fe0038c6a8bc3001c2f04a4b800e292a500c00714011f9e00387e6831b001c0c64179800e05e253bc00716cd29ae0038aa4832b001c0ca4865800e219252ec0071719294e0038b3689db001c2764a4f800e2dfa2edc0070bb5268e0038ad48b1b001c2c64923800e248a431c00710c515ce003857290ff001c43f4853800e214a4c2c0071345210e00388429077001c41d47f1800e1fc23d9c0070f65000e00380028ca3001c3284757800e1d5a296c0070a591b4e00386d28f63001c3d84763800e1d8a3aac0070ea91b1600386c48a8b001c2a2473f800e1cfa315c0070c55188e00386228c2f001c30b454f800e153a2b7c0070add126600384988897001c2254431800e10c2224c0070891111e003844681ab001c06a42bb800e0aea0e2c0070389219e1228e4c8f4f001c433476f9e1a1d0e003911b0d891bde13f89008ccf003474044e580761bca264c001003e1bda252c1d70a02026c33387be8937052417343d7800e07741eb448d800e2d4a214c3c10786240218dc1b506fe10a2188c00715710c3e1228f9c83df144466740b38b322402008cb5b22962df2003c49b16f2001c0f78011153e0da41e18ad2802302cc0088b6b14ee2c640f7c0b3002229fc5b58a4e816702cc54680b3000e0da459f40b389361e9c0598001000e29ac0f787430d561dbc7ec41ef8a3e07bc2528007091a0c3c264859500a502ce18784f28023001c016849b03de0c3c5298011150e2a245428aa9155a2a2c13c80b309ca45ac18d8a8c80230c4400080af000e126c5aa898500210c46003849b16aa0174188898595ea07bc146c4a500860a32008c05d03de1e9c003830f00223cdc52e431186222612008c043005a1234252801096d7052c03c4b0d800241d224dc49b161a2c661b48006961b001c5448aad07822a7a24dc007212a14d424d907703de29ac0578ba514ed2bd61b48af4958b422458c45c18c46170255fc393000223d24ddc261040126ae20891531355260e14f89a2908306dc31242418a0609023f2c6370fc91896312836306ce322a312c9bb192d0cc623e8330861b2b14420416f861a05ba1c2c62507090c863238982833f1884586405180a2067a0b8ccff089e05c20e7c1cf0641187e30f8abe95b7076c2278629000233323d5ce610f5526a61878ce2932f44545f74331890a0cc2078c2cf01e111ee23d89969307174c8a2473b83463e0a347c1d507fe3ac21bbc09b02c20d240c0868f0dfa1c641bb86090e7519be337904692f32b6c1fb897913520a544c14b5b8392072c0e688828e5f07743974ae39a42354a528c2831c6525d6781865309e125be2da80789203346c622836919f51e4e1388a7a8ba33a9c3c98fb712e906ee0dd82ad1201145628a85d0906f3cd412e8c068c9b1934828466593be0c0449c43af823e0eba2dac00104a5012e180810103ba227c572804b1e2e400c8e9404b820200041298a6b00960c045d08ae505f6077444f907d185616d43328a510f930774000801f00ea01cc0a281950e5d1996000801f03763e9c05380a312de32aa2dac2fb03ba000400f8ce900ea01cc0a2872f032a091c42984130bc107063e486648203))))) (q (q (q (ReplayFast.packedGroup 6 0x136e894810889ab135426d474397c231e2232c85508ca33e41e28e3484b314bc12c450f8c922cd2286c14302920712016c02d169e39f45f1404f88d611dc2c180d6806b00e40278035189500be5978c4d005e32e2199c5110a1a143c577912a819f033c19943b18e860ec23f3d0f10add1f561ac8a7506b51b9e48f8c788a4711dc2378ebf14bd11063058522870f18bc87285e8861f0b7403c40198c4200641c342a78a9602b42ba426380e601d440f4211820a291401c41ed95b61e944a841318ae243ec48040cf85661cbc3ea4091819e3d5202ac0550a8e0474092809103da04c41318e87038621ea0f6c05510ad024602a88570262015474384af04220a9c05084af00aa08440928f9d1d0e098c01c81ed0fce0434048830f026603cc220893913b2276c180863d13be0bec22c89cf0e4e1cdc58744419d5e25c44f98817049a22e2187c90308d21b9a098c0550a8e0154187849d00aa11042d8813088830a9c25781f104b213b41a98263068600f2131c4af00aa3e741228e8703e2093c1318bd90b6200cc63a42639d0e12bc02a8211054e3e7412782630386028423781f1048a10c4220837484c73a1c63a82631d0e01540f684af0422049463c8f9d054e09141ba84dd123e10961c4842484c701542578f9d049a093c10882a3054e091474381f1106e098c21880a1072a0d4421983748fcf12bc02a821105463e747438245062a1e0c02a8f9d048a0c5425782110546033c7438f6106650c5625781f114960c520c8c18b03211c7e38f8ac306b6147432e81c48b7716ec0d34755953e1f9a179c2bb05e61d523d9d0ad17e91e4e45882e68e5f09fc3c947178c4619441a2417982f20842384c8f909f223d21f3c33d07cd1bde8858a708073338461a836919d500ce2d584ed04b100b6019802d00722ef22fbc58709e516ee2dd84f28be317c42fb82ba8ceb0b7433a834315751bae1fb904c8dcf33b447f421d843a34ba369c6d31e2230341e18c1a8da72f4c5eb83b517a91ab604788e08cc3475c2a490ea8c9b18ec340462b888a15c2309c53105750f1e65e83c71ac9183612b8a7a870718ac0f287b2865b0dfc024427d84fa1bda157c1e31031068657490968257076431c806508060b6c8af90471db218340d281a1025509b645e893f07ee24f20f9c3450ca203760618345018a03041c68003065a0712056c54b05fa09b406e8017003a09a475286a720de17e42f981f3070618848b682af015a27bc803852d07c502b60618079015a20d21c1c54b05fa09b400e82690bfa269c2fc85f303e61a541c1835f0eb5150e06280c114d5142e47388e1059a2372226c44d1d7d02b6240824704a6143c05644b59cea4132256c393003e11ca244c00307c103ee11b81830a15032606480fa808f011c8344487808e1982222c5f911e1110e2248310887f3dcc53243b78fe208421d1c11907ad0d961ff82cb1d5d0cce7018d4304f236f212cc49d0a8a098a023c04706ca110c199843f04b20e8c22e83b706ca011c56383c3170d110e22183bd1595110e1da8046876f10446f284b48747096419990c9087e121c023841107450d960238487076e0d92220c197087910fe023848706cb0d941b48b82880b3a8406f826e87733c9408243b784b20ccc5948047090e0e8e1b48b91076a2e8a12cc047090e0da45d6419183220712040c5f310a5011e5ab8487008e2af412c8b5d066602048644259890e011c12c844508820e241c78ffd16d208d451e84f9147d096612c838907220e3c2228441074625644ad8b6909f22d74215895c87470ccc222808f16ba234c2fe91c711a909661998c6116b908d6216816d03be0662040c3b916a210442028b68808f121c0238081067e298c256844281031a84373808116960dec11a87090d6a2c445ae825917662da212cc33305d242f458e825b04b20e8c2fe836116a108d62228441087e278c4f08391116a023c49d842d16b9011e5a38047046a1bbc355848916d108d611a83b689130edc199853515ce12547a28221042e2cc457f84af1d75011e5b190830dde1aac5b48047095a298a023cb6321061bbc355848915ce00c40238f4515fe088c84d8b30895b39b4573408181022c42243ca91154e0ccc2438a8115420ed454d8549164e2a641b18aaa890f2a441e18aa0884b341c22d82ba876f0d0c5314333876e2a441db8425066510161b3836916950ede1db8b6917460f0419943b78666101419e836916ae0d9c5a583c5076e2e6455e8b5116ba41cc78f847d08de121477084ad1799101619984051739110e19e8b62880b121c1998b57080a0f141db8abd16a22d7422183671695110e1bd8b9916e22c9a202c333090e2d1c5ab8597088610fc84186eb0e2e10141e281291d36030c55e8b5d031a3c6a243c33307820da45d1442587822a821f6c64b0d590cce1998bb6846b1114221823486672abc1b48b6e808f128c22284430432011c0fa8af706650fae2e48a0687d301d4039851707d10f4e567824508950e9e69f83691a8d0c56556857081bf077417d8315096210b40b686130c22192c1c4914d084a3a9406f808306ba11d41d380fd01fe121c241878e874f0c540b6842d10b9037e18a816d085a12c430884250c960e3c0ee81c51032210c08b82e101be11dc0e186d3198d0c560ee831502360e9c0ca81c508c2) (q (ReplayFast.packedGroup 6 0x25cc31d82cd1ff50e1e18d88ab039626bc1c389b71ae626bc08d831b1156181c1fe88571d9a154c32185850fd626744c882bb0652026c32084fb06f10e1e4b989af0c66046c18d88ab03960e1c42b87eb06523b344ce809b06f240d430487270e6e173a1c3c0f7063622ac0e587690e4e1a441c2c08f027d04060018100863726440008391218e0e1418d8c78870b2afc165897286370acc0008391135e3984370872d218e1152175c00323a5012e001804a85cb00ec43d9098855f215c4bc896c855332941b48e28854b16746f642959ae20a541a18e5e852b0a5470384bd044609fa14ac0790296119213fc5110b7e215a13ac19110250886537822304422f2a139c67916c104d6032813484d30a6405e83d284b71e0c3c4827f04e9095e3f383b0847b072c0478820845f0b5c26287bb062e182c3af4229871212944d041f78dc6279a0dcc1a700a6067677c8c4f055d063e2539011047d059e319873b2079056e30281a5193503be0d2860480db0b8463c40498002007c175807300920f5a02dc00303ba037c02d89d901de1c8436a815b05f628240b38a2702da1c042178a330ace01b20b3cead205e095467989fe82b7037c51880ef0e321d944ec830114660a9478240ef81be03bc1808a3281f3000c0dc40ef81be276402d800303ba178c2b380ef031e03e417d8a0902ce289c036c06d15ca067440285e315ca037c17d89d90ace016c0ee8a1f02b628244ec89ff20fa095c8928c690d9601142f6419d81be063c4ec896303ba056e60f8051103101b606f82fb13b2000c0ee8001003e24040ad827314f6227c7528267151a09a400e847708fa11bc036831b06b9059e3b08603143e0e5c11c415b8006037c17d8a0913b2016c0ad89ff04ae29ec7538a5a82b7000c0ee889e81f3037c4ec805b0006077451882fb14120a5480589fe81df037c4ec85670bc6016c00181dd03321c040ad816b144e0fac4c7840d14121d841cb8a1f047228c42b882d11c05016e06f800303ba27641808a330ace03bc0cc870102ce05ac51383eb1412016c07c82dd146207dc3b686d70c060e5c3f440f9833a276202dc2b30ae20b7402d89fe81df063c07783010ae20bec16e907d01be27fc4ec8a0904ae077457283b701f107f662c8c6f0432312202dca270cc6016a07cc0df131e0b744ff80030096093c4e081fd052103be06f89d9060228cc2b38003120203e4077818f056600040ee82a905ba2064518809305ca29ec13b838503f60bec50485c904b607dc3b587650d663b3c121898f119620e441e89c1094e141c2828229045608f402f84c3045e3c821c2ca3113b2159c159807f0f1e3d0c2bc8387054b172415242e585f60aa418080df05ba28c489f89d91466159c1598a091d4a17240fb876b0eb22c6c7a1890c8553037c4ec83011466159c00189ff05f6282412b8a7b1d4e0802152c2fb141106764ff91270c19016e11c805b143d050638a867b07b206940ce4117920e0b9463c40ff979221c461440fd8002007c3c2400383ba03fc07e82fb00060a9415481910282045c62142a9836a1cd4241847b13090a96508814b000603f407f82a519be120a001c7c30002065c0ee801f0316197415483850e7e1fac001851701061d6a1c2c4df0c92000407e81dd003e109c1c28cdd1fe23d24500438589be0e2c324861d1e06050c3ec42a983160bec0cb80fd0cba3a443e1800101be007c1548385098e108c213853b19ba186c27785d70f1e13545ee453b9e1a154423e846f0a9a162c30b8bdc884f109c60c442381fe000400f8aa90eae109c54b438583160bec0cb80fd0cba3a440ee807f0e7e0b84627875713f2186c57142a983160bec0cb80fd0cba3a4407f87c3070a0774154842300fe0b84764442381fe03f43e1838503160bec0cb865d1d220aa421183010002037c00f84271e1a106c23e846f0a9a162c603861700a62f7457042a982960aa42e044238316065c32e87c30602000400f81290846337427785d709aa14ea3abc18b01fa0774000801f10561d5a32ec7c30a6a0e2c414818b10fe0d648c6835b08ea197400a882b10863a3a43fc1970eb520a629887c3800203f407f80df04a61cd40f7824a8b83014c63c453b8ae21f5c4b28d65184a39645598da683b7076c0ec88ce8a23412429d8c78870b14444004249870a0922196c5dd09e104ae262812a817f02fc19645898366260a198c5830b8100de2c48330805f00dc017453d828a14f2093c127057519b6047866c8493092453f477d8e5e33c210ac2150f8515561598554810b13b404242a982320aa229cc4290ef90a960a48538850320a415282f284eb09d41408cb490f72aa4409421d844608723c4c90114f609cc3c144e58f121cbc2728c5690ef000400f826305f1215e4c9887b136221fc42b887701be23dc0e989b5114e26e242bc99310f626c47fe8931039a21fc4da863f06321b8442b87731159229e27c88959676361a43fc87b071e26c243dcf91132521de4dc893110ee215e1c8885690ef26d44c98fc31159215e580899290ab07ec61544738b0a23943248553075215ac23982ba906f0b9c17081e31a1d208627c89ca903f31e41e18038902f075c0e88918901b07340eb88948fe3239c16589548e9f17cc2fc887f10ee1132272c2751891055e0828ea101b213943a78b8f02ad) (ReplayFast.packedGroup 6 0xbec54f8b4280ef03d45ac824d00ee17f43ad807701ea16b422283e301860e4c04f834481eb000407a81a706020e4400084c30ece084207ac07700020c0406080c5006619c408285690b0e16142798865084101de0008077034e01dc159864301ea161c2de40f5800213cc03bc38d00ee03d4000830105fa043426a8643036e0bdc2c38ab9149e13b45b9912b08222c540618393049a12ac1dd44d581ea2d640dbc0010ece0c04108407798ea0bdc5ac858705fa190c07a875b0ece09341c880c300020c04431848d021a18a427d81b7215e1ef42688076821b00041c88629072601f477387670e4e26044b4892911da1a4458240f586020e4400084c316b2190c07a810516b20bdc2c389010182031442f84ed010a0714086829b024a135424b806906d234ec01044d5872200041c989d9120627cc099856c89a73e445814085810a2f0a261c10501ea00e20f5c39100020e4c4c788f3136607ac03e449d89f228e224ac60b0fc9123e6b48c5106d23542246c0c501820e4c2a18a9f14b9100e00083931a0a100c38444698b0a1982224c07d09f234143b38994881f0564019849287cf2aec2c3803301410f4e0db8386824f341c68f835b22a637940e28015003a049a1c3c6251959042e0858af51c9d0dfe06d876e865b0e1c85c42ab80060c0a154c5af09a614b4181422187c61874297855701f6094a0fcc49503f107ae0e9889480ab015415541bb885232e41e28d56829f31e465085110b320aa2090c2211841047658181b1029e0b2423440678b7e137426b8615040204740338ea6823b1d0c0aa811d1d2a13ca08ec74302aa13cc42c82010b7e135c26f86ff0c2a1a542c381eb104e048432581bb023a1dc41268cd480cf21641008a93024a08ec37b806706590c560a3803b0296000400f882b06fe248a169c05305c21d0a15ac06908521ada137c26f1272237415f893684df09bc47082b511bd09be16582b9128d096663f850b05a61fc20c1c3a7189500ce29a803318b504fe3ff809e806714d401940f5a24603cc07a893e806700cc2d8849d04a604fc180826e827f096427d803304a60e4409f862903060f8c25e84f307a615fc108426f871a123212cc5ab0b621514222877e83070f8c2d5803309ae1274153812082d702ac669403382d6135c01983e3049a16ac2d8813f0686060c155899703d60144122803d0356334c7b084610729060e24e82a6806708dc0c185ab0b620f8c24e803309da09142c9416b846e060c09f849d04de176422480fb0a923bf40b58105027e13cc12c426f84de091418a426f893a16ac11b818309ae130c09f82a7081e092c07d85490606155412c826f07ce15ca207c2370306135c1238a4a84b30f8c210413f84b217e42f98623081e04fc5ec4259881e000400f8258881f123c0018001003e0f8c2d58343189e1354224840f217a3ecc27084270495138600084df04a5135626f800104a60f8c26b84df0b560d0c77c848f0006000424e80fb0a96187400f825309861fca247c3e3091d130e2b480fb08610f8e29a83e285db1dcc1764483842e2cf212ec53504b9096624e8a730696096427041cd83ae073444d447b8136140476389dc88ab2f4c13b8bfa885f1044672801d06b507c66048ba51b1106e60dc81f109ba0b9a0f8cb0d048a06e40f8846f08da1ddc17082a110c60cf40dc81f108de11b43bb82e1054212bc28482d78fda1ea406d885883730bf423782d716ca06e418084271d2a3c3c64a44279d42151a16bc74303730bf41808535068611bc23681f10eee0cf40d38053175e06e40aa80e916ca3c3c21388bd1a0244c416b8af3139e29a44ec44278e5e12a2211c393003e196422442ad9d4a1e3a02ac0550559103e2ec8f02881b019426643eb80461d4482543d3820a1abc01c43cb8c02182429443b1888a0c0a186ca8906190e1e00186f2870b3d4c1ae41318bc604c212cc53304b10e06082883100710d2600191d48637078c83043118ece24b2163c24310320eda09fc52f0621043e001880280fb264409f807d11ea0d244be810f12e60ae482d89af063622ac0e880f5058e215c3ce82df125e214401c4349827e25cc2b3807d11ea03d418d88ab03a2264431a904505961b74363828904aa0d2442b82e7221e3a544d24349863622ac03e88f5027e25cc4c8879d125e0d24325807d11ea04fc4b98991208a1b6c39b8567096215021a4c13f12e601f447a89af0d1e1cc43719045132104fe4db82fd00fa23d44c889730596264403e88f5136e0c0449780f3063622ac0e88987236e3d3a03ec99100fa24bc06f8f91135d01f603e89a5027e215c2bd83f3063622ac0e589730aca26441668adc827f01f44d2813f135e0fc46b9413f827e264433a897d056a25ca09fcf2912e6264407b831b11560e244ce8377011e26b409f842b0d2226dc36d90de80fb0e1c0f18991069226dc1c082390b0a0e5c57182b321be25cc36e86e101ee159c386869700fa0f2c1b4813e8703264442b8381059a25ca1c0c381063622ac4c88349136e437c370869707090e0607b897286930e1c0f1831b115620544d6808f06920e244ce809b06ee0f0c2074349863622ac1c381e3011e20544d68f250c8e0ec411c85850fd6001c6498973069203dc4ce8c3d07020fba1d8c38703c620544d68161063622ac047899110ae))) (q (q (ReplayFast.packedGroup 6 0x2582299c01f10d50636000818c8027007c009452f803e244a149c01f052514b60008ac88a2f007c2c64513803e248a288c01f0bb1142e00088728a13007c52b4507803e20ea282c01f0eed13be00087a489d7007c35f4175803e05d2270c01f0cb5135600f85e489a3007c28944c38002450a255c01f0b5110c600f843083cb00040f2448d80022232242c001117d117e00088b28893000445c4445800221f2012c01f004910a600088a4882f000444e44138002224a207c0011141100e00088c287d3000444043c78002228a1dfc00111090eee00088c4875f00044484395800223321c9c00111690e4600088ba871b0004454437f8002222a1a9c001110d0cde000888e860b000445742f780022302172c001112d0b5e000887885a7000444c42cd8002220a160c001118d0ad600088ca8563000446742af80020e5213fc00111a10986000888884a70004464401f8002007a126c999125626845848988837300cc0dc40f981f20fb2113c43b14aa0c0a107c8530be2104c21d410f81b600ec0878afc83fb381c13c8dbe83e719141c58ab8838301940e041bd83c2213c0de41f185920b3442b41c18cde417207cc0330fb903467d09124810f0bec04381f100e60e4c00f80750d7207740018a6d1032093c836408783e20e4c00f808718f207cc01a80d1071e0d0c1808787055d00d60f88073010e000c2ca864909be2a9401a408783e20774001838f0726007c0fe864905f601cc26f838b154a29b41f4889f0b7e2a343c380f91a02021c21781c083fb07c40ee80032016014a0f9c1f103ba000c80541f183e20d0c0f58c79067e0e2c180838f07262c7c373811f18ea0d741a58c8121b2096a0f8c34303d6165412790390b063e8c1728035806a44f43c381830d760c120f5c5310a6e06ee16081a681a3000c03980d0836f02b42b841b38c3229843e04165931e05944c641a191423e44454418b811e3fda0b7c57b03b2023c5b080b9044e068c0d28f3d03020efc1ec411d80061c02068ca6d105903160da87f2815302a44b840c3935609dc0fe4077803a003440040678002094a02cc0af00ee00f46c78067044a030c02c811d01a205bc15080c5048a000483a416f823a03443788245018a16bc169411d8a6614bc06282a101eb16bc1704059807a019c11280c30a6a12e48018e69215a00f403382250186080442c805100b216dc0e18c1308be071420a89a881a316dc79a88370372193a02cc20f00b212dc734803d00ce0894061820110b20aec130841301a20c6c8ea82dd086e06e479a40d185ce0cf4596406780ce305c5e983c5181d02be19f80771b1e013425b834310ce03040578537018b080442c86c50576104c42340af815e030e5998429066d02be02684b70402216443380af20da3c5c1218477108e105441a8078818308041d782b4815f21641878e77117a26ec26282bb08b6346203bc1fb007a085c03b80af01820d0c8bb40c183f6085c057821901820d0c67b40c1878a0d0c59940af981e309c6084077807a086410b842916660d0c033c42910b500f60dd83c71a9d000606280c100ce03440b681c5000202bc16f824d0b120b9c01e85b30066030c03b8be90f2a0f4c1b48bf7082e07ca03bc39300fa02bc159803d0ab201dc1c88001089207ac3b380f4815f00f42ac8077072200041c9811d00fa02bc5818f9101eb23b44ca84f901e902be08e840f00ce03440b6803d049a031403b839101860e4c0578ae5150e11240f88d46823b00f4019824d01862ad2068c001023a09340b781231fba13cc068416f823a00f401980770722030c000838d068a1f5427580d1034e155478190711d3a1d6a08ec2b301a300f4019824d00ee0e4406180d108660472092c5ad0b66454c27685e0823b1ecc1a240f583aa03765fc801a81a3093403b839100020e4c03e844903d61d9c476895f0f222652033c03d006601dc1c880c30002019c1c6834500ae037421c80d105ce16cc527875a81a300041c8807701ba10e406884f306e9034603b803d0066019c0d980d081bb00f401980770182031403381b30606177c52a816f2266034657280dc80cf031406081c500ee0c0c0bb82f107220e345618d1c807b00f403380c309d60d1201ec0d116b2000416f8587007a03140608077021a0304062824d0002034416f80f500ce00f403b839103660a6c06e8477013e0b5a086c1c503222ec415840f589a2049459182f10389034606180670002034412680f5024604342df8c79156a01dc1c8840310ad04366048e05180a09fa07ac0670b7e00040688c790722247a068c2b30b7e069a033c067071a093400080f501a22d6416f85b7091903d619e8067023e00f41c8800101ea047464f40f580023d82068c067081e09340628077018602bc1ba84cb030621845d28ac50609019e01e80770722000403382f709e60dd404fc1971685019e033824d007a031400081050316065c562855506e9019e19e8e7716b216dc2c3806705762d6426b84dd0b6e0e3401e824d00ee0e44000839306fe034435f84330f51019e26b84dd067a39dc1c6803d049a00041c991391d82446c082818b032e06843d4403d8186000401e874300ce069a01ec8590402030c01e80c1018a15bc126807700020b7c04f8303164606544328771090a0d4a04fc00105be031406080770722) (ReplayFast.packedGroup 6 0x137426b8137014a032e527885e814b10ac18181770a660a9c05283ec811b041432587d1025a007c1c482df0d4e0d8442f40718c96014c1c7838903c63ca409b8071019602343f582390b0a2b8c04083ef082a14341238066811b05e4794816f011905e60f1840501f905be79480cb085619d41c7816f15ca1fec033878700e601d40ba86751e52052c41a85ad048e109410785d1105d05be79485bf02962a4c100841104f5032e79483890876007c1d4868300f60eac08582010faa434c1a2407180a60e3c32583891e5204dc33a81e306860cf426e84d70fd600cc0b7843b05fa05e40609073019601c20b7c13703c610ac275816f049203dc0be895282df09fc17b816f072909261248953089e2862124c17d089e287431884f90ee61db487c417d92ae251c0b7c56709f20adc72785931c0e038c1248af8826f103c4c4853b00fa24a404d8501039603dc5b6837711d22632095c5d114a9032e2d7842b05fa10c4839902d044102363258389068a331c1f0846b08ee05f432840818fd60cfc18d40538256276422f808d1272072c029808113b604dc04780ca825704ac22f808d1272072c04089db00a6140404d863d07fa0de41ff83f1117a0ca447f87eb13a904ae095808100a60dcc157412b8102276c095813713be15c487d84f91cb104de323845f011a24e4029837301020aec047842b1e4629140828c3e8257014c1b980810256277c00f8321057504ae22f808d1272072c029808113b6035e0478114819704544ef408d811a0c044ef408d88be02044ed805301ae23fc04d8969200219ec3a8866880a7274c0298389025619942a189d90102276c27c80dd0ab2117c56b848b097a3b9c39586790e521c4c343874109fe13f4305812b1272035c47f863d0ff21ff44b480651cf24004045808d034a025c06589d50b7e45bc16f40cb87f204dc06583d8825702044ed89d90c7a117c081c08f05723e0a029c10313a6069c09589d522de014a095c0d7127222f41c489690102276c22f89d90dd61cac33c87270d221ca438983f702dd040e4e988bd02060d5447f89d908be02044ed812b12d10d561c489d2820722f4081838907fa2762081c45f01ae24e40e588bd0102276c081835508472a3c84f860b0f45040e04089db098a25a206bc0df01ad0206040838b13a5020622f810311fe07441c789d90102277c7e9872b0cf2026c21180ba81030c04040442380ca25a2040c38f13b2020445e8939020623fc22f838b13a64174395808f0c1d02060818081003e11fa040c38f13b2040c4ef863311fe117c4b480650101040e22f838f13b2035c49c838b0206274c21180e9089f023c7b7818a8207113c06b893908be0e2c4e9808f0205108e49c845f0c7218cc45e89df003e11cc4ea808f07e220ca1aac38913b10aee22f89db13ae274c35286fd0e8e0aec33489de8577117c4eb89db13a61a9437e87251eca2764383867d1ffa062c49c41b381361a6208ac09b15bd040e04d8c5481af27642a1830113be18cc7e987270e6e035c2f485c905f6273a06bc30113be000c2ac90fb006a25a4052c2b300b1020622f8939148a19b2027c7290d9a0bf48928980803f00cc2f980810712007c321804f0ad215ac2b78717068a0aec2c28cbf00cd020602782af09a2007c2b586430be6214c15d84d5133625d2027c5690ad612b4211801f1692214c04e401f803e146c00f85690ad612b407d896e803f00cc04085fd0ad215ac18080d7159a013c2c380ad1e2e007c1c580a50206051c01d824f0211040e1c787f50aae3402052c1050a5a15540d9401f8ad615a42fe8acd01ae3c0c1808599003e04140818c9e803f01d42fe8f290ad615a406b8f03159a166426a80ad067e0abc08a80a506aa007a08ac073022a0c542784115822a33ba2ccc4d5124229848c8852d06a23ca4157451b8066194a285c50b04a5136e7ff807c809301d402441ad835a136a0c5c1cb031502162768084861b0c34477447389be11ca0b5c51b02d502fe04180be8b1306ac2c4418d800606322c9c2951859163672182b48a47036440d447d82961f220e4c47d0a45066e0e4819a86830d0c1a0443f8f4e152450043418006235c175c0df03ba000c16e84df0b6a10fc1a182eb06820aba2c5c00311ad15ce29b86128aa3000c0aa44b589f22462204c34708110b4e25a8b7483db13bc56d82d303d9142e1cc82c08703130c1c04281848a0a021dbcf171df20eda104c20900cd06160c2904c857b38b415cc1a318a9079e285855105960ae417b4101857a079a01ac101000600d40aa44ab8b0a12aa2b7c0fb00cd02ce0598038854b345c10c8cd0829f053c2cb82a48adb13e42678eeb18cd155e6848557091e01141b4827719e9155e6368c3f04ee31422a9c24500cd0b4e0eb82d2834307d435186570ae21654231401f803e1f32000c0010341073600081cc8aa300043fb422180020882154c01f05510e06000838083b700040ed42578002095a2a6c0011019136e00084da88e7007c23943b3803e0eca291c01f0a45143e000850e83db00040f64549800243c2131c01f04c50e0e00083828747007c1d143d7803e0f5a008c001002107be00081ee80c30004030453d803e14f20b8c00102e1073e00081ce8a8b000445b45438002330a2a0c01f0b15029600f80a482130004084453b8002)) (q (ReplayFast.packedGroup 6 0x21e00e82ae810b007425a891c80b300742334051a0e63c1c78f402f925a1d9c494402d8f16080c6cd401d849e021401682df05ce161c324802f071e14c42e1801d0eb500be042802d05ce192404e853505be2e2400f8b230ab2161c03c82b3003a0e3c2b985c507a60722016c24f003a0214016853507a6052c42f838f07161ccc1c382190a6214dc3ad849300b204a42fe802f0a9210f40bd82fb217601441488277019101468368051061e29ca017c14d08fa03845a1402d8a6a124c02c8085003a1d6c1c38733005a052c01785fd0a3e0682016c01d0e6614d41c384930a3e00b404385951dde118a043c01d15b2147c29a8387092604a401681af00b2021415982e10b160e3c0838049003a14c43ad8085054205ba02cc09d0a6a007402c80a907a60e1c04383268153016404e8535238a04a400e851f07a600b42498387064e2b641e081af10de2cf202cc08502960e3c042833f0566016406080a8813b00743de40878b2e215a042c09d010e0e3c1a1801d18ea0e1c3de875b0b3a021442b82230e65021609b843c8093317c632836318b900761c5801c807701d4039852f017e20d200ec085049e02fc02e801d009200c41c7803b06ea347c1c1881e8093021402e838f0a6a00ec00e824f009214dc29881bb0c3601cc2268109183e04dc3c38d01000225ec7c889290247059c4ca41098f0e215c64280011f2218e44118928820f05dc29d808f0621021600e809c809300ec29b8573149e0214683841b103900ee29a801d0076021c1c7855103d631e40438bdd11fa1e6201dc01d071e021c3f7824f0b16048c0d386e6803b093c083804905c2046400e83011da6000c0ee8199038a341c041912b06ba0d6c01d841104010076083804905c204640be82b302120d648c6835b0a3a2b0c23a846d001a0074041871f088e20d40e381e3032a06a421c85fd10c60bf414e8535037a1bd43eb89bd0a8a0bb413641a985c20acc2b98535053a0be45fa892703c2213c102419580920b84084918d0b2215ca084c1070092042417e838f0ba61914170817d056614c42b98535090216442c781950352126c0a681ad1de607cc49384c70d6d07ce37a8212835b191440e8e8f002e28020cac04905c204242e985730b2219142988107023210fc0ca87111a3e07140d68200832b3bcc804838482130124170830314aa177c14e85728093041c16e8049032a04241818a551f8e1ed2084c1950092041c00f85d32356347c20881090401065602482a9020e19241ac835b1586293c23a80150106161441a8e8e8093041c17583011da6037c00181dd0332341c84082390866077400180fd0c9206542dc83b30b060d5c0248e8e832b16b42b9410785ce0b7c324858709da0d740838194839324d43d7897e832b0b9c32482df0b0e13b41ae801d149e05f4298869515723aa41798d07174e0c0a0bec24f15e20f7c2c4817d053229540e4847509da1264028864906060b9c0ca811c8393093c578817d053229541ef833306ba003400a808303920e8c0f983028393093c1ae80151d7e11ac7ce858902fa0a640e483df06660b9c3248ab90aea1924284417f9256023c1e3417d841a23ac1054179997e0d120bbc40f0ece0e320b7c5f10879053e40f8030828f025c05d413f94b21a9a09cc91700b62542084c1ad0a1900ee429834a8063132c1a18c730996379c09c8197007634fc0188de918ea0cfc6ef84a3027e2e1453e804d1752051c41583150a26090c084413f8b2a3bcc0a741399bd604e43778d3f067e377c0b78373027e31d42178420827f31e401c8d3f027e37a20b7cde9094631e401c832b06ce0f341e78de11bc610448c8813f9bda16fc5a04139807234fc35e86ab1d2e09dc6dc8db317660ba4752842082570a0c01c40e3892a169a06ac1290f7a04e4071812b02b21ccc23c80d5107e365206ac7bd027204fc3ad845b01c604ac0a5816f08f20e3c0f184af00a2035470a81590e660c9c01380671b6e08dc14087450a7e1ad413c8fda82df0c9c1c383c10b2e1ccc1e9816f1b2a2ac4096885682df165c5a640e3827e1ef41b3836901c638240b7812b064d05be19e816e81c704e40a58329068a0f8c4718129027e1ccc41f878b095e014428683290eb6038c085413f827e32343de8479025704ac3ad413f8eb61ef409c813f02560c9a09fc13f02960d140b7c75b08b60e1c2cb85590eb6052c08583ef1e92210442b413f8eb6050c0f18129067a0f8c193810b0782038c0e2873307c6056441f83e518b904e60a58ad88257037c77985fd087619d409582aa826f007c2df41359856019a075c0eb02fd035e04c815f02ba063a052c01f235613845a4408d811a01c40828a4519ea2eac689408d80e2041452280a5011a2aec10885bf03ce09bc00f808f087630f461b885f076a104461d408d814a02340388105148a192c02982b301ae10ec18185df026a2b94429885f00f2331c1a2838f002a04fa09ac5b9120215e42b38957123a289409c83970401035e0528071003e2e2a065c5f7014102961c484df00e204145228053026e029421580cb04220f8c480856704fe255c09a891c8197004457d82cf059a238448880d71231029602984df026e01c40828a450c9610ec00f80a5042202842c382c2814b16bc065408d80e20414522864b00a616141c4808d09be) (ReplayFast.packedGroup 6 0x26445341319e0600cc37f403980a63e4401c412f80be051a08ac57d058a131447d4101866a101a07ac08f18a9032e1cc83d481670c7c059834f0dd2197c1d0869a81670e7c1ce8f2080731124029817d00720acc05989f71f8624fc4b88aeb006a2ada059c0530892075c0be863f06321b8418080ca807305f422489710166014c3df86e10e0a00e4194833d16ee278c1bd83d281971dcc49f4039889205f44b880530c7e00e4065890305be019409e8e770265032e224817d12e2014c3df86e10cf61b6476786df0e7203d44df86dd0d9a1acc31f81010f8a278c61581fb019608b445e4101889205f44b880530f7e1b8433d86d91d9e1b7c39c80f5137e1b7436681d700c604043ed89e310aa05f4029844903ae25c43a984f70afe1efc36e86cd0d6618fc403880b045607e4350869f019622f42ad822e8197032c01c4101807205f4262821f117a032e16e87eb0196272207ac5030dca1dd410f84a6816700e402e817d0892014c03c863f0cfe41540a2807500e6024c1eb808f127d00e601880b30071032e14b89ea816700c426584490166240c0328970816711240be80530f7e1b7c39c86e10e0a032c45e8637000624fc0e58031099625c43dd805f045e1e045928c6709fe13f424888bd100e0d341e0855b01660c746ef403998f200e42658155025e240a065c17d01d2000c49f80cb13ee25c426482fd13922744029863f0201032e2248003127e05f47e18052816705f42248329066a2ddc4f1409d8062132a04cc54d03ae037c2224057950a189c12440078132001c7b0809900ae001c215838901aa379468f850c80af0264003842b00ae0d0c09b85fd07123ff4333835b18f9015e04c85fd00ae10ac22e8ec9189e06743b182910f95015e32a8006801f217c14787bd133e12ea003c0990bfa015c00780990c8e0804003885e80af003c04c809d08561174323861b0c42110c10089a31bca217a007c09d001e00cc100400f813a003c07a80570166032c0d340f588421d0c059c01f20f5003e04e83e305660cf47fe80570426026425e842b08ba191c0088a450afe13ec28188db0402039454289a30f620b8c051800f0955027604c809d026e0e2402b8ffd0bfa0e0417e80f5117a014c059863b04264654370877304b2129449d40f58bfa096c75285bb14b5027604e805705cd027600f8b390b0e0b7c02bc0990856015c1c483430bfa117404e85f50c8e03d4542820081eb127c28b8a8b09e1015e04c845d02a20274431838900ae04640aa80f50689027604c809d08ba04540aa853d02a10456310833f204e02642fe842b08ba08043b183ad0712091c2a440998132191c7918079014a3ff404c86471e46041441b40999e4a19543238115003e0fb404c4115834e0dd206bc31d07b502662ff89250fd102261588195022a28e41548955011208f450640898112045451c8195021e28c41548955206a1cac39c87270e6e1ca436381e10c7a2954029857121f609543f080f702620a2406c82810796087442b4089822a28e41588195021e28c41548955206a1cac39c87270d221c94767863d03b6212442289c30a0602643458b7b047e41ac013808909ce035c174818f1f6a014a06bc1951386140c08a8a390562043c51882a912aa40d43928ecf0d1621144248b7b004e022439587390c7a41ac04c823f09ce035c27a824100863fa43688a0d0462011a154c195021e045451c8a3103b63b9c393873705f62c3c506414f81ee1a4a08ac10f14620c044aa82fd032a18f415887df1419043e0878a0d032a0ac408a8955047a28e4215808f00a603dc1dc8c3e822b06547fe849d147210b42b890fb1cb9043e17e819514720ac417d89550396023c08a8389143500c602e814f006231e41da810f1bee0da463b40b380722404059859b1a190a9e5288cf6853b000c42e424d86821542122c1d71f2e0c4a0b3c24504863c5c2c18ca282cb023c5b08681012a025c73f8324827b074c18b86dd0d0e04f482a400180fa00d414e81ed049a18f40b3801f014a17d42fd81370c2a0cc425e84dd0a0e000474c8b1321522624304850312be145417e834706a205944c0416782ce265401a829d1f22093214ec167006a0e2414883051342026c499807d132a18fc182808f1f610a4633a8f290c96078c00f85f5026e18541988343076e313c13dc24b00cd093603e81ed071a263c4968ef50ee61b820b3c035049a059c4948f911259059e13d8fb902ce103a13dc24d131e00d412681ed04df229c03e424d806a01f41c4824d12560f1c7e18988849b00d403e850104da13e4126426d80fa1404318840f1252026c0e5808f1529093603e91971f5e104a0bfc1e30b0a2b8a09ac17f0499007600e813484af007426d424f803a154a104c01d0411073600e81cc80fb007403e4249803a095a10cc01d102d084e00e86ae84230074384404b803a012a030c01d00c1083600e8d04841700743d541c3803a070a102c01d0d91080e00e874c83e7007489841eb803a203a0f0c01d0c9d072600e848c837b00744a041bb803a27920d7c01d143106b600e8394835300741c841a1803a254a0ccc01d1209065600e8a3482fb00744f94177803a28ba0b7c01d1415042600e8a2881c300744fd40c9803a246205fc01d144102a600e8a36813b00741be915308560aba033c01d00cd)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c1e485a3019202fc1cb85791dfd00967c0819a801f0e240074015835a02a40ca82190abe0662007c02501be003c0278015035a032402c806500470b9c04e4015804a037c0078015000e013c029802301c22472011c007002a003c029804f09f2319c3a880570776008c1294057800e00540078053004a037c02780570f42245202bc007002a003c029856d009d014e51c849d1456286c31883ea804b003c00a8007009e0e2402b802500a628e451582b10246286a029c1b309f2319c3a886970cf61b5c37d805b011e014c0e580b906e228540d19015077a060202dc3bb160e094a02bc1ad034202a40d78109160e1c7433c818a804b06844ab894b0f1a253a007c08d004a192c00a804f01be077c82b8389024e016c02b83d3031a003a02dc7bd00660c9c1e2810b20e6217a012c64b002a013c1c48585149e03e401280df00f2016c26b83e3067a2a743de8733064e2b641e0848280b716143258389149e0f4a012c5850c960e245278025025a11a419f83d2804b0cf4325800700de06ac21d8460802b016c00381a7071200540468024806f137428280fb09e10096008804f011200dc73b86a706520e5c038802505b602d407080f301050386054827f178e287205ac2e50342212c4a540838abe16941e484c50e1e06b40d0867d0d1a019404780b480e30674200862f0132032404280e0806f013c2ca81170802009604c80c911c2014c488401580b6078c08d80250016005403980fd067200dc0dd9063164e0a4a012c04f00b601c40448083023600940dd8b1b0822418c19e848f0077329c11280fe804b013c02d80710112020c01d811b034e0d0c0a580250c4a13140d681a1011e1f1c25b87bd0d82217a041c1e31d92063c018403b80b63cb40f1804f00763b241a1807500e608540ba82c700cd00ee02d80710112078c1c48007009e043c012814b1636104420e90630e7e0cf40418c9f194e03fc1ae8597044a0d2c6b8402582363cb40f18389063603f401d80750a4200941d28ac1080d043e02d80710112046c003804f03760d0c1c384c50152157c2b8829480e308e4794817f0102104406a405b80b606a4038810e837732dc06a8f54835306a40d380070712013c26281bb036613e429287490e6e43da0ddc637098a255c4a6894b0af62c941f9855f22f906ce13f8053143906a600380a9034e06840d6808f039602fc02d8071011218bc1f9855f037e05bc5518ef3194901c60d3807080b7016c0d3808c80b7069c003805a8333013c0d68059019202a405f806507f5016e044804f07ea06a4262819909f239540e1805a8353004402c80c9034202a439180be834f077c216919f0112069c21680df000e013c2ca81b303520b6c63c41b381be0b9a0d4c0851ca1069e21680df009e415c25880890c5a18441c489f9068e100404c80c91222131423d419d880224720ccc91d04fe1364512405b80720c2417385611c0e3d8c702404f809e016c4c78007132a066406f88ed0802037c2ca803905ce069c2b08ad31bf9066602d81a88247171c0d9405b80fa013c02d82fb05fa24a401c89950ac2376a02dc98100fa103c027803900b60c044ca85c90ac240a202dc0391302013c4e38928809f103c02788ed03a201f402d898f0246265427c8ad701ba122c3a084ff09fa1f3c3e9855d2025016e03e8123132a103c02d8981047a24a442b864b09620e244c689891e56086c334412380b62604207807d000e263c180863d0fbe24a202dc05b05fa265202dc40f009e23b40e8807d0c62016c4c78ee70e8213e439386091ead016e42b805b0c9612c40ce405b80b62654091819880b7013c476807d0246263c4c6863d0bde1c9c34882ff0072016c49441998bc6013c476807d131e0ffc27c84331ca1048e4c6807d000e26541c4878d1311016e027832311d9013e02d81991316215c207807d00020acc16e89770072013c49482fb13024494367872d07e24132027c857000200e416e89770566103c02d81991316048c207807d009e3d9202dc05b0353263c0038995033b0e240ce419990ae1fac0cc805b131e001c4ca8335033b09b44c4419990ae1fac194840f00fa18f40ec83351312026c2808378831f0b4401c417d977e1df460041478e5e07f209ec25b007104ce3b987510eda3e62070cbb91221031e3a086091a79026606383af059a026416b8007039e0dfc0e48ee703ee1cc2063c099039213e416680111129026606380990599031e00383af00720b3407082fb018e159c3d782b30476079a070c007075e172417d83e8818f031c27c81c8818f0e241df8353018e192c16684b104be0982063c2fb07d217240e48631066e157c2f3876b0eb2130c09940999f220dfa029c18b1dd22c9201cc0530072038431f814680731b8433d8099018e00e4003813d128a062c1c489e8827b00e436f873901c2031c0be8669027905f60708fc30131051e8ca809881c300e40638099000e03840de838913fa06ec370867b031504f61c4893a826715ec1f99110818f00e41c4803901be001c0638909026627a2063c6350072037c04c813d0136031c04c81d7114d04f604c81d7114e06ea099c039000e038404c82d9094a22f415982bf07ce2732063c1990f2e01f204cc03900a602640d4841705aa074c00384850712031c1c940998072014c0d48007090a) (ReplayFast.packedGroup 6 0x2401284510e4e1cdc13f8253099e008a012c0230012006482687250e320094516805b207e0bec5074025804600640ec874109f218245684023801202a4084805b003206b40ec8fd30e4a1c6481f82fb02dd002600c802500b2002402382e48013019c011804f00ca006402c800900a6032482687270df213e41b7805b868e1ef2029c023009e017c031801903b20164012800900ba005402981a10f72413416987290e4e069404a809b0e261be44a58251129a13e43a08e8901ba0dbc30584fd09fe130403680b307b90166012802300ba0064027827f12ae009c03280531239009600c8009004a080c62a81a31d9500260048066804f080c054827f138a2fcc82640098046017400c8203001e00240f6802708b21cac39c808f0342255c33484f912963a2425e899b0f79009e01282e48037019435640098046017400c800f009e014c004817104fe0bec20185c91a7a06b2004c237004e080c0ec806500be02c422c87250e561b4439c891d01921e6c3cf82fb121e0c1c2e484f90e82022c292801b09fa13fc260855d0d3a1af4004823302c6121c06682ee80a7005400780350096000c12682dd1e923e9c1258087133612ca011c01904060054027802300b60764859806700a605b403780a9035e02ac88387290e561a1c33c80bb034a016403880c9006a000c14e883508221b4a037c0150032016c826872b0cf202dc3948687030a0694027800f0046019c029820303b201bc0438059068e0dac27c80830822021448e804b00060802042c019009e13343324083823a0214038c4cd007101be1b4808700b2308c7288411031a0a3a029c203216607640d0894b12ae1ee482681850e56025c39c805309f21d0406e84c1097e13f402c837b1c6e01b62ae831c80b7008c13f82e50032011e17d84030b9206b427c8ad08047008c012c27f035a3aac00c40238032080c4114019801e006415a8023142e026c0128a3305fa28240af808f065d00960078019056a011c0bb4023803205ec00782b5009e00e401189171606019404e82df004a28cc8b78a1f0222066c34286910e161de451391d103620e5c8a340258046003c58182b5009e245c032809d05be006401c82fd141245bc50f858d02220092011c0390032003c00a804f04a2287c0118a3309920bf44ff8a09056e03442c64023802a003c01c80230031011e31884f90265008e0bb863104a213bc2f5856701ee282487e8a270bc605ec21e8aa28033003c09c8129056a013c0328b03013a0b7c00c8951060228cc0e882fb1412008c8b781b08047285c0bb8631056a140475b8b2b0ce60ca40238e7707a2287a00cc00f056a013c09c80650252254401c8b03013a01e416f801900ce02ac615829f053206445eb8be504ee2ff200cc2b503a205dc50b8eb7165619dc19486871cee3e6c50f4015801e006415a80150396074409c4015801e006451882b5009e005409c812900ca0b6c0114015801e006451881f3002a013c26282b500b6245c0368f4300de285c592874b0ea21d643828b77065239dc8138a050af201c2037c00f003228c40368f4300b6245c0f98015009e131415a9017066a45bc2bc89ff140a0c2c4e08a67068e01bc3ae80718b42159401c406f811e1a5c33d86fb01720db40d183c3030101b600c800f002a013c5188839056a01b450f857b01060dcc03887e518ce13f427f806f0eba1c5433d812f09ee023c0a080b90736069406b406f801e00640278015146201b450f81f3098a01ba038c1f3098a01c2041c1f3098a285c59280718e961d64037c18f10e901b600c800f14620ad400a804f00da1d2c3a887590e0a04544ff916f1cee31ec50b406d8032003c518804f002a2c9450b916f140a01b202dc00f003228c415a804f00ca1004079813b04e61a2200cc015001e013c31e801902520754862909f0e521cac3ac873900b6131416d80e280b7005400c81d5001e013c158806500dd006600a863d009e01c404180890562076c5158f650e4a3f4437e87191386006408c805b14461d841cc83f1141a0f54194808d143602ac533873d068e102c4aa408d9eca1c9437e86a480b70ac48b78e7718f6286a00cc04f002a01c404181db0c7a0ac40448a2b1eca3f444e187250e321bf439487131406023451180190d4a286a00cc089145602ac00c85c70b9a016a046c3f10225006680b810100320e5c2044083802a013c262808307fa11c4394872b0eb21ce405a808d04fd02d61fe855f09f211042cf408d81060ff423887270d220c0417e82e508061dec01c4083809e005426281d901060ff42114083831e013a038c0150c7a003c0278171218a246c04c879b0f3e4134262872b151e46a433c84fd09fe156c2af8563025e1a7448e830111c203d4293808f012a018c15e80ed001101be0448a2b146218f41588f650e4a3f4464d87191386068c04d8a1b00b20d1c4a1903f00b728e417e8a0c80b3299c19f8ad880af06e43f140538a4a13e413f852712ad0056007819502ee06b402780530342005402c80a900ae000c0ee811b02a60acc361405980a60c040d04057835a076410281c10191005602981a10602065405f857b00a606840078177035a076405480150e06000c0ee82b3201607aa029c04f001e05dc0ca81f3007206b41fe80d30e521d64386868703b20b4407b856501e2)) (q (ReplayFast.packedGroup 6 0x2c2bb8ea7224e0b7c17084771dfe143476b824708960d12005c01100ce003c06c861f008a0a6c14c8c2b0016000c17d819105ce2d9409f824708ee112c0bc400b801e0cb4006801100ce0a64615810502920b7400581c304ba2d943aa82fd048e0c340f0835d01a9002e007801100ce0a64615832d001601141a2801705fa2d9409f8c90802f0acc01c80e904aa002401b86dd0d8e0a2408282dd02920a6414d806701b2067c0228965021a091c18681e108b62fd2008c00f0072002400886b10aee3a9c23b846f002e008c40840178b7e07c464a401180ce0024007804501b2005c121828104120a8c3168191020a055c04881c706321b7436380110046015c0f04011801e0414196800b007203a412a802703c202b417e8010804f00242df80010ab20b241444017808a00fc0138105189e005a01fc045068a01145ee8c1d005e005e12586211f490046022823b1d1e31f2007c03f015a15c4007803f008a0f8c1a28ed5003a019c2a585b30b5a004489980bd040e005c3d6833a802300fc00785b3008a0f8c1a28ed5003a002415980ad05ba00bc3ca8be906d245cc572804705f62a24008821309f62fc42bf4047a17604fc897400f807e00cc0228155007200240178121008e003a026c99b010d011e02282c9099608941b48e04807f011c0268039009e056402a805b005e04a4015883f007e2f44029405b8072013c0228345054e3b54146805280ab00e40278225042e019c153826900a7365c1418cc8809f01145e98283182d0136023803904fa04ac376400f808a003a024c2831505011e29c836908c90116022804700fa0acc00490a50dba1d6431f8067005e051402e80490ab20164026885705c206dc3c78fd500fe15e404985a3048a0fcc214404d808e019c022802f0092016400e814b00ea0514187801f009616cc2d6830304c620d40518735048e214c75480bd104a039c107875a8093011c022802f029600e419f80c0808f017404e8039009201140008046809307c4004402d805a0122023c02f008b0114004805d013a0b2401c4045808a011c02681b700a50136033814b05660c3c89380bd106a091c42980ae808b00e4023814b00aa00cc02680c3008a016a026c047029a052c027889f00aa01343a7857080b70a943db9120808b0da4022827722e50166039874f048620d423e826306050156023805382960acc057404f808e052c15980af008e0b840258075003e16cc0338145029605341818167003a21dc52a861d105e013c8c88081086d013e0a6919f010d011e01c805d00f202741648008806f0c4c85281cc805f00dc00481d304de011c0298009005e00dc027822900f9014e0178305006e00240e9826e809f0b2c01c404780123e4401b800903a600bc03e820d112a26ca017c037000e00e41808009059601f431f802f03120d94047838c806f002401b8f9111e500de00380090132075c47c807d0422225201ac7bf0dc219ec31f816502ba1efc370867b0d2e18fc04780eb02c9009e01181c3101200e40cb82fb16ca033a012cc2b010d008e033833d004a0d0c0198023010e001c1f380a10b0200e4272817d004e13cc01b4027826200d477c87f2804700940558c2b07120d0c01180090066185409884d709ba00e4272817d004e151c865819104ea3be400087f3059210c42c0803786d2242a013c0090b0e3ecc2698054804b00cc30a8131004603640128027015630ac1c482810c8600dc151819106060994178850509c60d440f2805108761ea201bc02301b2099c2a382fb1d41009e043850f07ce148a012c16b006e143c2a74023806604f419e811f1525006e3f1825d0a81006603b8066802b05a40c8400f883e07fa004c019001e076400d82030012005401180a907fe0fc406480bf0fd6094419481af08ae026c8a087270c12014a011c019001e076400d8009002a3b9c39586790046031c4ab818b07fe0fc450e891d04a22892011c0190036002400a802307fe0fc448e8a250692161408d87c68047006400781d9018d003e0048019001e0fc4160400f802a0064004800f07fe008c04c401b80320c0400d82e505fa00e4201815f035a18f40a7401b802a0c040048019001e006c0d082fd02de057c04783ff07e20cbc06480bf013609440d7401b80360ffc1f888e1129a008e1288086803718f40814009801e002418081ed0032006c0d682e5213e0bf4393803908061a443bd401b8036003c043401b801e002400a830103da00640278023004a114c39586790176006c05c40258bc6114c394872b0d9a19e405c808f0049008e00a8009001e0c040f68019009e068c01185e308a61ca439386cd0d224194012c66505fa09442648949129a251c15b9124804706940d185e308a61ca439386870d224194470840d0cc9002601280190406003c01181ed0012116439586790e4a1bf400a804f00b202a44268957004e28b4023891d00b6289411c87eb01ca0ca46798b771cd230ac50e405b8e5619e409787390e4a1c6438d840b01960f2c2e584e9098212fc046831c80b3008c004800f086e016408484f91ca101662e380190406003c01181ed08b21c9c029c7370fc200e2023c06502b603bc12b40258032080c007802303da002422c87270d221c9438c801504fe094c172901502c20e5c28582390a560262011c0190406) (ReplayFast.packedGroup 5 0x1a2002c039001a002c0028033028e05f41b484e4800b00442498005007200340058045099609c4035400580120034022802f0aa204a403e803903d200ac6f8800f000a3a640eb8007026e24b464280348023003401c803f00120b2489e400f80fa18fc0178129005637c402081d704de320c7d8400d8072002c033800d001e004417382df0b5e16dc00c8197002a414414f80248033003c00681050023019c0058341029200446798427004a001c8cf8019055500460a181490682019c00582e104ba006c2358011000e0c0c52a8017058e05cc1af80d4802f0c0c7ea8967018900461708067004a090c12780570542011a007c00d001e005c7b08010802f005c0068067001e002c02281490286009c00f85b30b5a0aac1e98a550a4229da013cef30021005e006800f0016005c1738b8b165a3d243c9809f0021005e0068003001e009c033804507a6004400b82430a1a10640144017808a2fa41b48794801b005c1f1800c802f003c0228043002e0b9c01d82fb07a6013400f8235024900ee02182e7003e002c1818a550052155a00bc00f0086002c0228fa71df6005c00f8cf30096019c00580450fe618745da824a802f011400780431f4e019c00582e102323f5412782a10c550046022803a801f00e4017800f002212f4001807d0566002431f90a50dbe1ce400b852909f600b622584e100a1005e03e82b30022429436f87390dba1d6431f84bd10ae1594436401180720114017800f0292000c0058067068a005c6798e691856021c008801f044e467a00cca55005100462878045068a00bc0058cf31cd216540338b4f093e00447a48b45170a12841258019005a06d42448a52802f0114017800f068a0ca40048493000601f4159800b002e001c1c4830314aa04d458c8060802f215c004802f0252021c00b8df10056041c020864c801f003c1f1800d0071003e01c800d005e0114007804b0b15003e022800f005e014c18d8ab080a7002c0228087068a17541bd874f1a390006000802e80a31444181404f867a0142024cfd5014e09aa023c1e11945009e0058045193a08940134043801601145c98225030d00fe0228223044a132a014c43b000e10d200bc04506f62b62008c011002e009c1e08369195d009e0058dcb04f238ca00bc00b1a2900460058d0a801f00e40058045001e00440138369002d009e005804508a9003e0078039008a2d3c249800b03ea1aa4335802700860a340148c151951009e0058b170786302a00bcbbb04ee2f02008c00b008a2f3a007c039001643841468cca801b002c0248497120201a413c83691865002e00780d9008a00440cf861f00ce))) (q (q (ReplayFast.packedGroup 4 0x3403381ef04f500360ee800302a2046407e8e6a800f001c01c82b3001a03a4007800500ce002401b86dd0d8e0a1414582550ab23d24596824b036a1fcc321807b10d20d12007c00d01d2019c004800700720acc17382e10286001461580370dba1b1c142825500920d12006c005001e00340038039056600440178be90f2a0da46c14011800a002401b86dd0d8e019c6158fa7049614647a48ce90ab217f40f1828704aa2d0a007c005007220dc159800903da082c36e86c705ce0b8408c8fa700ce001c1258fd50c4209541438559001e0bf41568192801f15641819117093e03ea006c00500ce00240038039056600dc36e86c7001a03a414582850ab2095400882e70286003a008c0a51e922cb4062824a801f019c170878f1e5e005a006c007001a2fd4017400d800a0acc00480370dba1b1c033800700723e9c77d824b0c4218740068559050e09543c780a50fe50036002862105663d243c7825516be0a12003c00b000e003c0068104801f019c121824f05ce0b8424d81430542218c651845b03c1001e0338243049e002c0078011000e16b400f885307620bd41a285df0bba39a425c829f002611740e240119daa0d12003c005000e00e2007c24f00162b3c17088370542218c5a1400d85ba2ed2005c005091d001e010849706d2) (ReplayFast.packedGroup 3 0x954000830314aa013a001c00701d20acc01c8001001200dc36e86c7001e09541f182e10386000c03f8f0f0009000e0748009006e1b7436380030d6612f40fd80570022466a003c00107c6001a002c0050951004e123806680230014115400f800a0a12001c005051500060088003006200e4007800905920002008c00f0072001400180090002048416483a6801f00e4001800d800a00240f88182800700140018b6b007a001403c8145029a019c02c801d0e6614842ed900906b9001e002803c80070014001808713361cca001c00d0006001c0ef864b0712415c2588127000a1cca006c2e70007001c00180df1f4e)) (q (ReplayFast.packedGroup 1 0x1c0018105000216bc07482b30072002401b86dd0d8e003c12a84dd005a088406d80130a1a199c00282fd22f20292002c0e9001200dc36e86c7001e) (ReplayFast.packedGroup 0 0x1c80010006008c0064003800e000c0cb800a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25534 : (runProg 6 (evenMask 217) (s25534,get4 s25534 0) p25534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h42 h46 h84 h86 h88 h90 h94 h96 h98 h100 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u102 := (R u38 Z1924 38)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25534 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4390 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R Z5605 u96 96),Z924,Z924⟩,⟨(R u42 Z2258 42),Z6817,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3232 63),(R (R Z7683 u46 46) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4739,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,(R Z6031 u70 70),Z1304,Z1304⟩,⟨(R u113 Z2536 113),(R Z6981 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3417⟩,⟨⟨(R Z506 u90 90),(R Z4973 u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6256 u98 98),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u63 Z2814 63),(R Z7158 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3683⟩,⟨⟨(R Z693 u46 46),(R (R Z5247 u84 84) u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u104 Z2009 104),(R Z6622 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3045 127),(R Z7333 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4456,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R Z5740 u96 96),Z984,Z984⟩,⟨Z2342,(R Z6875 u108 108),Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R Z7758 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4773 u84 84) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R (R Z6083 u70 70) u108 108),Z1376,Z1376⟩,⟨Z2594,(R (R Z7028 u70 70) u108 108),Z2594,Z2594⟩,Z3488⟩,⟨⟨(R u79 Z555 79),Z5045,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6414,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2860,(R Z7176 u82 82),Z2860,Z2860⟩,Z3741⟩,⟨⟨(R u15 Z731 15),(R Z5291 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u42 Z2093 42),(R (R Z6682 u108 108) u118 118),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨Z3093,Z7387,Z3093,Z3093⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4542 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1154 u24 24),Z5837,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6898 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7815 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4827 u96 96),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1401,Z6136,Z1401,Z1401⟩,⟨Z2660,(R (R Z7051 u82 82) u118 118),Z2660,Z2660⟩,Z3542⟩,⟨⟨Z593,(R Z5112 u90 90),Z593,Z593⟩,⟨(R u100 Z1854 100),(R Z6488 u118 118),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2930 49),(R (R Z7233 u82 82) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3799⟩,⟨⟨(R u79 Z754 79),(R Z5460 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z2150 42),(R Z6718 u70 70),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z3122 u108 108),(R Z7588 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4168⟩⟩,⟨⟨⟨Z149,Z4684,Z149,Z149⟩,⟨Z1259,(R Z5990 u98 98),Z1259,Z1259⟩,⟨(R Z2503 u108 108),(R (R Z6927 u70 70) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3327⟩,⟨⟨(R u65 Z449 65),(R Z4910 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6184 u82 82),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2695 u84 84),(R Z7108 u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3618⟩,⟨⟨(R u15 Z622 15),(R Z5214 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1923,(R Z6558 u98 98),Z1923,Z1923⟩,⟨Z2978,(R (R (R Z7283 u46 46) u82 82) u108 108),Z2978,Z2978⟩,Z3866⟩,⟨⟨(R u79 Z789 79),(R Z5561 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2230,(R Z6752 u82 82),Z2230,Z2230⟩,⟨Z3175,(R Z7644 u98 98),Z3175,Z3175⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4406 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z5659 u96 96),Z961,Z961⟩,⟨(R Z2316 u46 46),(R Z6827 u118 118),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3238 63),(R Z7733 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z249,Z4746,Z249,Z249⟩,⟨(R Z1311 u30 30),(R Z6040 u70 70),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2542 49),(R (R (R Z6997 u46 46) u70 70) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3436⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4978 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2826 63),Z7162,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R (R Z5260 u84 84) u96 96),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6656 u108 108),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3056 127),(R Z7341 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4482,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z991 u24 24),(R Z5744 u96 96),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2347,(R (R Z6879 u46 46) u118 118),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R Z7762 u98 98) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4780 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z6090 u70 70),Z1388,Z1388⟩,⟨(R u49 Z2610 49),(R (R (R Z7032 u46 46) u70 70) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3495⟩,⟨⟨Z565,(R (R Z5062 u84 84) u96 96),Z565,Z565⟩,⟨Z1765,(R Z6442 u118 118),Z1765,Z1765⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7184 u46 46) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3760⟩,⟨⟨(R u79 Z742 79),(R Z5302 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2128,(R Z6692 u46 46),Z2128,Z2128⟩,⟨Z3097,(R Z7392 u46 46),Z3097,Z3097⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4547 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,Z5868,Z1174,Z1174⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6904 u70 70) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7836 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4854 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1405,Z6148,Z1405,Z1405⟩,⟨Z2669,(R Z7058 u98 98),Z2669,Z2669⟩,Z3572⟩,⟨⟨Z603,(R Z5127 u96 96),Z603,Z603⟩,⟨(R u38 Z1873 38),(R Z6536 u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2946 113),(R Z7237 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3827⟩,⟨⟨(R u15 Z759 15),(R Z5517 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z6727 u46 46) u70 70),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u63 Z3128 63),(R (R Z7593 u46 46) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4198 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4698,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1283 u90 90),Z5996,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2524 49),(R Z6959 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3353⟩,⟨⟨Z459,(R (R Z4923 u84 84) u90 90),Z459,Z459⟩,⟨Z1447,(R (R Z6196 u82 82) u98 98),Z1447,Z1447⟩,⟨(R u49 Z2717 49),Z7115,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3644⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1943 38),(R (R Z6563 u98 98) u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2992,(R (R (R Z7288 u46 46) u82 82) u118 118),Z2992,Z2992⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5565 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2237 u108 108),(R Z6761 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7649 u98 98),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4420 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z5699,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2326,(R (R Z6844 u46 46) u98 98),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R (R Z7744 u46 46) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4750,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1356,(R (R Z6063 u70 70) u98 98),Z1356,Z1356⟩,⟨(R u49 Z2546 49),(R Z7010 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3452⟩,⟨⟨(R u15 Z519 15),(R Z5004 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6311 u85 85) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2841 127),(R Z7166 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3716⟩,⟨⟨(R u94 Z709 94),(R (R Z5265 u84 84) u96 96),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6667 u118 118),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3063 127),(R (R Z7358 u46 46) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4530 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R Z5748 u96 96),Z1038,Z1038⟩,⟨Z2390,(R Z6885 u70 70),Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R (R Z7766 u98 98) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z354,(R Z4813 u90 90),Z354,Z354⟩,⟨Z1393,(R Z6104 u82 82),Z1393,Z1393⟩,⟨(R u113 Z2632 113),(R (R Z7036 u70 70) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3506⟩,⟨⟨Z581,(R Z5071 u84 84),Z581,Z581⟩,⟨(R Z1789 u36 36),(R Z6455 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7199 u82 82) u85 85),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3764⟩,⟨⟨(R u79 Z746 79),(R Z5308 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2134 u106 106),(R Z6702 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3108,(R (R Z7413 u85 85) u98 98),Z3108,Z3108⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4552 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5960,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R (R Z6913 u46 46) u70 70) u82 82),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨Z3317,(R (R (R Z7844 u46 46) u108 108) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z426 1),(R Z4858 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,Z6160,Z1409,Z1409⟩,⟨(R Z2673 u36 36),(R Z7066 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3589⟩,⟨⟨(R Z613 u108 108),(R Z5144 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1911,(R Z6547 u98 98),Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R (R (R Z7253 u46 46) u82 82) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3831⟩,⟨⟨(R u15 Z763 15),(R Z5528 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2197,Z6735,Z2197,Z2197⟩,⟨(R u127 Z3152 127),(R (R Z7623 u46 46) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨Z172,Z4716,Z172,Z172⟩,⟨Z1290,(R Z6012 u108 108),Z1290,Z1290⟩,⟨(R u113 Z2528 113),(R Z6970 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3378⟩,⟨⟨Z471,(R Z4931 u84 84),Z471,Z471⟩,⟨(R u94 Z1479 94),(R (R Z6216 u82 82) u108 108),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7131 u98 98),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3661⟩,⟨⟨(R u79 Z657 79),(R (R Z5231 u84 84) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z6568 u98 98),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7292 u82 82) u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5580 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2243 42),(R Z6769 u98 98),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3209,(R Z7665 u118 118),Z3209,Z3209⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4438,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R Z5729 u96 96),Z974,Z974⟩,⟨Z2330,(R Z6861 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3252 127),(R (R Z7754 u98 98) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4764,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R Z6071 u70 70),Z1369,Z1369⟩,⟨(R u49 Z2550 49),(R Z7015 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3458⟩,⟨⟨(R u79 Z544 79),(R Z5009 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6409 u98 98),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 Z2850 127),Z7171,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3733⟩,⟨⟨(R Z719 u70 70),(R Z5287 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u42 Z2084 42),(R (R Z6675 u46 46) u108 108),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3086,Z7374,Z3086,Z3086⟩,(R Z4066 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4537 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,(R Z5752 u96 96),Z1141,Z1141⟩,⟨(R Z2398 u102 102),(R Z6893 u70 70),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3270 63),(R Z7804 u46 46),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4822 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1397,Z6124,Z1397,Z1397⟩,⟨(R u113 Z2636 113),(R (R Z7043 u82 82) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3522⟩,⟨⟨Z588,(R (R Z5104 u90 90) u96 96),Z588,Z588⟩,⟨(R u100 Z1800 100),(R Z6474 u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2912,(R (R Z7223 u46 46) u82 82),Z2912,Z2912⟩,Z3773⟩,⟨⟨(R u79 Z750 79),(R Z5312 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u42 Z2140 42),(R Z6712 u118 118),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3118 u108 108),(R Z7568 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4145 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1241,(R Z5970 u85 85),Z1241,Z1241⟩,⟨(R Z2479 u40 40),(R Z6919 u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3323,(R (R Z7848 u108 108) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z440 65),Z4903,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z6168,Z1413,Z1413⟩,⟨Z2684,Z7101,Z2684,Z2684⟩,Z3614⟩,⟨⟨(R Z617 u108 108),Z5167,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1918 u102 102),(R (R Z6552 u98 98) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,(R (R Z7270 u82 82) u118 118),Z2965,Z2965⟩,Z3860⟩,⟨⟨(R u15 Z767 15),(R (R Z5538 u90 90) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2212,(R Z6746 u118 118),Z2212,Z2212⟩,⟨(R u127 Z3163 127),(R Z7630 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4733,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1297,(R Z6024 u118 118),Z1297,Z1297⟩,⟨(R u113 Z2532 113),(R (R Z6977 u70 70) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3395⟩,⟨⟨(R u42 Z479 42),(R Z4936 u84 84),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R Z1499 u85 85),(R Z6230 u82 82),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u38 Z2767 38),(R (R Z7135 u98 98) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3672⟩,⟨⟨Z669,(R Z5241 u84 84),Z669,Z669⟩,⟨(R Z2002 u40 40),(R Z6594 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3018,(R Z7328 u46 46),Z3018,Z3018⟩,Z3978⟩,⟨⟨(R Z889 u22 22),(R Z5584 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2249,(R Z6777 u118 118),Z2249,Z2249⟩,⟨(R u94 Z3216 94),Z7677,(R u94 Z3216 94),(R u94 Z3216 94)⟩,(R (R Z4377 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4398 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R Z5606 u96 96),Z934,Z934⟩,⟨Z2261,(R Z6819 u98 98),Z2261,Z2261⟩,⟨(R u63 Z3233 63),(R Z7684 u46 46),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4740 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1308,(R Z6032 u70 70),Z1308,Z1308⟩,⟨(R u113 Z2537 113),(R (R Z6993 u70 70) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3432⟩,⟨⟨(R Z507 u106 106),(R Z4975 u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),Z6272,(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨(R u63 Z2815 63),(R Z7159 u46 46),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3684⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z5252 u84 84),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u104 Z2010 104),(R Z6623 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3049 127),(R Z7338 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R Z5741 u96 96),Z985,Z985⟩,⟨Z2343,(R (R Z6876 u108 108) u118 118),Z2343,Z2343⟩,⟨(R u127 Z3258 127),(R (R (R Z7759 u46 46) u98 98) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4776 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,(R (R Z6084 u70 70) u108 108),Z1381,Z1381⟩,⟨(R u49 Z2597 49),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3489⟩,⟨⟨(R u79 Z556 79),Z5052,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6428,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2880 u40 40),(R (R Z7178 u82 82) u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3756⟩,⟨⟨(R u15 Z732 15),(R Z5299 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2109,(R (R Z6683 u108 108) u118 118),Z2109,Z2109⟩,⟨Z3094,(R Z7389 u108 108),Z3094,Z3094⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4544 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),Z5856,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6899 u70 70) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7817 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4838 u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1402,Z6140,Z1402,Z1402⟩,⟨Z2662,(R Z7052 u82 82),Z2662,Z2662⟩,Z3553⟩,⟨⟨Z594,(R Z5113 u90 90),Z594,Z594⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6492,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2932 49),(R (R Z7234 u46 46) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3800⟩,⟨⟨(R u79 Z755 79),(R Z5462 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u42 Z2151 42),(R Z6719 u70 70),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3123 u108 108),(R Z7589 u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩,Z4170⟩⟩,⟨⟨⟨Z153,Z4688,Z153,Z153⟩,⟨Z1261,(R Z5991 u98 98),Z1261,Z1261⟩,⟨(R u49 Z2509 49),(R Z6929 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3328⟩,⟨⟨(R u65 Z450 65),Z4917,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z6186 u82 82),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2700,Z7112,Z2700,Z2700⟩,Z3619⟩,⟨⟨(R u15 Z630 15),(R Z5218 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1930 38),(R Z6559 u98 98),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u42 Z2979 42),(R (R Z7284 u82 82) u108 108),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3868⟩,⟨⟨(R u79 Z791 79),(R Z5562 u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2231,(R (R Z6754 u82 82) u98 98),Z2231,Z2231⟩,⟨Z3177,(R Z7646 u98 98),Z3177,Z3177⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4407 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5660 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2317 u46 46),(R Z6840 u98 98),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3241 63),(R Z7735 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u38 Z251 38),Z4747,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1314 u30 30),(R Z6050 u70 70),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u49 Z2543 49),(R (R Z6998 u70 70) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3437⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4980 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6288 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2834 127),(R (R Z7163 u46 46) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3708⟩,⟨⟨(R u94 Z703 94),(R (R Z5262 u84 84) u96 96),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6660 u46 46),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3057 127),(R Z7354 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4502,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z992 u24 24),(R Z5745 u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2377,(R Z6881 u118 118),Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R (R Z7763 u46 46) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4781 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R (R Z6095 u70 70) u118 118),Z1389,Z1389⟩,⟨(R u113 Z2621 113),(R (R Z7033 u46 46) u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3496⟩,⟨⟨Z569,(R Z5065 u84 84),Z569,Z569⟩,⟨(R Z1786 u36 36),(R Z6444 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7185 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3761⟩,⟨⟨(R u79 Z743 79),(R Z5303 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2130 u106 106),(R (R Z6694 u46 46) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3099,(R Z7394 u46 46),Z3099,Z3099⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4548 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1181 u85 85),Z5869,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6905 u70 70) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7839 u46 46),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4855 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1406,(R Z6151 u108 108),Z1406,Z1406⟩,⟨(R Z2670 u36 36),(R Z7063 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3574⟩,⟨⟨Z605,(R Z5140 u96 96),Z605,Z605⟩,⟨(R u38 Z1874 38),(R Z6539 u98 98),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2947 113),(R (R Z7249 u82 82) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3828⟩,⟨⟨(R u15 Z760 15),(R Z5519 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6728 u70 70),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u63 Z3136 63),(R Z7594 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4199 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4704,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1285 u90 90),Z5998,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z6961 u70 70) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3357⟩,⟨⟨Z465,(R Z4924 u84 84),Z465,Z465⟩,⟨(R Z1470 u30 30),(R Z6200 u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2719 49),(R Z7116 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3647⟩,⟨⟨(R u79 Z647 79),(R (R Z5227 u84 84) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R Z6564 u98 98) u118 118),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z3002,(R (R Z7289 u46 46) u82 82),Z3002,Z3002⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5573 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2238 u108 108),(R (R Z6762 u82 82) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3201 u30 30) u46 46),(R (R Z7650 u98 98) u118 118),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z5700,Z969,Z969⟩,⟨Z2327,(R Z6845 u98 98),Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R Z7745 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z300,(R Z4751 u84 84),Z300,Z300⟩,⟨Z1362,(R (R Z6064 u70 70) u98 98),Z1362,Z1362⟩,⟨(R u49 Z2547 49),(R (R Z7011 u70 70) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3454⟩,⟨⟨(R u15 Z531 15),(R Z5006 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6312 u85 85) u98 98),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 Z2846 127),(R (R Z7168 u46 46) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3719⟩,⟨⟨Z710,(R (R Z5266 u84 84) u96 96),Z710,Z710⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6668 u118 118),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3068,(R Z7359 u98 98),Z3068,Z3068⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4532 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),(R Z5749 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6888 u70 70),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R Z7767 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z364,(R (R Z4815 u90 90) u96 96),Z364,Z364⟩,⟨Z1394,Z6108,Z1394,Z1394⟩,⟨(R u113 Z2633 113),(R Z7037 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3510⟩,⟨⟨Z585,(R Z5072 u84 84),Z585,Z585⟩,⟨Z1791,(R Z6456 u98 98),Z1791,Z1791⟩,⟨(R u88 Z2903 88),(R Z7215 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3765⟩,⟨⟨(R u79 Z747 79),(R Z5309 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2135,Z6706,Z2135,Z2135⟩,⟨Z3110,(R (R Z7424 u85 85) u98 98),Z3110,Z3110⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4630,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5962 u82 82),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R (R Z2476 u40 40) u46 46),(R (R Z6914 u70 70) u82 82),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3318,(R (R Z7845 u46 46) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z429,Z4880,Z429,Z429⟩,⟨Z1410,(R Z6162 u118 118),Z1410,Z1410⟩,⟨Z2678,Z7067,Z2678,Z2678⟩,Z3593⟩,⟨⟨(R Z614 u108 108),(R Z5145 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1912,(R Z6548 u98 98),Z1912,Z1912⟩,⟨(R u113 Z2956 113),(R (R Z7254 u82 82) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3832⟩,⟨⟨(R u15 Z764 15),(R (R Z5534 u90 90) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2198,(R Z6738 u98 98),Z2198,Z2198⟩,⟨(R u127 Z3153 127),(R Z7624 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4211 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4722,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1291,(R Z6014 u46 46),Z1291,Z1291⟩,⟨(R u113 Z2529 113),(R (R Z6972 u70 70) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3392⟩,⟨⟨(R u42 Z472 42),(R Z4933 u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u94 Z1480 94),(R Z6222 u82 82),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u38 Z2756 38),(R (R Z7132 u98 98) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3668⟩,⟨⟨(R u79 Z658 79),(R (R Z5232 u84 84) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7304 u85 85),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5581 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2245 42),(R Z6774 u108 108),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u94 Z3210 94),(R Z7673 u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R Z4370 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4448,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,(R Z5730 u96 96),Z978,Z978⟩,⟨Z2338,(R Z6869 u108 108),Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R (R Z7755 u46 46) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4765,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R Z6079 u70 70),Z1370,Z1370⟩,⟨(R u49 Z2551 49),(R (R Z7022 u70 70) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3460⟩,⟨⟨(R u79 Z545 79),(R Z5010 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6410 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2852 127),(R Z7172 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3735⟩,⟨⟨(R u15 Z726 15),(R Z5288 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u42 Z2086 42),(R (R Z6676 u46 46) u108 108),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3087,(R Z7375 u118 118),Z3087,Z3087⟩,(R Z4077 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4538 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,Z5827,Z1142,Z1142⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6895 u70 70),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),Z7807,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4823 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1398,(R Z6130 u98 98),Z1398,Z1398⟩,⟨Z2645,(R Z7047 u82 82),Z2645,Z2645⟩,Z3524⟩,⟨⟨Z589,(R Z5107 u90 90),Z589,Z589⟩,⟨Z1817,(R Z6476 u108 108),Z1817,Z1817⟩,⟨(R u49 Z2920 49),(R Z7224 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3774⟩,⟨⟨(R u79 Z751 79),(R Z5418 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 Z2144 42),(R Z6713 u70 70),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3119,(R Z7573 u108 108),Z3119,Z3119⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨Z139,Z4646,Z139,Z139⟩,⟨Z1242,Z5978,Z1242,Z1242⟩,⟨(R u104 Z2494 104),(R Z6920 u70 70),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3324,(R (R Z7849 u46 46) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z441 65),Z4906,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z6172 u82 82),Z1414,Z1414⟩,⟨(R u100 Z2685 100),(R Z7102 u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3615⟩,⟨⟨Z618,Z5169,Z618,Z618⟩,⟨(R Z1919 u102 102),(R (R Z6554 u46 46) u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u42 Z2968 42),(R (R Z7278 u82 82) u108 108),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3861⟩,⟨⟨(R u15 Z768 15),(R (R Z5539 u90 90) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2214,Z6747,Z2214,Z2214⟩,⟨(R u127 Z3164 127),Z7631,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4734 u84 84),Z194,Z194⟩,⟨Z1298,Z6026,Z1298,Z1298⟩,⟨(R u113 Z2533 113),(R (R Z6978 u46 46) u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3397⟩,⟨⟨Z480,(R Z4952 u90 90),Z480,Z480⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6232 u82 82),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2806,(R Z7136 u98 98),Z2806,Z2806⟩,Z3677⟩,⟨⟨Z671,(R Z5243 u84 84),Z671,Z671⟩,⟨(R u104 Z2004 104),(R Z6596 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3024 63),Z7329,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3982 u84 84)⟩,⟨⟨Z917,(R Z5585 u90 90),Z917,Z917⟩,⟨Z2252,(R Z6808 u98 98),Z2252,Z2252⟩,⟨(R u94 Z3219 94),(R (R Z7680 u108 108) u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩,(R (R Z4378 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4400 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,Z5648,Z940,Z940⟩,⟨(R Z2267 u36 36),(R Z6824 u108 108),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3234 63),(R Z7685 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4743,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1309 u30 30),(R (R Z6034 u70 70) u82 82),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u113 Z2538 113),(R (R Z6995 u70 70) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3433⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4976 u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6276 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2821 63),Z7160,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3686⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z5254 u84 84),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z2015,Z6628,Z2015,Z2015⟩,⟨(R u127 Z3050 127),(R Z7339 u46 46),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4466,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R Z5742 u96 96),Z986,Z986⟩,⟨Z2344,(R Z6877 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R (R Z7760 u98 98) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4778 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1382,(R (R Z6086 u46 46) u70 70),Z1382,Z1382⟩,⟨(R u49 Z2598 49),(R (R Z7030 u70 70) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3491⟩,⟨⟨(R u79 Z557 79),Z5054,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6432 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7182 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3758⟩,⟨⟨(R u15 Z735 15),(R Z5300 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2122,(R (R Z6684 u108 108) u118 118),Z2122,Z2122⟩,⟨Z3095,(R (R Z7390 u108 108) u118 118),Z3095,Z3095⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4545 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),Z5858,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6900 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7833 u46 46) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4851 u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1403,Z6146,Z1403,Z1403⟩,⟨Z2665,(R Z7053 u85 85),Z2665,Z2665⟩,Z3559⟩,⟨⟨Z599,(R Z5114 u90 90),Z599,Z599⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6534 u98 98),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u113 Z2940 113),(R Z7235 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3823⟩,⟨⟨(R u79 Z757 79),(R Z5463 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2152 42),(R (R Z6721 u70 70) u98 98),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3124,(R Z7591 u98 98),Z3124,Z3124⟩,Z4178⟩⟩,⟨⟨⟨Z158,Z4692,Z158,Z158⟩,⟨Z1274,(R Z5992 u98 98),Z1274,Z1274⟩,⟨(R u49 Z2510 49),(R (R Z6930 u70 70) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3351⟩,⟨⟨(R u65 Z452 65),Z4918,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z6194 u82 82) u98 98),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2706 49),(R Z7113 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩,⟨⟨(R u15 Z634 15),(R Z5220 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1931 38),(R Z6560 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u42 Z2981 42),(R (R Z7286 u82 82) u108 108),(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z3873⟩,⟨⟨(R Z810 u96 96),(R Z5563 u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2235,(R (R Z6759 u82 82) u108 108),Z2235,Z2235⟩,⟨(R Z3198 u46 46),(R (R Z7647 u98 98) u108 108),(R Z3198 u46 46),(R Z3198 u46 46)⟩,(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4408 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R Z5661 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2318 u46 46),(R Z6842 u98 98),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3245 63),(R Z7742 u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u38 Z260 38),Z4748,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1341,(R Z6054 u70 70),Z1341,Z1341⟩,⟨(R u49 Z2544 49),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3439⟩,⟨⟨Z512,Z4989,Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6292,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2837 127),(R Z7164 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3710⟩,⟨⟨Z704,(R (R Z5263 u84 84) u96 96),Z704,Z704⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6664,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3061 127),(R Z7356 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4522 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z995 u24 24),(R Z5746 u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2378,(R Z6883 u118 118),Z2378,Z2378⟩,⟨Z3264,(R (R (R Z7764 u46 46) u98 98) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z349,(R Z4782 u84 84),Z349,Z349⟩,⟨Z1390,(R Z6098 u70 70),Z1390,Z1390⟩,⟨(R u113 Z2622 113),(R (R Z7034 u70 70) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3498⟩,⟨⟨Z579,(R Z5069 u84 84),Z579,Z579⟩,⟨(R Z1787 u36 36),Z6448,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u104 Z2891 104),(R (R Z7186 u82 82) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3762⟩,⟨⟨(R u79 Z744 79),(R Z5304 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2131 u106 106),(R (R Z6695 u46 46) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3101,(R Z7395 u118 118),Z3101,Z3101⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4549 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5872,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),Z7841,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4856 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1407,(R Z6152 u108 108),Z1407,Z1407⟩,⟨(R Z2671 u36 36),(R Z7064 u46 46),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3575⟩,⟨⟨Z608,(R Z5142 u96 96),Z608,Z608⟩,⟨Z1887,(R Z6540 u98 98),Z1887,Z1887⟩,⟨(R u113 Z2952 113),(R (R Z7251 u82 82) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3829⟩,⟨⟨(R u15 Z761 15),(R Z5520 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2189,(R (R Z6729 u70 70) u118 118),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R (R Z7595 u98 98) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4710,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1286 u90 90),Z6006,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2526 113),(R (R Z6967 u46 46) u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3372⟩,⟨⟨(R u42 Z466 42),(R (R Z4926 u84 84) u96 96),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R Z1471 u30 30),(R Z6202 u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2738 113),Z7117,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3649⟩,⟨⟨(R u79 Z648 79),(R (R Z5229 u84 84) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),(R Z6566 u98 98),(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R Z3012 u106 106),(R (R Z7290 u82 82) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5574 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2240 u108 108),(R Z6763 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z7651 u98 98),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4426 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,(R Z5727 u96 96),Z972,Z972⟩,⟨Z2328,(R (R Z6846 u98 98) u118 118),Z2328,Z2328⟩,⟨(R u127 Z3250 127),(R (R Z7746 u98 98) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4754 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1364,(R Z6066 u70 70),Z1364,Z1364⟩,⟨(R u49 Z2548 49),(R (R Z7012 u46 46) u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3455⟩,⟨⟨(R u79 Z539 79),(R Z5007 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6336 u46 46) u85 85),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u127 Z2847 127),(R Z7169 u46 46),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3722⟩,⟨⟨(R u94 Z713 94),(R (R Z5267 u84 84) u96 96),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6670,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3071,(R (R Z7360 u98 98) u118 118),Z3071,Z3071⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4534 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1048 u22 22),(R Z5750 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6889 u70 70),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),(R (R Z7768 u98 98) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4818 u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1395,(R Z6112 u85 85),Z1395,Z1395⟩,⟨(R u113 Z2634 113),(R Z7040 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3517⟩,⟨⟨Z586,(R Z5088 u90 90),Z586,Z586⟩,⟨(R u100 Z1796 100),Z6464,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7217 u82 82) u98 98),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3767⟩,⟨⟨(R u79 Z748 79),(R Z5310 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u42 Z2138 42),Z6708,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3112,(R (R Z7447 u85 85) u98 98),Z3112,Z3112⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4634,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R Z5964 u82 82),Z1235,Z1235⟩,⟨(R Z2477 u46 46),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3319,(R (R Z7846 u108 108) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z434 65),Z4882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z6164 u118 118),Z1411,Z1411⟩,⟨(R u100 Z2679 100),Z7095,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3596⟩,⟨⟨(R Z615 u108 108),(R Z5146 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1913,(R (R Z6550 u98 98) u108 108),Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3854⟩,⟨⟨(R u15 Z765 15),(R (R Z5536 u90 90) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2210,Z6742,Z2210,Z2210⟩,⟨(R u127 Z3154 127),(R Z7626 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4212 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4726,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1292,Z6018,Z1292,Z1292⟩,⟨(R u113 Z2530 113),(R Z6974 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3393⟩,⟨⟨(R u42 Z475 42),(R Z4934 u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u94 Z1483 94),(R (R Z6226 u82 82) u118 118),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2764,(R (R Z7133 u46 46) u98 98),Z2764,Z2764⟩,Z3670⟩,⟨⟨(R u79 Z659 79),(R (R Z5234 u84 84) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1999 u40 40),(R Z6584 u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7322 u98 98),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3884⟩,⟨⟨(R Z887 u22 22),(R Z5582 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u42 Z2246 42),(R Z6775 u46 46),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u94 Z3213 94),(R Z7674 u46 46),(R u94 Z3213 94),(R u94 Z3213 94)⟩,(R Z4371 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4450,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R Z5731 u96 96),Z979,Z979⟩,⟨Z2339,(R Z6870 u46 46),Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z7756 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4770 u84 84) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R Z6080 u70 70),Z1371,Z1371⟩,⟨(R u113 Z2569 113),(R Z7026 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3463⟩,⟨⟨(R u79 Z550 79),(R Z5011 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6411 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2855,(R (R Z7173 u82 82) u85 85),Z2855,Z2855⟩,Z3738⟩,⟨⟨(R u15 Z727 15),(R Z5289 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u42 Z2089 42),(R Z6679 u108 108),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3091,Z7376,Z3091,Z3091⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),(R Z4539 u96 96),(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R Z1150 u24 24),Z5829,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6896 u70 70) u108 108),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),(R (R Z7810 u108 108) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4824 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1399,(R Z6131 u98 98),Z1399,Z1399⟩,⟨Z2647,(R (R Z7048 u82 82) u108 108),Z2647,Z2647⟩,Z3525⟩,⟨⟨Z590,(R Z5109 u90 90),Z590,Z590⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6482,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2921 49),(R (R Z7225 u82 82) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3793⟩,⟨⟨(R u79 Z752 79),(R (R Z5420 u90 90) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z2145 42),(R (R Z6714 u70 70) u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3120 u108 108),(R Z7574 u46 46),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨Z141,Z4678,Z141,Z141⟩,⟨Z1247,Z5982,Z1247,Z1247⟩,⟨(R u104 Z2495 104),(R (R Z6922 u70 70) u98 98),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3325,(R (R Z7851 u46 46) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z446 65),(R Z4907 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1430,(R (R Z6174 u82 82) u85 85),Z1430,Z1430⟩,⟨(R u100 Z2687 100),Z7104,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3616⟩,⟨⟨(R u15 Z619 15),Z5171,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1920 u102 102),(R (R Z6555 u46 46) u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u42 Z2971 42),(R (R Z7279 u46 46) u82 82),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3863⟩,⟨⟨(R u79 Z785 79),(R (R Z5540 u90 90) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2215,(R Z6748 u82 82),Z2215,Z2215⟩,⟨(R u127 Z3165 127),(R Z7632 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4737 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1302,Z6028,Z1302,Z1302⟩,⟨(R u113 Z2534 113),(R Z6979 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3399⟩,⟨⟨Z486,(R Z4966 u90 90),Z486,Z486⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6254 u98 98),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u63 Z2808 63),Z7146,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3680⟩,⟨⟨Z682,(R Z5244 u84 84),Z682,Z682⟩,⟨(R u104 Z2006 104),Z6600,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3025 63),(R Z7330 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3990⟩,⟨⟨Z922,(R Z5586 u90 90),Z922,Z922⟩,⟨(R u42 Z2254 42),(R Z6813 u108 108),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u94 Z3222 94),(R Z7681 u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩,(R (R Z4379 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4405 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,(R Z5658 u96 96),Z941,Z941⟩,⟨Z2295,Z6826,Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z7687 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4745,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1310 u30 30),(R Z6038 u70 70),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u113 Z2540 113),(R (R (R Z6996 u70 70) u98 98) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3434⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4977 u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6284,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2824 63),(R Z7161 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3688⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z5255 u84 84),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z2029,(R Z6655 u108 108),Z2029,Z2029⟩,⟨(R u127 Z3051 127),Z7340,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4472 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R Z5743 u96 96),Z990,Z990⟩,⟨Z2345,(R Z6878 u46 46),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4779 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1387,(R (R Z6087 u46 46) u70 70),Z1387,Z1387⟩,⟨(R u49 Z2609 49),(R (R Z7031 u46 46) u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3493⟩,⟨⟨Z562,(R Z5060 u84 84),Z562,Z562⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7183 u82 82) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3759⟩,⟨⟨(R u15 Z741 15),(R Z5301 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2125,(R Z6688 u108 108),Z2125,Z2125⟩,⟨Z3096,(R Z7391 u108 108),Z3096,Z3096⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4546 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),Z5861,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6901 u70 70) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z7835 u108 108) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z406,(R Z4853 u96 96),Z406,Z406⟩,⟨Z1404,Z6147,Z1404,Z1404⟩,⟨(R Z2668 u36 36),Z7055,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3566⟩,⟨⟨Z602,(R Z5116 u96 96),Z602,Z602⟩,⟨Z1871,(R Z6535 u98 98),Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3826⟩,⟨⟨Z758,(R (R Z5510 u90 90) u96 96),Z758,Z758⟩,⟨(R u42 Z2156 42),(R Z6723 u70 70),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3127 63),(R (R Z7592 u98 98) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4186⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4696,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1282 u90 90),Z5994,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2514 49),(R Z6931 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3352⟩,⟨⟨Z455,Z4919,Z455,Z455⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z6195 u82 82) u98 98),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2707 49),(R Z7114 u46 46),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩,⟨⟨(R u79 Z645 79),(R (R Z5222 u84 84) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1934 38),(R (R Z6562 u98 98) u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u42 Z2984 42),(R (R Z7287 u46 46) u82 82),(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z3874⟩,⟨⟨Z811,(R Z5564 u90 90),Z811,Z811⟩,⟨(R Z2236 u108 108),(R (R Z6760 u46 46) u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3199 u30 30),(R (R Z7648 u46 46) u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4328 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4418 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5662 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2319 u46 46),(R (R Z6843 u98 98) u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3247 63),(R (R Z7743 u98 98) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4749,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1343,(R (R Z6062 u70 70) u98 98),Z1343,Z1343⟩,⟨(R u49 Z2545 49),(R (R Z7000 u70 70) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3451⟩,⟨⟨(R u15 Z518 15),(R Z4991 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6310 u85 85) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2840 127),(R (R Z7165 u108 108) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3715⟩,⟨⟨(R u94 Z707 94),(R (R Z5264 u84 84) u96 96),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6666 u118 118),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3062 127),(R (R Z7357 u98 98) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4524 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1037,(R Z5747 u96 96),Z1037,Z1037⟩,⟨Z2384,(R (R Z6884 u70 70) u82 82),Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R (R Z7765 u46 46) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z353,(R Z4783 u84 84),Z353,Z353⟩,⟨Z1392,(R Z6099 u70 70),Z1392,Z1392⟩,⟨(R u113 Z2624 113),(R Z7035 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3500⟩,⟨⟨Z580,(R Z5070 u84 84),Z580,Z580⟩,⟨(R Z1788 u36 36),(R Z6454 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u88 Z2892 88),(R Z7187 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3763⟩,⟨⟨(R u79 Z745 79),(R Z5307 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2133 u106 106),(R Z6700 u46 46),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3106,(R Z7397 u118 118),Z3106,Z3106⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4550 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5954 u70 70),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2454,(R (R Z6909 u70 70) u82 82),Z2454,Z2454⟩,⟨(R Z3316 u96 96),(R Z7842 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4857 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1408,(R Z6156 u46 46),Z1408,Z1408⟩,⟨(R Z2672 u36 36),Z7065,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3578⟩,⟨⟨Z612,(R Z5143 u96 96),Z612,Z612⟩,⟨Z1897,(R Z6546 u98 98),Z1897,Z1897⟩,⟨(R u113 Z2953 113),(R (R (R Z7252 u82 82) u98 98) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩,⟨⟨(R u15 Z762 15),(R (R Z5521 u90 90) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2191,(R Z6731 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3151 127),(R Z7596 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4209 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4714,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1287,Z6008,Z1287,Z1287⟩,⟨(R u113 Z2527 113),(R Z6968 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3375⟩,⟨⟨(R u42 Z469 42),(R Z4929 u84 84),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1473,(R Z6212 u82 82),Z1473,Z1473⟩,⟨(R u113 Z2743 113),(R Z7129 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩,⟨⟨(R u79 Z656 79),(R (R Z5230 u84 84) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z6567 u98 98),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R Z3013 u90 90),(R Z7291 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5579 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2241,Z6767,Z2241,Z2241⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z7663 u46 46),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4428 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5728 u96 96),Z973,Z973⟩,⟨Z2329,(R Z6847 u98 98),Z2329,Z2329⟩,⟨(R u127 Z3251 127),(R Z7747 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4757 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1366,(R Z6068 u70 70),Z1366,Z1366⟩,⟨(R u49 Z2549 49),(R Z7013 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3456⟩,⟨⟨(R u79 Z543 79),(R Z5008 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1629 u30 30),Z6404,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 Z2849 127),(R Z7170 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3729⟩,⟨⟨(R u94 Z716 94),(R Z5286 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,⟨Z3085,(R Z7361 u98 98),Z3085,Z3085⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4536 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R Z5751 u96 96),Z1129,Z1129⟩,⟨(R Z2397 u106 106),(R (R Z6891 u70 70) u98 98),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3269 63),(R (R Z7789 u108 108) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4820 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1396,Z6120,Z1396,Z1396⟩,⟨(R u113 Z2635 113),(R Z7041 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3519⟩,⟨⟨Z587,(R Z5102 u90 90),Z587,Z587⟩,⟨(R u100 Z1799 100),Z6472,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7222 u82 82) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3771⟩,⟨⟨(R u79 Z749 79),(R Z5311 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u42 Z2139 42),(R Z6711 u118 118),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3115,(R (R (R Z7451 u85 85) u98 98) u118 118),Z3115,Z3115⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4638,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,Z5968,Z1236,Z1236⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6916 u70 70) u82 82),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3320,(R Z7847 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z437 65),Z4893,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,Z6166,Z1412,Z1412⟩,⟨(R u100 Z2681 100),(R Z7097 u98 98),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3613⟩,⟨⟨(R Z616 u108 108),(R Z5147 u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1917,(R (R Z6551 u98 98) u108 108),Z1917,Z1917⟩,⟨Z2961,(R (R Z7256 u82 82) u98 98),Z2961,Z2961⟩,Z3859⟩,⟨⟨(R u15 Z766 15),(R (R Z5537 u90 90) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2211,(R Z6743 u108 108),Z2211,Z2211⟩,⟨(R u127 Z3162 127),(R (R Z7628 u46 46) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4732,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1296,(R Z6022 u118 118),Z1296,Z1296⟩,⟨(R u113 Z2531 113),(R Z6976 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3394⟩,⟨⟨(R u42 Z478 42),(R Z4935 u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1492,(R (R Z6228 u82 82) u118 118),Z1492,Z1492⟩,⟨(R u38 Z2765 38),(R Z7134 u98 98),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3671⟩,⟨⟨(R u79 Z660 79),(R (R Z5236 u84 84) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2001 u40 40),(R Z6588 u46 46),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7327 u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z3919 u90 90)⟩,⟨⟨Z888,(R Z5583 u90 90),Z888,Z888⟩,⟨Z2248,Z6776,Z2248,Z2248⟩,⟨Z3215,(R Z7676 u118 118),Z3215,Z3215⟩,(R Z4374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4454,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R Z5739 u96 96),Z980,Z980⟩,⟨Z2341,Z6873,Z2341,Z2341⟩,⟨(R u127 Z3256 127),(R (R Z7757 u98 98) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4771 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R (R Z6082 u70 70) u108 108),Z1375,Z1375⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z7027 u46 46) u70 70) u108 108),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3467⟩,⟨⟨(R u79 Z551 79),Z5043,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6412 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2859,(R Z7175 u82 82),Z2859,Z2859⟩,Z3739⟩,⟨⟨(R u15 Z728 15),(R Z5290 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u42 Z2090 42),(R Z6680 u108 108),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3092,(R Z7384 u46 46),Z3092,Z3092⟩,(R Z4079 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4540 u96 96),Z88,Z88⟩,⟨(R Z1153 u24 24),Z5831,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6897 u46 46) u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7813 u46 46) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4825 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1400,(R Z6132 u98 98),Z1400,Z1400⟩,⟨Z2654,(R Z7050 u82 82),Z2654,Z2654⟩,Z3536⟩,⟨⟨Z591,(R Z5111 u90 90),Z591,Z591⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6486 u118 118),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2927 49),(R (R Z7228 u82 82) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3794⟩,⟨⟨(R u79 Z753 79),(R Z5427 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u42 Z2146 42),(R Z6715 u70 70),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3121 u108 108),(R Z7576 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4158⟩⟩,⟨⟨⟨Z147,Z4680,Z147,Z147⟩,⟨Z1254,Z5984,Z1254,Z1254⟩,⟨Z2496,(R Z6924 u70 70),Z2496,Z2496⟩,⟨Z3326,(R Z7852 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z447 65),Z4908,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z6182 u82 82),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u100 Z2690 100),(R Z7105 u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3617⟩,⟨⟨(R u15 Z621 15),(R (R Z5211 u84 84) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),(R (R Z6556 u46 46) u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u42 Z2977 42),(R Z7282 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3864⟩,⟨⟨(R u79 Z788 79),(R (R Z5541 u90 90) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2229,(R Z6751 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R Z7643 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4738,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1303,(R Z6030 u70 70),Z1303,Z1303⟩,⟨(R u113 Z2535 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3405⟩,⟨⟨Z496,(R (R Z4968 u90 90) u96 96),Z496,Z496⟩,⟨(R u94 Z1536 94),(R Z6255 u98 98),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u63 Z2811 63),(R Z7150 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3682⟩,⟨⟨(R Z692 u30 30),(R Z5245 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 Z2007 104),Z6608,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3037 63),Z7331,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3994 u90 90)⟩,⟨⟨Z923,(R Z5604 u96 96),Z923,Z923⟩,⟨(R u42 Z2255 42),(R Z6816 u118 118),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3224 u118 118),(R Z7682 u46 46),(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R (R Z4380 u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25534 ok25534)
