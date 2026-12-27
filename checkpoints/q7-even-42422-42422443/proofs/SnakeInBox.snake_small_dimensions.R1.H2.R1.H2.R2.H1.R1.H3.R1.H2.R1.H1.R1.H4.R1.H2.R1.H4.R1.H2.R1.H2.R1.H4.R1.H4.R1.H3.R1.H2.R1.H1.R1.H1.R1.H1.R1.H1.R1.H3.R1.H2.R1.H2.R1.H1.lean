import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s20547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963849490866372624) (lf 57349) (lf 57349)) (node (lf 7046766601) (lf 860285394758287372) (lf 7046766601) (lf 7046766601)) (node (lf 62127843434513) (lf 13288308806) (lf 62127843434513) (lf 62127843434513)) (lf 2056315)) (node (node (lf 5033517067) (lf 1008892084880785436) (lf 5033517067) (lf 5033517067)) (node (lf 7583834129) (lf 14966882372) (lf 7583834129) (lf 7583834129)) (lf 53332555816989) (lf 141304157634784)) (node (node (lf 12013756563) (lf 819749697698054188) (lf 12013756563) (lf 12013756563)) (node (lf 4362543129) (lf 6936741465019331723284) (lf 4362543129) (lf 4362543129)) (lf 7047274567) (lf 3293515)) (node (node (lf 846763051944411276) (lf 138550948364346) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 680003) (lf 134148203970596) (lf 680003) (lf 680003)) (lf 8255332435) (lf 11275624488))) (node (node (node (lf 1597587) (lf 1008885488885170192) (lf 1597587) (lf 1597587)) (node (lf 102815948431499) (lf 122608700391460) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 15570108508) (lf 133605092909203) (lf 133605092909203)) (lf 114852675792889672658419804)) (node (node (lf 9887652997286160605188) (lf 113260167282716) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1089973376620322978) (lf 15570821224) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1827023) (lf 3375385)) (node (node (lf 3691192343) (lf 8265096202707324796972) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 846758099980615700) (lf 33539064487979) (lf 33539064487979)) (lf 16712016103) (lf 3277149)) (node (node (lf 1564815) (lf 117655261069376) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 7231970451485188653106) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8121131093) (lf 14362894422))) (node (node (node (lf 13221601413) (lf 123151745138712) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 882810541734133802) (lf 3020201997) (lf 3020201997)) (lf 64327672045589) (lf 1056887)) (node (node (lf 13892722831) (lf 774711502401011752) (lf 13892722831) (lf 13892722831)) (node (lf 3825508373) (lf 8560036922513145774088) (lf 3825508373) (lf 3825508373)) (lf 106994141370981130044981282) (lf 3326245)) (node (node (lf 3959660571) (lf 119852807749678) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 1044926379994693668) (lf 68723839311931) (lf 68723839311931)) (lf 16040943819) (lf 3309933)) (node (node (lf 303139) (lf 138552693194836) (lf 303139) (lf 303139)) (node (lf 15637979273) (lf 103366441533496) (lf 15637979273) (lf 15637979273)) (lf 8121147507) (lf 702640711002193936))) (node (node (node (lf 13355901063) (lf 16912449560) (lf 13355901063) (lf 13355901063)) (node (lf 3154485265) (lf 1098983324385181746) (lf 3154485265) (lf 3154485265)) (lf 1108007568553951430) (lf 1827007)) (node (node (lf 720655664502898824) (lf 116559507521576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107859607) (lf 103363488743436) (lf 101717107859607) (lf 101717107859607)) (lf 1876069) (lf 3375425)) (node (node (lf 51131384569869) (lf 117655261069358) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198956) (lf 936852081955274788) (lf 138551150198956) (lf 138551150198956)) (lf 138554371817644) (lf 3539325)) (node (node (lf 127005875314855) (lf 1008923971792142422) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 8560226102284798001212) (lf 1695823) (lf 1695823)) (lf 113643749955258445950943288) (lf 9664053264)))) (node (node (node (node (lf 1106053) (lf 1116971880478670864) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 12818939916) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027448465) (lf 129755928952906) (lf 14027448465) (lf 14027448465)) (lf 16980599019)) (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 1099000917779185732) (lf 3959873587) (lf 3959873587)) (lf 68725987057749) (lf 3219847)) (node (node (lf 1946361877) (lf 9297996777246626889772) (lf 1946361877) (lf 1946361877)) (node (lf 35737953443865) (lf 7674647256766074994708) (lf 35737953443865) (lf 35737953443865)) (lf 16577798375) (lf 3539279)) (node (node (lf 86441664369572614215221262) (lf 13825065024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 114360350015526) (lf 1728707) (lf 1728707)) (lf 16443662547) (lf 13086752814))) (node (node (node (lf 2483101701) (lf 10469212184) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 114362027737124) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 8929188018558074372242) (lf 114852675792886373586534460)) (node (node (lf 86321394720901) (lf 123155772080156) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094107699) (lf 16376389748) (lf 4094107699) (lf 4094107699)) (lf 106390194929471084095471648) (lf 3522841)) (node (node (lf 14429642899) (lf 981879284283686956) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 108861583835156) (lf 138001394393267) (lf 138001394393267)) (lf 15638241449) (lf 3440993)) (node (node (lf 4362346525) (lf 1135030259721961536) (lf 4362346525) (lf 4362346525)) (node (lf 13893165191) (lf 9002857882564526833714) (lf 13893165191) (lf 13893165191)) (lf 139104664576213) (lf 917571))) (node (node (node (lf 2617319431) (lf 12214255640) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 860290894866645042) (lf 59927477723173) (lf 59927477723173)) (lf 117112149942421) (lf 2105591)) (node (node (lf 1187857) (lf 11274666024) (lf 1187857) (lf 1187857)) (node (lf 7852236837) (lf 936823495458422792) (lf 7852236837) (lf 7852236837)) (lf 1876163) (lf 3309863)) (node (node (lf 10537361547) (lf 138546787123246) (lf 10537361547) (lf 10537361547)) (node (lf 4362575901) (lf 828760191729549348) (lf 4362575901) (lf 4362575901)) (lf 15772246187) (lf 3482023)) (node (node (lf 1368227) (lf 138552827412566) (lf 1368227) (lf 1368227)) (node (lf 127556637982856) (lf 111063023042616) (lf 127556637982856) (lf 127556637982856)) (lf 7986667575) (lf 756683905322778640))) (node (node (node (lf 9740061023700435124228) (lf 1135030259721961496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583686697) (lf 12348547128) (lf 7583686697) (lf 7583686697)) (lf 9076798001593970114710) (lf 8658067569)) (node (node (lf 936836693155233928) (lf 138549740404776) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 129751768203276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693637) (lf 3522881)) (node (node (lf 85837127663781805736230924) (lf 1135030259721961518) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 13153894436) (lf 532543) (lf 532543)) (lf 7449731119) (lf 819744752043212816)) (node (node (lf 1035927981061849222) (lf 107764958093380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967751) (lf 12617220156) (lf 131405666967751) (lf 131405666967751)) (lf 13872528070710125199416) (lf 79172353769488)))) (node (node (node (node (lf 1597573) (lf 119856431841296) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468488) (lf 12819005460) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 9002956978249003581520) (lf 1728595) (lf 1728595)) (lf 16846315707)) (node (node (lf 13624369291) (lf 837755300114546716) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 14966931530) (lf 63225878470707) (lf 63225878470707)) (lf 12839492372788973043740) (lf 3318163)) (node (node (lf 117108525670547) (lf 1135001672419377196) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 6936804515414115024916) (lf 136901614297257) (lf 136901614297257)) (lf 16040911015) (lf 3277139)) (node (node (lf 1564833) (lf 15033172032) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 114360618450986) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846315731) (lf 13087752250))) (node (node (node (lf 4630618117) (lf 92362064068632) (lf 4630618117) (lf 4630618117)) (node (lf 3020251173) (lf 1826852) (lf 3020251173) (lf 3020251173)) (lf 51132995625029) (lf 141304224653501)) (node (node (lf 6346382602072256233604) (lf 954848890426392604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094058517) (lf 76974940848136) (lf 4094058517) (lf 4094058517)) (lf 140752589668512) (lf 3490077)) (node (node (lf 963870385950048390) (lf 100059853537326) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 9002947938064399990804) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315742795) (lf 3539297)) (node (node (lf 6509830169) (lf 123159127523406) (lf 6509830169) (lf 6509830169)) (node (lf 14027382981) (lf 115460666966066) (lf 14027382981) (lf 14027382981)) (lf 139104664461525) (lf 702640708586242064))) (node (node (node (lf 4765048839) (lf 123151745286168) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125901) (lf 1004413779524010034) (lf 130303739125901) (lf 130303739125901)) (lf 117112082825364) (lf 2056439)) (node (node (lf 2214731785) (lf 92366493302824) (lf 2214731785) (lf 2214731785)) (node (lf 11363716797751540088852) (lf 134149546344456) (lf 11363716797751540088852) (lf 11363716797751540088852)) (lf 1892547) (lf 3244337)) (node (node (lf 14698111123) (lf 14630469678) (lf 14698111123) (lf 14698111123)) (node (lf 8389107757) (lf 97862709297188) (lf 8389107757) (lf 8389107757)) (lf 13429734148749317144620) (lf 3449251)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 12348784696) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130743) (lf 774698303832293392))) (node (node (node (lf 11342520455) (lf 92369446043676) (lf 11342520455) (lf 11342520455)) (node (lf 4362444841) (lf 882810542942093372) (lf 4362444841) (lf 4362444841)) (lf 104576584825608357357961242) (lf 8658034785)) (node (node (lf 5570207763) (lf 837764092583591980) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 846758097832935444) (lf 4362543159) (lf 4362543159)) (lf 15906709733) (lf 3227973)) (node (node (lf 88521223348365) (lf 12214337590) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 114355383959588) (lf 1564859) (lf 1564859)) (lf 62129722695761) (lf 89619862257680)) (node (node (lf 22542605918217) (lf 860285394489851912) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 108864805060676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905641238713) (lf 100065222246416)))) (node (node (node (node (lf 1597575) (lf 138548129792016) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 122607492284452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410953392339) (lf 134154378182736) (lf 120410953392339) (lf 120410953392339)) (lf 9298289549712696230074)) (node (node (lf 80999653353768227677749252) (lf 1008892084880932892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133603213631667) (lf 14966997074) (lf 133603213631667) (lf 133603213631667)) (lf 778319) (lf 3178765)) (node (node (lf 116558232961156) (lf 123156845821996) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 9002839851673342902292) (lf 136351858475176) (lf 136351858475176)) (lf 9076870068535266164902) (lf 3490135)) (node (node (lf 1564827) (lf 113257214492736) (lf 1564827) (lf 1564827)) (node (lf 14295801989) (lf 6936804531906789441586) (lf 14295801989) (lf 14295801989)) (lf 2007157) (lf 1597504))) (node (node (node (lf 9463472261) (lf 94561087356952) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898341) (lf 134153237332004) (lf 33538124898341) (lf 33538124898341)) (lf 46734814781461) (lf 1153060609606975676)) (node (node (lf 3154255887) (lf 1134992876326748188) (lf 3154255887) (lf 3154255887)) (node (lf 7852154901) (lf 81372987424776) (lf 7852154901) (lf 7852154901)) (lf 876647) (lf 3178789)) (node (node (lf 10330428896601853558792) (lf 102262098051118) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 129752305074196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040960235) (lf 3228009)) (node (node (lf 10805813393) (lf 119860995244116) (lf 10805813393) (lf 10805813393)) (node (lf 14027382921) (lf 134152364916786) (lf 14027382921) (lf 14027382921)) (lf 1117027414004498644) (lf 79172353589264))) (node (node (node (lf 13355786375) (lf 14630469656) (lf 13355786375) (lf 13355786375)) (node (lf 129753983303820) (lf 14966734898) (lf 129753983303820) (lf 129753983303820)) (lf 134154714382484) (lf 2023663)) (node (node (lf 88520417976457) (lf 954855485616947240) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 9395535884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925283) (lf 3522871)) (node (node (lf 1286173) (lf 16912449582) (lf 1286173) (lf 1286173)) (node (lf 139100906021037) (lf 936849882931986468) (lf 139100906021037) (lf 139100906021037)) (lf 139104127639725) (lf 3219847)) (node (node (lf 88858040197222780681601030) (lf 16643981424) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 107764756545596) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577781943) (lf 774698308261478416))) (node (node (node (lf 756683911430455428) (lf 9297933718055750565916) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583670289) (lf 909834889686761540) (lf 7583670289) (lf 7583670289)) (lf 1126021967331803290) (lf 8657838145)) (node (node (lf 12013707411) (lf 94565516558380) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 1098959680723779604) (lf 35737953558553) (lf 35737953558553)) (lf 15906676933) (lf 3162439)) (node (node (lf 6936696433977169445004) (lf 1008908577555349562) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 753700) (lf 1597507) (lf 1597507)) (lf 7584161873) (lf 13087506460)) (node (node (lf 57727112241161) (lf 12818907144) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 13154091076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153058410315284664) (lf 102264245534736))))) (node (node (node (node (node (lf 90117) (lf 981863889644290064) (lf 90117) (lf 90117)) (node (lf 101716168335497) (lf 1004400582834143244) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192721) (lf 129755660517446) (lf 62128917192721) (lf 62128917192721)) (lf 8389615707)) (node (node (lf 9597722763) (lf 85769423536156) (lf 9597722763) (lf 9597722763)) (node (lf 11215908652483279650832) (lf 1044942878508122180) (lf 11215908652483279650832) (lf 11215908652483279650832)) (lf 68725718605909) (lf 3162371)) (node (node (lf 14161240211) (lf 837764092986343468) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 93468420816916) (lf 8120705081) (lf 8120705081)) (lf 7047274535) (lf 3359055)) (node (node (lf 846764701413179532) (lf 8043735281518988918842) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1614019) (lf 1099008059235991588) (lf 1614019) (lf 1614019)) (lf 7718199347) (lf 107213658914856))) (node (node (node (lf 7158066364012550996100) (lf 1116971880479064080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 108864469516324) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 16375513180) (lf 133605361344659) (lf 133605361344659)) (lf 114852675792889672658419772)) (node (node (lf 86321394720907) (lf 116558702215196) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089971177395601554) (lf 15839256684) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1843297) (lf 3408153)) (node (node (lf 5838675991) (lf 954857686519414828) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 8560136008302017871892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15638257833) (lf 3318163)) (node (node (lf 1826959) (lf 1008926169741606976) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 7674692309255023198258) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8389566549) (lf 14631329882))) (node (node (node (lf 13221666949) (lf 7516569624) (lf 13221666949) (lf 13221666949)) (node (lf 7315234853) (lf 12819185706) (lf 7315234853) (lf 7315234853)) (lf 64327135043605) (lf 1007735)) (node (node (lf 13892706443) (lf 819747494782418984) (lf 13892706443) (lf 13892706443)) (node (lf 7852204069) (lf 101164197019656) (lf 7852204069) (lf 7852204069)) (lf 1892581) (lf 3162407)) (node (node (lf 6107144219) (lf 123151745286190) (lf 6107144219) (lf 6107144219)) (node (lf 4094124061) (lf 936842186350477348) (lf 4094124061) (lf 4094124061)) (lf 16040943787) (lf 3342701)) (node (node (lf 319523) (lf 119861129461846) (lf 319523) (lf 319523)) (node (lf 15638077577) (lf 9002857885863061717048) (lf 15638077577) (lf 15638077577)) (lf 8121147495) (lf 7822122127965194256400))) (node (node (node (lf 13356032135) (lf 1008926169741606936) (lf 13356032135) (lf 13356032135)) (node (lf 7583686701) (lf 882810542673657912) (lf 7583686701) (lf 7583686701)) (lf 999917328870719638) (lf 9445859000902036996286)) (node (node (lf 7674566190327676371080) (lf 123156577386536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 114358605185036) (lf 135802102669479) (lf 135802102669479)) (lf 7315726437) (lf 3408193)) (node (node (lf 85835946946058649289785356) (lf 119854284357678) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551150198940) (lf 12616957988) (lf 138551150198940) (lf 138551150198940)) (lf 138554371768492) (lf 3359103)) (node (node (lf 819747502366670982) (lf 1008926170815397978) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100949364644900102929465358) (lf 8707800054874742849596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13872528070710259515448) (lf 954842291477266448)))) (node (node (node (node (lf 1138821) (lf 1134986279256588304) (lf 1138821) (lf 1138821)) (node (lf 101166412513416) (lf 105013292859412) (lf 101166412513416) (lf 101166412513416)) (node (lf 123709085573265) (lf 134153975529546) (lf 123709085573265) (lf 123709085573265)) (lf 16980599003)) (node (node (lf 11476787339) (lf 837755296893321244) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 13289119814) (lf 7717969971) (lf 7717969971)) (lf 53332555767837) (lf 3252619)) (node (node (lf 46731190542357) (lf 11543248940) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023593) (lf 97866467393556) (lf 66524816023593) (lf 66524816023593)) (lf 15638257863) (lf 3211601)) (node (node (lf 1319067) (lf 14227767360) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 129753513033766) (lf 1613893) (lf 1613893)) (lf 16443662515) (lf 1335342))) (node (node (node (lf 4630585349) (lf 981870486713761816) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 115461539381284) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8929206032956583854226) (lf 139105067245805)) (node (node (lf 95117487743109) (lf 10469900316) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825623077) (lf 1099005865245966440) (lf 3825623077) (lf 3825623077)) (lf 12987084341976450596896) (lf 3375389)) (node (node (lf 12282159239) (lf 1008900882047959084) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 111060607123476) (lf 103916399583387) (lf 103916399583387)) (lf 16712016041) (lf 3473761)) (node (node (lf 6509830173) (lf 136347495825472) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 9002893911361545863218) (lf 15503909063) (lf 15503909063)) (lf 139104933028069) (lf 1597552))) (node (node (node (lf 4764803079) (lf 1116992771199516696) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 882810542271004722) (lf 59926403915789) (lf 59926403915789)) (lf 134704470319253) (lf 2105583)) (node (node (lf 1140957193) (lf 927833887449923624) (lf 1140957193) (lf 1140957193)) (node (lf 7852236821) (lf 9127559176) (lf 7852236821) (lf 7852236821)) (lf 1876131) (lf 3162411)) (node (node (lf 12550643867) (lf 13825065006) (lf 12550643867) (lf 12550643867)) (node (lf 8389140541) (lf 846774590507466788) (lf 8389140541) (lf 8389140541)) (lf 9224444023324234301610) (lf 3252619)) (node (node (lf 1400995) (lf 123159932829786) (lf 1400995) (lf 1400995)) (node (lf 127557309087880) (lf 114361557975096) (lf 127557309087880) (lf 127557309087880)) (lf 16712130803) (lf 756683906530738192))) (node (node (node (lf 9740061028098481635332) (lf 136347495825432) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362461201) (lf 12819300408) (lf 4362461201) (lf 4362461201)) (lf 1794139) (lf 8658067553)) (node (node (lf 936836693155217544) (lf 954855487496159272) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653869361651826838) (lf 134149814779916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315693605) (lf 3547567)) (node (node (lf 86322065875085) (lf 136347495825454) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 13288128548) (lf 516155) (lf 516155)) (lf 16040943823) (lf 89619861864464)) (node (node (lf 1384489) (lf 860264503768612872) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 134153036005436) (lf 114912858267791) (lf 114912858267791)) (lf 136905775554745) (lf 1116971880478523408)))) (node (node (node (node (lf 1138823) (lf 123154966773776) (lf 1138823) (lf 1138823)) (node (lf 127555698237576) (lf 14966489108) (lf 127555698237576) (lf 127555698237576)) (node (lf 50033618231379) (lf 13959397456) (lf 50033618231379) (lf 50033618231379)) (lf 16846250203)) (node (node (lf 13624500363) (lf 9297996768450533867548) (lf 13624500363) (lf 13624500363)) (node (lf 63225610002451) (lf 1099000918181838922) (lf 63225610002451) (lf 63225610002451)) (lf 794719) (lf 3178761)) (node (node (lf 117108525670533) (lf 113261241024556) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416630952) (lf 7674674278363839266836) (lf 12416630952) (lf 12416630952)) (lf 16577781959) (lf 3424597)) (node (node (lf 1826977) (lf 917568) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 8707800044979138199594) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846315699) (lf 524323))) (node (node (node (lf 2483200005) (lf 92363272028184) (lf 2483200005) (lf 2483200005)) (node (lf 4094009387) (lf 12818546724) (lf 4094009387) (lf 4094009387)) (lf 64327672045651) (lf 139104664527037)) (node (node (lf 702640716170477700) (lf 9298113862040845713436) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852236851) (lf 666607514057605128) (lf 7852236851) (lf 7852236851)) (lf 1153045214564843680) (lf 3522845)) (node (node (lf 31337759285257) (lf 12214255662) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 115458653700116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315742763) (lf 3162467)) (node (node (lf 4362346513) (lf 13825343566) (lf 4362346513) (lf 4362346513)) (node (lf 15637995717) (lf 11946131506) (lf 15637995717) (lf 15637995717)) (lf 9298276040563618513108) (lf 79167924404240))) (node (node (node (lf 9597689991) (lf 7516717080) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 945860937054306354) (lf 130304812884109) (lf 130304812884109)) (lf 134154714497172) (lf 2056431)) (node (node (lf 5435957257) (lf 819747495453573160) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 666609713080860684) (lf 1499191) (lf 1499191)) (lf 1892515) (lf 3424565)) (node (node (lf 12550627467) (lf 15033172014) (lf 12550627467) (lf 12550627467)) (node (lf 8389107741) (lf 1062947375842476068) (lf 8389107741) (lf 8389107741)) (lf 13429788193594314407980) (lf 3506553)) (node (node (lf 30239724216359) (lf 15033303136) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519691862294538) (lf 127555697705016) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577880279) (lf 6715389541134645952528))) (node (node (node (lf 92918464454789) (lf 756690506821730332) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583670313) (lf 12819333180) (lf 7583670313) (lf 7583670313)) (lf 1126021967331868874) (lf 8658034753)) (node (node (lf 5570453523) (lf 94562295332908) (lf 5570453523) (lf 5570453523)) (node (lf 3825655849) (lf 936830091722522644) (lf 3825655849) (lf 3825655849)) (lf 16443580645) (lf 3260741)) (node (node (lf 103914654638229) (lf 100063074844726) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564855) (lf 1062963868517138468) (lf 1564855) (lf 1564855)) (lf 7584194665) (lf 107212048302096)) (node (node (lf 57727112241189) (lf 882810539452432392) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191291231262545068174) (lf 111063828348996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141303956185273) (lf 7896026197850478526480)))) (node (node (node (node (lf 1204363) (lf 954842293356625936) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622626) (lf 105015708942372) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133605092925651) (lf 1098992666073071696) (lf 133605092925651) (lf 133605092925651)) (lf 2072701)) (node (node (lf 9887652990688889487364) (lf 85769423683612) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133602945163411) (lf 1099000918718709842) (lf 133602945163411) (lf 133602945163411)) (lf 1843423) (lf 3244301)) (node (node (lf 954848892909928580) (lf 11543642156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 7231970434992514236436) (lf 136351858475176) (lf 136351858475176)) (lf 1908841) (lf 3539287)) (node (node (lf 1826971) (lf 1008922871206674496) (lf 1826971) (lf 1826971)) (node (lf 1026937276495052932) (lf 7674674294856513683506) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 68727597867093) (lf 10939662400))) (node (node (node (lf 10000343173) (lf 94565516541976) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 12819152934) (lf 24741897609229) (lf 24741897609229)) (lf 64327135158293) (lf 1153060609606910140)) (node (node (lf 5301985295) (lf 774711497971826728) (lf 5301985295) (lf 5301985295)) (node (lf 4094107685) (lf 747672307484622856) (lf 4094107685) (lf 4094107685)) (lf 942187) (lf 3195173)) (node (node (lf 10330428900450345598984) (lf 524334) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548349) (lf 134150351650836) (lf 1548349) (lf 1548349)) (lf 16846266603) (lf 3342697)) (node (node (lf 15100813469) (lf 123159530176596) (lf 15100813469) (lf 15100813469)) (node (lf 15637995657) (lf 1098976173398655026) (lf 15637995657) (lf 15637995657)) (lf 1135041812513980628) (lf 1116971880478343184))) (node (node (node (lf 11208351879) (lf 15033171992) (lf 11208351879) (lf 11208351879)) (node (lf 129754989961356) (lf 105015306584114) (lf 129754989961356) (lf 129754989961356)) (lf 12618104422856248672278) (lf 2023615)) (node (node (lf 114908697043081) (lf 1008898681950699560) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 1062926485121433612) (lf 101717107957927) (lf 101717107957927)) (lf 1990851) (lf 3359035)) (node (node (lf 33537050976269) (lf 981901273039798318) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 12348489764) (lf 139100906021021) (lf 139100906021021)) (lf 139104127590573) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 16912449648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 882808887232200764) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577650871) (lf 819734300642885648))) (node (node (node (lf 1138699) (lf 85766202310684) (lf 1138699) (lf 1138699)) (node (lf 4362412049) (lf 936856487451033668) (lf 4362412049) (lf 4362412049)) (lf 9224371956382669815962) (lf 17249050873)) (node (node (lf 14161191059) (lf 1135001672419229740) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 6936723450620822208532) (lf 66524816023607) (lf 66524816023607)) (lf 16443547845) (lf 3293511)) (node (node (lf 720662262378037388) (lf 102262098100282) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565315) (lf 15570108452) (lf 565315) (lf 565315)) (lf 111225898279995991999184976) (lf 107213658374184)) (node (node (lf 2751766537) (lf 105012488011784) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 129755526299716) (lf 1712209) (lf 1712209)) (lf 1121531563521933496) (lf 837748703044780048))))) (node (node (node (node (node (lf 286725) (lf 1008885487811166224) (lf 286725) (lf 286725)) (node (lf 128105521160359) (lf 860288693293219852) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513271052884099088) (lf 134153707094086) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8389615675)) (node (node (lf 10403029131) (lf 1116978477548290076) (lf 10403029131) (lf 10403029131)) (node (lf 11216124825265393434640) (lf 1062957277017636932) (lf 11216124825265393434640) (lf 11216124825265393434640)) (lf 51133398294557) (lf 3187075)) (node (node (lf 14161436819) (lf 7822257251347178405932) (lf 14161436819) (lf 14161436819)) (node (lf 8120639529) (lf 6789203541226405904404) (lf 8120639529) (lf 8120639529)) (lf 6912794663) (lf 3457359)) (node (node (lf 270359) (lf 981886980865081402) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 101166210285606) (lf 1630403) (lf 1630403)) (lf 16577896691) (lf 13087637548))) (node (node (node (lf 872488965) (lf 1134986279256981520) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 111063492804644) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8929206034056162730178) (lf 129757942218856) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 114852675792889672658288700)) (node (node (lf 95117487743115) (lf 117658213859356) (lf 95117487743115) (lf 95117487743115)) (node (lf 1089973376418857106) (lf 15839518828) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 12987084341976450695248) (lf 3424537)) (node (node (lf 5838921751) (lf 9150539918246993887276) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 9002857866071852417044) (lf 103916399648939) (lf 103916399648939)) (lf 16712016101) (lf 3375457)) (node (node (lf 8191210140627507527822) (lf 123152819290176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430101703) (lf 103366038880306) (lf 14430101703) (lf 14430101703)) (lf 139104933028083) (lf 15033983072))) (node (node (node (lf 882786900221427845) (lf 136347495284760) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 7315234829) (lf 14966669354) (lf 7315234829) (lf 7315234829)) (lf 12544308438262509879316) (lf 115457138689183988937637950)) (node (node (lf 13892706439) (lf 837761893560336424) (lf 13892706439) (lf 13892706439)) (node (lf 7852204053) (lf 107761266884616) (lf 7852204053) (lf 7852204053)) (lf 1925349) (lf 3211559)) (node (node (lf 6107389979) (lf 7516717102) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 11408850980) (lf 8389107771) (lf 8389107771)) (lf 16846250187) (lf 3285391)) (node (node (lf 352291) (lf 123159664394326) (lf 352291) (lf 352291)) (node (lf 127557309087940) (lf 107764488110136) (lf 127557309087940) (lf 127557309087940)) (lf 8121147479) (lf 702640714223419408))) (node (node (node (lf 7305658333200028598407) (lf 1135026961187029016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362461225) (lf 891817741928415288) (lf 4362461225) (lf 4362461225)) (lf 1108007568553951382) (lf 2105473)) (node (node (lf 936828446616682632) (lf 11275206696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 936825694481678348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258181) (lf 3440961)) (node (node (lf 85837127663781805736280084) (lf 123152819290158) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150084252) (lf 103360267517988) (lf 138551150084252) (lf 138551150084252)) (lf 1957999) (lf 3383707)) (node (node (lf 1035927981128999074) (lf 1117015860944175200) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100949364644900102929432590) (lf 9002947960054632546364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13872496543863466164280) (lf 963849490866225168)))) (node (node (node (node (lf 1204357) (lf 113259361976336) (lf 1204357) (lf 1204357)) (node (lf 127555698237606) (lf 860280997248581652) (lf 127555698237606) (lf 127555698237606)) (node (lf 15101206673) (lf 115462680232016) (lf 15101206673) (lf 15101206673)) (lf 16980598971)) (node (node (lf 13624270987) (lf 102265050841116) (lf 13624270987) (lf 13624270987)) (node (lf 3959840787) (lf 1098987173548294214) (lf 3959840787) (lf 3959840787)) (lf 68725987057693) (lf 3285391)) (node (node (lf 5704458261) (lf 954857684640202796) (lf 5704458261) (lf 5704458261)) (node (lf 66524816023577) (lf 8707664924895688933396) (lf 66524816023577) (lf 66524816023577)) (lf 15638257831) (lf 3162451)) (node (node (lf 1319063) (lf 14362001472) (lf 1319063) (lf 1319063)) (node (lf 1459221260487139394) (lf 134151559610406) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16577880275) (lf 10939662382))) (node (node (node (lf 1409392645) (lf 1008892084880637976) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 122609640030244) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 8929206034056095482002) (lf 139105067180221)) (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (node (lf 7852204083) (lf 5460866824533992112136) (lf 7852204083) (lf 7852204083)) (lf 140752589668560) (lf 3391773)) (node (node (lf 14429642887) (lf 1116987273641852972) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 114359142055956) (lf 138001394393259) (lf 138001394393259)) (lf 1117020816129425576) (lf 3490145)) (node (node (lf 2214797329) (lf 138546787516480) (lf 2214797329) (lf 2214797329)) (node (lf 14430036103) (lf 111062620389426) (lf 14430036103) (lf 14430036103)) (lf 139104933028053) (lf 16644595832))) (node (node (node (lf 2617368583) (lf 524312) (lf 2617368583) (lf 2617368583)) (node (lf 103915460059277) (lf 1004410480989077554) (lf 103915460059277) (lf 103915460059277)) (lf 134704470204565) (lf 2105567)) (node (node (lf 44531361882121) (lf 954855485616799784) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852040213) (lf 127552476479496) (lf 7852040213) (lf 7852040213)) (lf 1925351) (lf 3195179)) (node (node (lf 14698127515) (lf 14227767342) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 936846584397053988) (lf 68723839311901) (lf 68723839311901)) (lf 1941613) (lf 3375481)) (node (node (lf 1466531) (lf 14630649946) (lf 1466531) (lf 1466531)) (node (lf 127557309071496) (lf 9002947957855609290808) (lf 127557309071496) (lf 127557309071496)) (lf 16712130791) (lf 92368640737296))) (node (node (node (lf 92918464454791) (lf 756690502392545308) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583834159) (lf 14966784056) (lf 7583834159) (lf 7583834159)) (lf 51133398278219) (lf 8658067521)) (node (node (lf 1204243) (lf 1008898683024703528) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 801722100888141844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852564549) (lf 3178821)) (node (node (lf 103914386186389) (lf 138546787516462) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 13556596772) (lf 516151) (lf 516151)) (lf 16040911055) (lf 107212047908880)) (node (node (lf 2751782949) (lf 860268901815189512) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967695) (lf 1098981670956793916) (lf 131405666967695) (lf 131405666967695)) (lf 136905775456441) (lf 1134986279256440848)))) (node (node (node (node (lf 1204359) (lf 9664593936) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 105014769303588) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 127557308317776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846250171)) (node (node (lf 7453250302387237781643) (lf 10469507100) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 13960208464) (lf 63225878437907) (lf 63225878437907)) (lf 778331) (lf 3211529)) (node (node (lf 85771907383428) (lf 116559775957036) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475176) (lf 101165002326036) (lf 136351858475176) (lf 136351858475176)) (lf 16577781927) (lf 3359063)) (node (node (lf 1269911) (lf 16643981376) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 129753781469226) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16309182643) (lf 1335360))) (node (node (node (lf 4630683653) (lf 11274616856) (lf 4630683653) (lf 4630683653)) (node (lf 3020251149) (lf 127556167467044) (lf 3020251149) (lf 3020251149)) (lf 51132995624981) (lf 1153060609606975724)) (node (node (lf 774698310208405636) (lf 1008892085954936860) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3422855189) (lf 6789068426640514777096) (lf 3422855189) (lf 3422855189)) (lf 843877) (lf 3359007)) (node (node (lf 84626873552489231146975240) (lf 100063074762798) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 9932865556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7449960491) (lf 3309923)) (node (node (lf 6509830161) (lf 138552290541646) (lf 6509830161) (lf 6509830161)) (node (lf 13356277897) (lf 127555295051826) (lf 13356277897) (lf 13356277897)) (lf 1135043461982863588) (lf 79169132363792))) (node (node (node (lf 10134560903) (lf 136347495432216) (lf 10134560903) (lf 10134560903)) (node (lf 103365704237196) (lf 1004418177570586674) (lf 103365704237196) (lf 103365704237196)) (lf 1098995421161226388) (lf 2056415)) (node (node (lf 114908697059469) (lf 9150404808059149271080) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 81373255860236) (lf 31339772796967) (lf 31339772796967)) (lf 1990891) (lf 3359031)) (node (node (lf 14698111115) (lf 917550) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899919622172) (lf 1098976173398310948) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 13429788191944845590572) (lf 3539321)) (node (node (lf 30239724199943) (lf 136354475212896) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 129754720993336) (lf 120410416439435) (lf 120410416439435)) (lf 16577880247) (lf 6862963493724590800912))) (node (node (node (lf 11342520453) (lf 774704902110019612) (lf 11342520453) (lf 11342520453)) (node (lf 4362444817) (lf 105015977672764) (lf 4362444817) (lf 4362444817)) (lf 999919527894007962) (lf 8657969249)) (node (node (lf 10134659219) (lf 11543101484) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 9932406804) (lf 3825655833) (lf 3825655833)) (lf 15638241477) (lf 3293509)) (node (node (lf 103914654638221) (lf 1116992771199598646) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362575929) (lf 1098992666072973348) (lf 4362575929) (lf 4362575929)) (lf 7584194641) (lf 1335320)) (node (node (lf 2751782921) (lf 891817738707189768) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092566125297806) (lf 114362363281476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1153058410315284712) (lf 819734304535265296)))) (node (node (node (node (lf 1335435) (lf 8265105194513416765456) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 105015977410596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118211795902611) (lf 14093615186) (lf 118211795902611) (lf 118211795902611)) (lf 68727329366109)) (node (node (lf 9887652997286160605194) (lf 1116978477548437532) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 133603213598867) (lf 1564764) (lf 133603213598867) (lf 133603213598867)) (lf 1827035) (lf 3293453)) (node (node (lf 116558702747780) (lf 138550008840236) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513960) (lf 7674692292762348781588) (lf 16644513960) (lf 16644513960)) (lf 13282160193960349040680) (lf 3391835)) (node (node (lf 1237135) (lf 116555749425216) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 101167015591986) (lf 1630279) (lf 1630279)) (lf 8389599349) (lf 13087146048))) (node (node (node (lf 13221568645) (lf 4295344152) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 860285396771553322) (lf 59926403964965) (lf 59926403964965)) (lf 64327672045637) (lf 1139548161054703804)) (node (node (lf 9731956875) (lf 774711499179786280) (lf 9731956875) (lf 9731956875)) (node (lf 4094107669) (lf 9127100424) (lf 4094107669) (lf 4094107669)) (lf 942147) (lf 3227941)) (node (node (lf 10330428900450345582600) (lf 116553870213166) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362575931) (lf 9003074038853966594068) (lf 4362575931) (lf 4362575931)) (lf 15906726091) (lf 3178861)) (node (node (lf 15100813457) (lf 14227996756) (lf 15100813457) (lf 15100813457)) (node (lf 15638077637) (lf 9003074055346641010738) (lf 15638077637) (lf 15638077637)) (lf 1135043461982748884) (lf 702640709794234384))) (node (node (node (lf 13355835527) (lf 917528) (lf 13355835527) (lf 13355835527)) (node (lf 3154468903) (lf 1044940128856637490) (lf 3154468903) (lf 3154468903)) (lf 12618104422856248573974) (lf 1958111)) (node (node (lf 114909770817677) (lf 92366493450280) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107957911) (lf 8707628891700623392780) (lf 101717107957911) (lf 101717107957911)) (lf 1990819) (lf 3244349)) (node (node (lf 51129237020685) (lf 1008922871206674478) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905906333) (lf 1098979471933243428) (lf 139100905906333) (lf 139100905906333)) (lf 138554371817700) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 138555109113976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 9002893916859104002108) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2039929) (lf 837748699420803088))) (node (node (node (lf 2885787659) (lf 10469359644) (lf 2885787659) (lf 2885787659)) (node (lf 7583834153) (lf 945863686705791044) (lf 7583834153) (lf 7583834153)) (lf 53332555817045) (lf 17249050849)) (node (node (lf 12013723795) (lf 819749694476828716) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 91269397528596) (lf 66524279136281) (lf 66524279136281)) (lf 1099008067021611204) (lf 3162443)) (node (node (lf 846764701413228692) (lf 1135009369000771642) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 581699) (lf 15838576676) (lf 581699) (lf 581699)) (lf 7852679251) (lf 92369916002344)) (node (node (lf 7046766629) (lf 860268902083624972) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192783) (lf 134153572876356) (lf 62128917192783) (lf 62128917192783)) (lf 1153058410315186360) (lf 9664200720))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79172353916944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 882810539720867852) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101206735) (lf 114362765934666) (lf 15101206735) (lf 15101206735)) (lf 16980599027)) (node (node (lf 11476770955) (lf 1134992876326207516) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1098986074036666436) (lf 1466419) (lf 1466419)) (lf 68725718605853) (lf 3195139)) (node (node (lf 1220629) (lf 837764096207568940) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 6936777493816350752788) (lf 8120639513) (lf 8120639513)) (lf 16040927463) (lf 3490127)) (node (node (lf 221207) (lf 9298167921729048674362) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 107763280150566) (lf 1663171) (lf 1663171)) (lf 16846332147) (lf 10939269166))) (node (node (node (lf 1409359877) (lf 85766202163224) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578930204834) (lf 122609103093796) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8043744303020015894674) (lf 134155988795496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 114852675792889672121417788)) (node (node (lf 95118293049483) (lf 119857237147676) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929061901273685835922) (lf 16376127604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 12987084341976450695200) (lf 3490073)) (node (node (lf 12282159251) (lf 9298113870836938735660) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 107762072190996) (lf 103916399648923) (lf 103916399648923)) (lf 136904835899561) (lf 3408225)) (node (node (lf 2214830105) (lf 1117015860944044096) (lf 2214830105) (lf 2214830105)) (node (lf 15503843527) (lf 846774592655032370) (lf 15503843527) (lf 15503843527)) (lf 136905641320661) (lf 1335408))) (node (node (node (lf 1105927) (lf 100059853537304) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 860288695843356722) (lf 33538124849165) (lf 33538124849165)) (lf 134704470319301) (lf 2105595)) (node (node (lf 927820697673220230) (lf 92363272077352) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4093943829) (lf 114358336749576) (lf 4093943829) (lf 4093943829)) (lf 1990885) (lf 3227943)) (node (node (lf 10537361555) (lf 136347495432238) (lf 10537361555) (lf 10537361555)) (node (lf 4362575917) (lf 1062942977795899428) (lf 4362575917) (lf 4362575917)) (lf 16846250155) (lf 3457393)) (node (node (lf 417827) (lf 14362214486) (lf 417827) (lf 417827)) (node (lf 114362498449544) (lf 108863999754296) (lf 114362498449544) (lf 114362498449544)) (lf 8121147447) (lf 9297861653864642740240))) (node (node (node (lf 1122313) (lf 123152819290136) (lf 1122313) (lf 1122313)) (node (lf 3154452497) (lf 936853738202202168) (lf 3154452497) (lf 3154452497)) (lf 1108007568553853078) (lf 8658067577)) (node (node (lf 936836693155233932) (lf 136350717116456) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925158) (lf 9395994636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258149) (lf 3506497)) (node (node (lf 85837127663781805736280076) (lf 1117015860944044078) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 1098981670956531748) (lf 1564735) (lf 1564735)) (lf 7584210991) (lf 107212047761424)) (node (node (lf 1035920284480454790) (lf 1135030259722092640) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858300615) (lf 115461338054716) (lf 114912858300615) (lf 114912858300615)) (lf 13872528070710259417144) (lf 1008885487811018768)))) (node (node (node (node (lf 1335429) (lf 116557896908816) (lf 1335429) (lf 1335429)) (node (lf 127554691580040) (lf 882810540257738772) (lf 127554691580040) (lf 127554691580040)) (node (lf 123159329751184) (lf 945870277131780176) (lf 123159329751184) (lf 123159329751184)) (lf 16846315739)) (node (node (lf 11476885643) (lf 8264979100320919928860) (lf 11476885643) (lf 11476885643)) (node (lf 7718002739) (lf 13557555274) (lf 7718002739) (lf 7718002739)) (lf 68725718556701) (lf 3293443)) (node (node (lf 5704491029) (lf 94565516705836) (lf 5704491029) (lf 5704491029)) (node (lf 66524279021593) (lf 9002812830075578630164) (lf 66524279021593) (lf 66524279021593)) (lf 16040911047) (lf 3227987)) (node (node (lf 1319055) (lf 14630469696) (lf 1319055) (lf 1319055)) (node (lf 1459212463387459588) (lf 101166478721066) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16577880243) (lf 13087146030))) (node (node (node (lf 2483134469) (lf 1134992876326060056) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1564708) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 141304224719085)) (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094058533) (lf 630578717038575624) (lf 4094058533) (lf 4094058533)) (lf 123709957996704) (lf 3440925)) (node (node (lf 14429905047) (lf 1135001672419770412) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393243) (lf 936830092528189460) (lf 138001394393243) (lf 138001394393243)) (lf 1925227) (lf 3514795)) (node (node (lf 4362346521) (lf 119860592590926) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 9002947954557074407474) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905641205973) (lf 16913031292))) (node (node (node (lf 2617434119) (lf 116553870213144) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884139) (lf 891817741525762098) (lf 130304812884139) (lf 130304812884139)) (lf 134154714497220) (lf 2105535)) (node (node (lf 5435957261) (lf 1008898681950552104) (lf 5435957261) (lf 5435957261)) (node (lf 11363716799950966112276) (lf 129751499767816) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 1990887) (lf 3309867)) (node (node (lf 12550627475) (lf 14362001454) (lf 12550627475) (lf 12550627475)) (node (lf 4094009373) (lf 11945787428) (lf 4094009373) (lf 4094009373)) (lf 110016824881924623630630956) (lf 3424633)) (node (node (lf 88255274378863047984037892) (lf 136354072559706) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 115461069619256) (lf 1663051) (lf 1663051)) (lf 16712130775) (lf 756683909751963664))) (node (node (node (lf 9731907719) (lf 756690503600504860) (lf 9731907719) (lf 9731907719)) (node (lf 7583686673) (lf 1044940129259290680) (lf 7583686673) (lf 7583686673)) (lf 67626206978131) (lf 8658034801)) (node (node (lf 3422724115) (lf 819749693805674540) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 828743699055018004) (lf 1515577) (lf 1515577)) (lf 6778560549) (lf 3195205)) (node (node (lf 103914386186381) (lf 102266795671606) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 13959299108) (lf 516143) (lf 516143)) (lf 131407344877774) (lf 13087408144)) (node (node (lf 31338833174565) (lf 105012487553032) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532684431) (lf 8707908141265799938108) (lf 131405532684431) (lf 131405532684431)) (lf 141303956283577) (lf 819734301314039824)))) (node (node (node (node (lf 1335431) (lf 136349106503696) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 105015306240036) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 129756331606096) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846119099)) (node (node (lf 1155085) (lf 954848888547180572) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 14094426194) (lf 102816619585683) (lf 102816619585683)) (lf 778327) (lf 3326217)) (node (node (lf 116558702747794) (lf 119858310889516) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513974) (lf 8707691946493453205524) (lf 16644513974) (lf 16644513974)) (lf 15503777959) (lf 3424599)) (node (node (lf 1269903) (lf 16912449600) (lf 1269903) (lf 1269903)) (node (lf 15369674949) (lf 134151828045866) (lf 15369674949) (lf 15369674949)) (lf 9224480056519836713138) (lf 548928))) (node (node (node (lf 4630814725) (lf 92366493253656) (lf 4630814725) (lf 4630814725)) (node (lf 7315234859) (lf 129755190755364) (lf 7315234859) (lf 7315234859)) (lf 64327135158341) (lf 9445872513900345131196)) (node (node (lf 774704907278172292) (lf 1116978477548830748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7852154917) (lf 6936642379230459625480) (lf 7852154917) (lf 7852154917)) (lf 876645) (lf 3522847)) (node (node (lf 10330428900450345598996) (lf 102258876825646) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150619963546) (lf 127553281785876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7181262891) (lf 3211625)) (node (node (lf 6510092321) (lf 117661971955796) (lf 6510092321) (lf 6510092321)) (node (lf 15638077639) (lf 129754318340146) (lf 15638077639) (lf 15638077639)) (lf 1135043461982863572) (lf 954842291477086224))) (node (node (node (lf 11208302727) (lf 14227767320) (lf 11208302727) (lf 11208302727)) (node (lf 129754989961386) (lf 12819251250) (lf 129754989961386) (lf 129754989961386)) (lf 1098995421161226388) (lf 2056383)) (node (node (lf 114908697059465) (lf 11274813480) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 765688905285795852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925315) (lf 3424567)) (node (node (lf 14698373275) (lf 16643981358) (lf 14698373275) (lf 14698373275)) (node (lf 103916399599773) (lf 846777889042399268) (lf 103916399599773) (lf 103916399599773)) (lf 13429788193594314358828) (lf 3187075)) (node (node (lf 56628003266567) (lf 138553498501216) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053962173398212802) (lf 134152767569976) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16577781975) (lf 774698305040252944))) (node (node (node (lf 11342585993) (lf 94568469331996) (lf 11342585993) (lf 11342585993)) (node (lf 7583834157) (lf 891820491177246788) (lf 7583834157) (lf 7583834157)) (lf 1126021967331868826) (lf 8657969217)) (node (node (lf 10403094675) (lf 954857684640055340) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 1062930883167944724) (lf 8120639543) (lf 8120639543)) (lf 16443613413) (lf 3342661)) (node (node (lf 103914386137229) (lf 12482773050) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 14093533220) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8657969257) (lf 1597464)) (node (node (lf 7046766631) (lf 909832137216704520) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125265038) (lf 115461874925636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445854497302812360888) (lf 837748699823554576)))) (node (node (node (node (lf 1597579) (lf 963849492611383312) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 107764957872164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133604958691475) (lf 134154512400466) (lf 133604958691475) (lf 133604958691475)) (lf 68727329366077)) (node (node (lf 9887652997285959254020) (lf 1134992876326354972) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 837769598262853778) (lf 1826908) (lf 837769598262853778) (lf 837769598262853778)) (lf 1827031) (lf 3326221)) (node (node (lf 1237015) (lf 8043735273822407524396) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 103364025614356) (lf 1531963) (lf 1531963)) (lf 13282196222757368004648) (lf 3244381)) (node (node (lf 1564823) (lf 1135023662652096576) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 9002839868166017318962) (lf 47834057990151) (lf 47834057990151)) (lf 8121131109) (lf 14228676692))) (node (node (node (lf 10000375941) (lf 376856) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 860288695306485802) (lf 59926403964941) (lf 59926403964941)) (lf 51132995510293) (lf 1153060609204256956)) (node (node (lf 9731956871) (lf 94569274638376) (lf 9731956871) (lf 9731956871)) (node (lf 7852236857) (lf 1044909887320260616) (lf 7852236857) (lf 7852236857)) (lf 942115) (lf 3309861)) (node (node (lf 1269787) (lf 117653516058670) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 11140382756) (lf 35738222026781) (lf 35738222026781)) (lf 15906726059) (lf 3244397)) (node (node (lf 123156108116112) (lf 136353669906516) (lf 123156108116112) (lf 123156108116112)) (node (lf 14027366537) (lf 7674692312553558081592) (lf 14027366537) (lf 14027366537)) (lf 2023543) (lf 6862891436130552741904))) (node (node (node (lf 11208417415) (lf 16643981336) (lf 11208417415) (lf 11208417415)) (node (lf 4362461229) (lf 1062954527366152242) (lf 4362461229) (lf 4362461229)) (lf 135804116164807) (lf 1958079)) (node (node (lf 114909770817673) (lf 1116985074618204200) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802102669491) (lf 101164465455116) (lf 135802102669491) (lf 135802102669491)) (lf 8929278100447367282850) (lf 3350935)) (node (node (lf 51131384569877) (lf 116555749425198) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916332482716) (lf 882808885621522468) (lf 103916332482716) (lf 103916332482716)) (lf 130307833233580) (lf 3506557)) (node (node (lf 100616656707719) (lf 1008922872280514644) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 111063291478076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 66528306077753) (lf 79169132544016))) (node (node (node (lf 5033271307) (lf 963856087935991836) (lf 5033271307) (lf 5033271307)) (node (lf 7583637521) (lf 13154902084) (lf 7583637521) (lf 7583637521)) (lf 68725987057755) (lf 17249018081)) (node (node (lf 14161207443) (lf 7822239236948668891180) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 6789167512429386874900) (lf 4362543145) (lf 4362543145)) (lf 1892455) (lf 3244363)) (node (node (lf 846764701413228684) (lf 116560715481146) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 614467) (lf 16375513124) (lf 614467) (lf 614467)) (lf 7852679219) (lf 107213658521640)) (node (node (lf 57727112224777) (lf 105012755988492) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412305) (lf 114362497499206) (lf 53331750412305) (lf 53331750412305)) (lf 1153058410180968632) (lf 954842291477413904))))))
set_option maxRecDepth 524288 in
private def p20547 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131c5e28249059a0b2415b8b1517822e7407c82a5064a2e3c6218adf080b00fc1d0c177022909260298ac3178a033402a8bc906fe138435f86910dea0e420e7c5ff0c9217ea066c02916b5015602a84c9098a03341bd837d178a2f1c27c8bd507b60f9c5e585710f51033602a8053158631645eb84e1099213140e78bc509f22d6c5ea81ff07b6033456f804104921ae434286f9080a0e845e542498eda08bc12482cd016e2f040bb8b14880b15c426484c500aa0f6c1f084e10d761af4344868b0e161cdc39f851d09721544202822f019202d2066c3e103fe092c3b686b90d761a1434486f90e160e840668bca872f036435e42478e2a1d9435041cf98b22f5c02a80531586073c37686850df20e2c28d84c9098a0f6c1d083cc819b03342b88404839f138461f839280ab31645eb84e100aa2f1462080531586022456f802501262e3c62584e10dea1a4435f8b5b016307fc3b6405580a62b0c0448adf004a024c5c78c4b18b22f5c27084f916b62f540ff85330eda1af4345873f17a218742aa405380a6073c5e284f916b62f54623805500a6073c5e284f917aa2d6c6238c5917ae02c42be8bcf097a12ec03d801b09c213242638397077e10ac5e5846b0ae20f4c4698550839f31645eb80b1097a014c2708bd1087a0e3437686f50d0a1a4436586bf048e2b7c0438b8f097e073c4258b5a897f31645eb80b10afe2e7425f84bb00a601ec00d8bd5046e132c2638aac848f0e2c62c851b048e13f2556c21f063e0a92058c0b117aa13e45e28b5b039e014c62c8bd709c2310437a86910d7e091c56f8087171e212e0fe82310ed9091e2708c5917ae014c27c8bc518821bd434886bf16b6073c00d84cb098e212c5c781fd0eda091c15b8bc1189a2e72425c6f50d221afc5ad84f9178a004c26584c3188607ac0f981e7170902c65ad854d00a6316428d84e10382311c27e80b106fe14c41df83b517962f1c2b885010aa21304195c73d0eae1cca058c51b0a9a316427e8053188e01565e4808915be00bc02a86cb0d0a1ae462b405580a62f240498b8f0a66146c2a68c5909fa311c0e0807b043e0c7c624405398b22f5c0298b5b0996132416682b7162a2e7401d80f90045014e02a80b11782132c2628a6b14da2d6c0178adf06562e3c126805304550cae02a8b5b00ae2e140f981cf17aa070c02c8bc70a02011c12e884b1559073e27c8b5b006e2f12058cc5917ae0b245ad405598be073c5ad405380aa014c00480b106560692631c3910aaa318637880d98e961cfa058c17501b202c20e7c057170a070c00a8c5917ae138426584c703e6073c16482b717822e74152832504622e3a62fcb5b00b22f1c35f86910dea0df42708c5f17aa13e41c88bc498bf015c5c281f309c21aec344873700b22f1c2808c5d8ae6147262ccc5916b613ec5e2803709c2316c5ad84f704862f5262dc1fd0ed9316635f86910dea2d6c27d8bc5006e0dec270839087430f841f38bc70a02012c1d04c5789ea2f4c27084cb09861db40f581ff03e62b0c5c2805703cd31565ad824b0a9a00bc5eb81c109c2132c263837b071613f462a82cd173a2c5416480f9054a2f0418f8325171e01f4299821f0d961a14376873d072a168c2aa4c5589e6314e5ad8c51856e2f5a627c5db025e0ba2626c3250549312e11d8b5a9893131c00e801b09f62f5c5ad82b7054a2e72623c23d04962e3c0438ade988b15cc2a84c438062071411d84ef039d31061bd838d187f10f45e84c3d89da00d422183949877176c09784649873048c2e2813b0bce30de353872f0ea504763058476822f047400681168967126c2594c33811214f41ed84a107ee192c32986390ab9155e1c38c328aa7155c25b8552986b30bc08a4c338a92024c1ed4c318c2a0cca617c0f701ea0692556c2370e2118fe0b58171014e069407a8aac8c7b18f4323863e955b0724059802302d605c45564bc3839a2f0a1fac4a107e91bee39186fa8dfb1d5c37e40058d0a1be2000c0050002140c0ed470187061c024bac7570d951c4600280030a660872346c68d0e21237e28083a091ab1a2439b48d38dfa1d5c39e484b8b7a076a362c7590d891c0627d844d07351b0e34887008b7b1b143ac86cc8ac71d5c361412d825204b401145618ac613142b041278256049c01145b78c16053423b430581f20a8a17fc06d00e6008a179c5bd098e16da178c2f306060bc417f88d485e70c144ba82f311bd0c1617b830511a5211e4258c2d060e0bdc4234c2d909625d417a885490970c0c178830110952b76121824104622b725f7cb7d048a2b625e1c0f90b160a8a5cfc18d032a05fa5aec14b02922d725abc18f032e05fa5a4c2db062d1db60e081ce855b1db41568b5695672acc5a482a905762d325a4cba305562d82156c2ad16ce0aac5d447738c9e191c11083368edb2d2415f82a905762d52156c2ad05862d2a3b3c7670f3a1db413787888ecf1d9c3c7826b0ee52e6623687a296af2d245ab4b5d81f2008c26d82a496932d7415982c916912d765ae82af173d1f7613682810fb92d5e5ab8b99056e2f0a569c5750af22fba559cb9b16b20abc5df476784da0a043b34aaf80b62ab602f81a48fd709b414087ea806700cc556802500522b4a556c033156600bc5564033804e00b40198aae9857137426d807100ea008a614c1b706ed) (ReplayFast.packedGroup 6 0x32be30a8336995b1234335836c995714fc1134ca9836e19e425546278c4e329e38a86e2994b12ac643813a99471b0437b407380e602ac0724ca186ee1d6409d4c9f824e0baa64ec07701c9326e05d83e499330fec2564c978c2e11ea64ac0ab014a008a092c12508b91d863088760992702fc0744761829e0a7419c46b38d661d823a8c75106d932460dd84b2991f053423c4c638c661162619c3970aa930a60ab861708f12d7632c84668d0b1b9c2b884aa82cf1a140b348df8afa0db2425c089016d1d9624a86ec8ec7181c351475d881a1d6e0de84b28eb31a9c37347578d1a1bca238c60308e11d46313874b8e2a1c9a3a4c6830e491d1e278852c8e8b13c46364735874a119a399c1050b2a0a92397c3fb0e47025c072472189e230ca31fc03f0c7d1a561b986948e3f0dec63141f1805207c2253c671094d1c2e0e68b5c84ff09fc385470786d21d621cac37b07291b2e1bd86ca81d714dc07546eb86fa237a270c5cd09c112fe33d84be8953139c425421b838a086a10ec1c504390db624984a885b30db416c41dd838607720edc1c303b507660e181d887a30dfc1e8441586d230a21bbc36906ed0e461bd8390871b0dec1c64381870210521f1c49907c5062637581888dd31bac37446d98dd61b62354c6eb0d511ac639786b08dbf1cbc38346a78e5e1a9a360c6df0d811a7e36f869e8d2f1b7c34b40078e46001a34ec7230d391c763a487468e0b1d2438247138ea21c4a369c7510da51c5e3a887168e2b1d743ad470d8eba1c72322c7650c891a0e3b286828e071d9438a46ff8eca1c0a36dc7650db51b563b286d48dbb1d1439046d18e961c7a35bc74b0dfd1ad63a586dc8d5b1d2c368469b8e961a6a260c757098112563ab84948d1f1d5c38646458ec61912260c73309811a1e39a84c083131adc0c446838d6a0622003c68f000d125e3438006892b1a0c003436b8356124c25487270eba1ab40a081650eb6181431287250eca1b6c15c832386d60c8a238c49508e1116e24b845a88bb125c22e43e589320f921e9c37f07a5105e1c08416991b124c25344a589261292642c3831909320e24e8c8298f706dc63d4c7386e231ca08ec49d023931663298c5898cf072c6334c4d86e23132632c38918c92ab629b8aac8d230e1c34846f98b2a1be22bfc3870afd30f61bd8c3c991706ec25845fb870e17ea1d1c37d074530c61b88c3087f312841fc422583960892114c1cb0451089e0e5822688e71274239439b87060e6a1efc38707bd0f661c383d887af0e1c1eb4305839a0c121f9c4a107e50fc625083f087ef12841fb42e786e60b9a175c37305d50bb61b982ec884b0e24212433986e20ce2199c37106650cc61b8833083cb07240f241e9839207a214fc1cd053d0a8e0e682a2885b0e2421644278712109a0f1c1c903c511a624f846888cf127c2334465893e1192172c37305c90ba61b982e8854f073415342a1839a0a82152c1cd054908b60e5822c875f0e141d743db870e0f6a1eec38707b910ae1c4842a88c3127c2304463893e118a23dc49d08f511de24e847688eb127423a4479893a11e2257c49b095d12b624d84ac98ff0e1463f4c578712315a115c1cb045530ee24f8c3a897b073425e4c4f86e6313a380c0430e01322609b8c878e521a963a886a48e331cbc38c46d78ea21b5a642c4f90735320e0aa811c9903015c03183c898ff018c28b83ae98fb1a14637439386f60e4a63dc4930cf2129a3b9c1530ee531e663c843b086e2c9a63ccb3308862fda214c389085131de0d4833f0282059263ac1ab0e620594359c6eb0d6531ce30683328957124c2554c718e521d3e3a8874e98df124c0d5848b094d31b6286852c98d719243288634885316542144c69893e175c1d58466885304142144c67870e152426f433586e20cd2632c0fb085501e6008801900f1317e5bb843116d1316632585390c75315e24e849f0849315628a85110cc5251e1378946989b183419a4c4b871210a2624c1c90a1a079219bc371066d311e1b8860d066d310e0a5817e84571524049822a9883199c2ce8624987f06e405680e697a3139428f4219838a01f410c438f86f60e3a10fc1c500fa087a5e7c9cd13b611fc4e94aad838a020410f439589d20e5237ac7230de9234e27b86330b69203626284c70c311ea608781648eb319b41bb463f815a029c31f805b00451cfe1bd84e907211cde4ba86b88e5b17b42f9866281d7020410e40e581d6063c072470b84d209f43ef46f9820a10b216bc36d05ad092612486ee8d9700ac1c846958046049c14d82e88d2302241ec468b893e04b4011814703491a2620183fd10191a1639386078eba1ab22ffc6090c0e137a0f3c1c903cd17ee04483da8aff02241ee457d8dce15c6397872c8963126c258454f893a0dc430b866289c314842fa44bf8b5a18e225ec595020a0a8a0c1c58509be17342dc41818302062c0c1432b89820cac2aa43a38a0a01441d141f183e212ee3b6840580d21aec124c7590d29033601f811480a7014c5e984f5178a13cc2788bd518aa2b7c5ad8bd7059a0b2415b8b1517822e7402ac0f90809014e0298ac316b607fc06680551792138412484f917aa14c4121876d0d7a1a2c39f84bb0ae6153a25dc24909f22f5462c8bd70c3a2f42235c40d096509260298ac316b607fc62c8bd70996)) (q (ReplayFast.packedGroup 6 0x12c035428b89ee15720f1c4d50b69001e69a83710d96078c53b8a1f14960a2c1be81c1055e0ad41558a8714e20a4c5078a6309ee18cc14a86eb06c60d844f9844b02ee08bc1278029009629f450380071481078e0f18a2e8473162407d844b1895078e69a837106e600dc0f18239055e0ad41558293154e13dc1f08a7306c208bc12782530eda1afc35d869d0dea235439c86ef00ae0a540f48a6f14ca133c5e885dd11a51bbe37789ec8e730dc41b0822f06c6056437789fd141a032c03e80988ddf1bac21783928dd70dcc2dd84cf03d2196e004801502310f863198a72852b080c686429383d60dcc0fe8d3a84731b2c69a8a610526297411c81eb03fe34344f84239847200dc14a876c84730dc41178cab147a08e468a8a48852b13dc35f86bb0dea23541c98bd1085e17742dc858914a610c452d41e3806e1b2c69a8599056e0b0c5238a4f14ba078c0f582950d7e1aec37a88d5072616845e842958eda12a41178cab1479078e1b98d16800b0014365828b03c628d415b8a5c83c728bc3658d3506e60adc01b8a4f14be1bac0f181eb0cb60f82145ca1f03cb0adc5254005800a0a2c69a837106e60a4c14a86cb142e297c01b81e5099a1bac0f181eb0cb61db4117823d1a71196e0f5865a8dd70794266803706e2004c02b822d13e228f40ff865b047a1db20f2c03706e20dcc0f281e903d6004c32d876d045e08f469e46cb86e20dcc343c2a1053e133c27fc01503d10a4e1b8837305250a561b88373150e34945254293949e3494546428b86e20dcc5558d2514b900160028aa0838f01f404d400585260a5453f8aa3038e00dc27f81eb05160014376839089ff00dc27f82430e750f86121876c851734d41b981e303ca34340238013099a27d44fb83db07c21baa0e3c03706f613fc0e3853105161a1c37a839089ff34d41b984ff0a0207a402b89f485170dc41b9828f051625ba14ac2931a6a27bc5118a371a1a14040f585730a3a1ce406c8295144a14c44c9895504be154214acc5d142a14cc11b8550852734d41b883730dde07ac0ff81e303ca287c5118a37008e004c26684ff005608b450a8293144a0f6c1f086eb000a1bb436542938a660dec0e3837106e602041c886ed0982125414a829312dd1bbe6a18a2f14fe1b2c014850100961bdc37786970d822354034876d04f2147232dc5010cb531761b888498a92024c116473b8eda196e35d88d518b9177e51d85df09f60dcc26181e906e2131c00a82a7145e2a9c15b8a568bbf177c51d864f06e6196c4fc8d0d0782080c2fe884714d5177e51d864f06e6196c6a583bd0bbe284439d85fd14d604cc426884905f6217a39dca2f154207fc27385df1422009c69a8a8b0a02347c2ee8d450a3e0e6c39d80410d8235045044d4d850230b6137893a8bbf193c1b9865b0e0217d418b864f0cb617d41b98a6b0bbe30b26a5c19100ce06840748a9501a635263fe87e104da20526a3c37106e634926a2c3710c9e0dcc32d85f50b4e0a845088a57056a28ba6a1cd3515153506120876c9a7f032c12084ba9a7b089451e4d3b862629ba69cc2271479001e03e80f30eda001c35f4d37888e11da69ac3731a67145c03181e88bbf29ac55385df154134c629e857e9a5f004c0594d2d80fe027a695c37106e604142ca82a69a5314f42ae4d1b86e2346a655c371195531162718c449a4f05dc1af4d258b160a82691c07d013d348600d81188d371a6c35e4d1f86e60c5a68ec52b062d346e043822485230a442604bd18a022f421c0c58301e60e0268cc0fb0231345e68783149a2b18cc1b04d138b123192688c3730625343e327865b0be934361b9805703c5342e1a58706871b00dc1c68ca399461db22c9c42108d1163e2c9858e9a132c4c5e682cd16b132ce05d8cb292fb0d4c4be4d078b8a048c22e4cfb82ae185c23b4cd98cf616b42fc4c478cd633625f7c0bd017e008a398c67f19151b661ac8c4688b7048c2e2845a82c312ac0b086d90e610bf6096846682cf06ac0a1848102ce323216cc2fd19f5058617e81210b8e0b620afc15f02c22b52574cbef048609045744d05825e11a2417c47f105d340e30187509a0317142f14cfb824233ea07fc10301fe069267fc12319f533f620c846099f719c4652c1b1194926163028603130933e60048013016d33d60d78cf499ef06ec2574cf5869619b4180837699e70dc40a581a499e3052c19b4cef876a0ecc1094ceb82e630ba156ccdd0559205e675881699db052c6264ceb93aa100c4ec4ce98b1616e23a4c49302461d242554ce789ee16d20eec04903b91cde39b876c99cb061c09a4ce38212069c0b247058e0a1caa670c147022205ea66fc4890362336266ec0f9053d336e097846699b332343a5c74b0c491d46335875099af0e241c384748ec7005408a47098ec6058a0c4c1890e110dae246836a99ab106461d4cd380ce074428d821081c706045ab817f01c600ec0378cb899a301046424ccf8c2a088c19b4ccd97d62c7c2218bd89997065c074446b837a19f42354cc981f20462663c1bd198b19f42594cc3898a13542dc4cbd844232f2660c6b10dcd32fe33e8c90997b0a5c01142ff8cfa322a0a4c14702920bfa65dc0a90d1532e60a381490045321e2558c87027932de32486510c7532d62e98662996715a41f1458f8b1e198a658c8d50d75) (q (ReplayFast.packedGroup 6 0x5bc05b4d6b96fa15cc5bd490b921609b447a4d69835e1a126b3cc27166e0ae45da4d658212358e64484aa9ac33584136827d1175358645e826911e5357e0c3816298f706dc34248f98cbe19740bb8c348fb30674070457d98f615f420a46858cf21a1420a47d7921e1f6413588f88fa31f44137826d0fad1f4647982810fa1357632586590be925be35b84aa81431a744b7409d8b8e179a001c0a100060272395cc7109551c7613288f88af71cac38e857a9ab7356c181830110d5356e4d5830710a524264d6859d1355240e481834b067a2422481c903068a244227fc4ff054535660c5819701c122b607e82a2805700ac02488ad155601a20bcc1b902f109c613889929aaf048c6524d558372038231fc1c90c7d321e0d88c868e9306c43a4469589b61a5238fc4e90e3d350e2e98d428e1f10c438744a78cce129a681c47f1a05337e3358cde86d70d141b54d3d8a0e34f2156c02f0559354e01883929aa313bc6a84d45847e3512571c12b15c502c601480b08b27174c2c94cad835632b2075c1c501d5105633c84149a27112c68945b7893a16da6a8c0370721353e0c5819701cd352e1b0836502960ce2425c0411095351603e85330439350e26e84db025a008c1d6846681c706e40714cdb8bb6336a6a0c5070a12198a16bc5c705ad34fe20c814d08ed34f629c84f109bd017602e81a495c7077c1754ab195c6034c0678ab095c72b1c0658ae29a7734ec58582af15e934ee16382b1169d2c260dc80bf034929be53782b5059a2eba537cb31056e2c220f7c00503e607bc5374d398b1e0a92695c4a10182069268fc1af026d345e0e483850a2e17fa68ac1a9036606bc3d8470f88da291c24886d10e1d34362458b34909f34340878109109d3436413810d112d2dc65978b71059a306a682c56b09bd329e32586530c69321633d85f498c319c46804c5b893e127424089c2914b127c4524c578d222a42624c589085930f62c585b497a334045e1c7030e99059e33881669557158c3494a8d810e08a24f8c43113e129fe2258a0c94fb0b6c150420789ce07f41034a6585460ce2530c30114bf04dc3acc75906ed297600d811483e301240f84a5b81f20452120c02f09ce090462d48ad8a0601240fc81da8163139c05843e3915a12044ea418983120f8a50ac49f093a2852529c2b714b1293e0218c849493126c24e84850916272a523c46d0b0528f62c58a3b81f20a9251cc15902291a0e34183768d6f31c42f3468d991232321cac5310e1e1a3435b86f307a6000c1ca43df893a1284049854907bd28de2c582a4946b329c3114a2b893e127437c4a2589022162432c2ed062d20ae4158a2510c612344324a258902121c4344a2385d2211a4e4c49f093a270c23f89c8942f0d7431d4625836e19e4301847f0696342c6538624942b03ec2164a0d893e12745064a0f8b12315a506c0fb084d1be61c486f8941712742508a018a7a0f5a4ffc61702ae0cda286c53109d214324fec1c90419129e24984890b36129c417cc710bc520ae415882f105927de02881da855301fc15449f58c1611ca4f8c46d137127be29f855e93db14f41ed49eb8a920f724c1c35d04b525be03f809a843f14cc11f821e8a3f140428f44978d8a125a4adc2db0545247e2ed8d048d6b1ad435e46c783b60a1435686c691ab006c05b47f986e607ac18947578eae0e4a3f8c1ed0ed91d562ef85e28e830dc468a46e1945e085c3a046838d061b823a0ca57056a284237ac24d1a35160e0798583082d1ba627b85ba8cc3346c520461d855e295a2efc6e90ea9085e27285df13fe34ac50f837106e60a7c66e82a10036282c26a858b045a28e450a87f1042e0d8412986f51466187451b4217947228ac50f8a0b0872195c1b886610c9e186c37a835f0b6e28cc22b86351a622894236898312b6085c48f46f5845e094c51b85330dea1d042aa46f58dea30f23f8ca3914160b2c50e46cb8ac6076a2efc4e50bbe13b450f45df89ca0dc41b98d25147102d600980b48a3b003400d80b28a1b0e4c630855089cb13945088d47059a2a9a272c37106e633721cbc2cd141d0ab6125876c855311b41e9427580360a9a130c3970aa1081e2bc851c804b081c0158025140d081e4f9803113d504ce1308275128901ae13782811079001651d83730bbe0014624820709ca01ac0998a7f055200dc01589ee85530dcc28681e9002a00246248207055a28e45e18a170d960aa450e473b84de264a365c3731786285c4f783710342064408a817701c223543fc82890fe10ab61b9850d03d200540238009189207ac10384ef05760aac3658a4913e204540bb8d3f140109260bb80b68267139451782c1142101ae2728373189207ac1038d35055a1cec27682c3144627bc505802b0266110c035824907251cee1618a1e855b13941568a7e8ddf01f403f8a4118ba29e2156c3730a1a07a400a8013008e002462481eb040a081c37784ed0e761ce406482ad0586235606589fe855b16641b88373016605dc156473b858627ba39cc02b0726092403446ef885e0462375c25b04aa14fc11644e586e631241028a6a800b177c00286eb09ce139450f46eb950613bc51a40058bbe001451d46bb899a15722d9c4f70b6617ee26a855c87c3048c6808295986e04da149c28104de24f2003c53d0bf50016003800480d7) (ReplayFast.packedGroup 6 0x328e5678ca316f9209e0db81ab0362209a6f9cb8b04ba2e526f7c0a50156197c32e8659040a37bc18b4df1840a21925dbc127176e0ba26f7c12b024e0bb45dbcd8919292ed65da8573176d36d62a1822c9103220444c489d837202b4070488580360a92435c6751b691f660c687d8825702fc095806490ab0c04371c6e310d5005e00b80130012077c0938064908b221444e46e390aa09b44224607834e1c240b181230c0e268437186731b91259e63d89671082220433981091171219e42e826d107d2106433885104da21026f6cae30d290bf66d482fc9bd7073426f829b1929224e19e83490696224a6dfc18d1b7d37a60d781a9036e20b26f3c851034e22626f2c12314bd37562c58dd49827072c12c4c0d8ca6192c31d4c07980e2fd460689f11825378e1a48dc9198205a26e7c5070a22083a45bc99313220ff44c44885910a09b445b4881916a09b44404415882a1b94653874f1b9d370624389ca917306a41a48dc91982058a448c349067a2242268c4d11b81221e45c826d06920d2c44348b986920d2c45c4ddb8cbe194c32e864b1bb5279619c836292cf27944d3826d12cd378632f865d010a020c0d24ddf8012002c0634ddd811e06926edcc5503d1374e23f89409b9b05ac05b4ccb8316332a485c90b1ba6097c6e689929bb30e241c1844e9baf0b642294dd585b211526a7c1b91a9e05ea6e9cdcd12a93746208841908b625826e7c5990bc9371608481a70cce16746e246fb8b52165a301c0c100ee1bea0b2c603090e050c0b24d698b3a19c46b449f78242171c0d8859d0dae034c4fb4dcd84c6242a349c1230b8a0c1c6d74295834e0a5220bc4170d1e1a4a6e5c48b1b691ade6ce85c50d6d1a36335868c9b9306a41a483769b8f07241054d87836a0ffc2554b4189122d02620c4cf09aa15ba359c1090692069c3598376869b042c0d7834d091e1c1c359c6e50dce1a943588d8682cb05943598c409b8b04842e38d9e9b8733441e6490b9216246a6dfc19d01d10a56084829498e3194c32c82991b7e0bb23aac30d19ea16743aa416183623674638867102c1370626b856e8f5305041a187a88d1b06c408684890d1936fe0ca83389b7b194c32585a90c691cbe033872e85cf07240e682e69b77150c5464db998e217922f1c12f0bc5362e1a98d8a9b6f1ccc61d4db5834e323439487270d4a181c6c3cd87026d362e246859d1ad335a464645e398d2362a2cdc6750b3612242f185e50c8615cc31048f791ee09b4486441b874a106a682c56d1a09178e333859b0bc536ce1808a5e90eb0d4c43a4db1967215cc59b4a5f835e297a6d7c10d0b42367a6b2c12103620bd46b24dad85b2247a52fc1090692297a6d5cc7f079536a61c4838508c1334e09782ed18760b660e683890b2a137a0b0c16105b2334c04e4da785962dfa644c2b9169d31be0d8810b191231ba320c7030e9a179a2f4c3af079117962f486410bc936962e285e68837106c2304b4389be106c61d424384862d0a6d1c00903d1365e27c83cc9ad31ca4393874f0e2a178c3218c409727119c6cb846096f7022c11449dd8b4227725b9cb8904ba2e42121c24316e52d1e5bd8b4696e72e4c1188b7299bf0c346b44b7b8462090c5ca4b41869615f2560c1fd03da2b020fdc1fb16f52b7610081f503f62d021d1c3a302712b5e56e8ad6894f06c4253859b0c86337a6d0c301068e35a26cfc2950bc5367633884aa98eb04bc17648b1821204344584a6f836212ac39386070212358c64381870196058a1b6cc7506d91a8e5378b7515e60ae45a643a38cce1a8c35387150ea6188c32185e2848f0e8c386413b848e04ea6cdc48d069a15f26ccc1b10af5365e094842a9b2b0e7466d4d93832a0bb26c8c47908e6054462548df8cf2237c20a4d8f82421c26084870882c306c40b04d8d8cea12aa384c1a70e1204da098cc2f026123e601f88f88af719d42bd84aa9b17336c1d2856e8eb306bc08483490eb204e26c4c101034930de61b813a9ac3055c0a7842a994707c45c54405805202c4025840493ef19c4460c13b186e178a3ebc12f05d51d7e26284c30add1b2e36586b88e3b14cc388c6af0aa109c601b82708d5f1cf43a189750d821c443b6413382661aba386c50513ed1abe3e887d68c5306a41a687068bc31c343714271994635420e3c02f04e2071a001c02f000609c634d876c827b09c409e8d610e3906162ce86690d5e1ac43a7875f188218a432185e0827b35844604139827a061409c4d87830e05926c2c10508a117862b985e086d719ac1b54d8388ca31fa6c0c08907e52b6e3398ca095af2b5c56d4ca1835e328255fc99304be2552139c73305d9098e13b8263127509c6138827704c609cc4634abb82ae0ce2138c27111ba097c46841e780c6079a13ccabb03ee2afa099c27902652d1e5be823716892b6e5a3823515b509e6131827904ee1f7a56bc245046e2b5a5a1cb73046e2d0a6bfc1af1afb0ddc2ef85e69af7267463d89de9af316840868b3a905f167441784aa9aef0c9c15246d78362171c09086710dad04ce099880704be1fa236bc4ab0e521a9436b874f05ae04dc15c85e2982b30542b98c169aeb199c2ce85e29ae7033c56c471d8e3a243a6b8c671194b06c425546fb881203a2364c1211949076e2de81da87471b2437d83a29adf0fa42b74d6d810a)))) (q (q (ReplayFast.packedGroup 6 0x1fa43de87e50cee379203dc07b002e242c1f98417082915fe237857b8f661f9220bc2ef03d6105c03544158afe105220bc7670a0e14e42b784f10a9a146c2b28659036219c420b845b08de0e94233811f092615ec135889b0f3631bc1f7899c8af71e3444183ef18de257a249c4030af511be3dc826f04d6268222dc671036230e42e280d312dd105e0d885070a7215bc12884f10a36194c2b286590fc20dbc07687b3074a119c66d8461032a0b6419c80f1100e1fd43e287fb0b8e0cfc24b40f184da1ff2076c6710362124c61c85c50246116c2f387530e9a15c438c86a70c8a323422e813708de160421a804b020e03c420b80ec8aff15fc14086408f7324fc1408960882b105441047b3900209b440f457f934a09ac4b243f387e615fc4d5826b12d515fe3f5894687e70fcc411407b80f6005c035c57f00d61ed413687b28dc7201c6e487c48c8309bc4a145bd8bce02742e287f28aff214c3dc826b1085106e1a48496882b1f9c136880487e71fac40443ef8cb2106c68243ed88ce33f40ce857f07e501ee03d83ed07de005c50b81bf00f60814104850712160f1c1d2856f1882150c12b8317025e25a46f080c687db0ecc1f643ef80f60edc1f6ccdb062d01ee104807a838303ec227407b840a14a4177801712161d9c5c5825716a60d8c48582570676005c0df864b0cbe19743298d410a3607ac11781c1077a0ecc02080b300f637840418089023e0fcc2b7852f07da205c45b8d15092e105456d85c501a620721f6cb9116e62e245ff821d0b7a1c320e0c017172a285c48582570ece06fc294864b0cbe19743298d4103d608bc1f683c7075e34141f78dfd11f22ce432081c101a615d440a4641958e2bdc2d488b087db005c5ca890b04ae0cec3b381bf0a52146c0f5822f081e34141f688f916721b8c3208dbd116322c4140884e8c8304243e086410f892d4e4858529002e1d9c5c58317037e0814325865f0cba194c6a08c711746285c5ca80b31a0a01045a94ba38ca637840a982dd06712e56007801d01652e2e18b864b0cbe19743298d410cb2072c2a180871b6a137c14c8541032a37c25a9c3af081e0f1a586c3a900c92c2e5fa8c171bf22dba57bcb6f165a0b3460c4acf86c631c418b4ac39a762c7a50bc0091a5d070656780d30381278633389a8802f01dc00b49698cbe197432c82ed12cf06944ae8d768d8f01443634885862e22124aec65f0cba03f46c449578ca6192c50b4891811e36d2442cddb0419134e26984d90add134661d831686fb12044c74017802e14e46e7856f110a005c072890b04a60294039853909a20e141d4837d0426083c0e48b490046365c2ae8d05083e370a390cbaf055e2dd234acb6117460adc5f2437d81ca02946df80730cb20df410581c91bb61a5469e437d8a521964102831706fa37c2268c0c11996039432984d107e60f2c29483c71a620e6c69b8720910b005c29c84091b9e15ba43fc26d12b921565f1857317c115b6136895686fb15b42b580c106fa01942688dea908b150416d820e8dc71b8c0848844908309b44b4475f95ee0ae45a9473f997a22146da44d1870e134406083f28df722444bd83431135190613681af092e171443f44bb856e2c3222dc5c50c82116a0f8c4ef03e1125e3398d7c804f02fc03240179216005c013849700c6376c0e483850ca6196410982e105b612ec0728073079a332c05680a5192a150412b833906c61cfc1cd841f1a0a37d463f441f8ca6196420f86fa8e7f13ec653469795ea2cec15b8b0a8a83194c12683351b6912ee03181c90a1e0e1432f865d0cb210242b78c7f0a86119412c80d501ba03fc64a4497841e009e00b83851216196429483b701ca36fc01381c9040a018c6ed8c9505d20df40828d82804f242c11780c9002e0ecc0e083b7041603940568dbf00e614a4287838503d619646f88317039a0df4620856f0a8637f412b8027184a0eba013c22f008e005408a82a5167203b41ac80270d2e30f437b873f16d20b345fe437d8a1e0e142b583a91bd507065be8bfb09de328a00bc017079610243af8c4107920e0c1fd864b0eba242c32f86530cba083c10981c918aa0bbc26f854304ae096419d8097015a035406e88f9062e0b8416d81a5027e259c4c98d6b1b620ad45da40ed80d200a40138af4802f005c1e38383121603940528dbf00e614a4325875d0cb203b4177820b108e07245718ded05d2325468280f91afe22dc095c30310a903b606481eb121608bc076820516b62f545e38ac309d6012c01484ba81db242c11780c9002e2b1c1e383830cb236fc23380e5015a14a4325865f0cba194c6a0851b0eba07ac1058df1062e07340958c951bd603b414b85430ad6150412b88b706760d8c0e089d9082a19cc42089e11bca22d20e0c57504da2b3c5be8c0317162e54604802903820df4025870d0102125a6bfcb6f05822cb25dbc6731afd2b1e5638c1716de2f2c27581f1040a2e2200bc64b0cbe19743298d41081215bc2a184d909a2242c32c82590156029406a80dd1bde0bbc4238017176d37be485822f03d60ef4325865f0cba194c6a084090ade150c12c80dd01aa13642688def1bf52ce65938b391bf22bd26fecabd159e37e45624dfb96b62f545e28df989d609c26fbc05f1bb537d620e8464984b32540828464982b30542bc85751849) (ReplayFast.packedGroup 6 0x5840da8ae3024e008c1748297052a1602222c34512f50a56140826b0d0a0cf449c4057860e06c4338809708b61ee414a84d300ad105e03d809d13fa005c3b3806b01e2242c3298659082e02bc05387b5088a0d742b58ae31bda049c17582e903c21cfc12b85e38a7216f62ad84de8ad701ec02b4417802e01ac0d880f10ce2025c3da841680af084c10680571bb50276485809d00f6005c03581b10a0e1da418b87670ad6160661689928ad7029c05782ef0ca60a0413586850f1a0cec19e8939029633c419a884500e232f2283c0171a9111163fe8671075a16743aa8b410c4a1714408857b1a7e203a04ec2ef01e2005c0358671012e0274222831708b61ee4269c7b3021206c43388a6f1ac60cec0918c590927178c237445b850209ac3208882836b1dc414081b4888b005c04b80f105de01ac0d88671082f19143fe83ef84da1b8c3e286e70212297c1a486b11abd0276177806b036219c404e8295050209ac4418d8b12d90a5633887b91b16125a04ec2ef00d606c43388645013a1f046c5880a830b04342d1844481e3005c1f9407b802e0fcc03d80ed860e01aa069c6710d6d01ee076801707e61d9c294807b0a0e242c03580f101a6094c29c856f080e157465f82fb172a34f40c287b902122c4457782af05922c142c58b18830b0a0413588830692042458840d39216005c03d83f301da03c43b3852903d619640c282e715c6034c05780a7037637b409380231a0a0ba4063895c81a701ac0d683f30a36242c17d83ef0f72042414a846f19b60eec1db80d287df06b404b822f050209ac33988830692372408488b916221b9458b8187028209343528aff15de04d4299821b09d600a439b41858c96322c03583f3012e194c0c287b902122c5417dc51d01990a56329864b0b8a048c09b86a70ea6179c2f2866f0b3218d44844185835a0a041358673126a220c2e381211b92042445c8daf0dca04fc0a1895f0e2e258c6e8847681e301ac3b385290a0e146c20a845b08de03c429c856f05f615940d6854d0926116c237867109a606b42de897307de171c0908daf133903c628d806b082a116c23785290a0e19640788ae3025e313c0c2856f1882150c12b829502ea06fa14ac65f0cba3784063896681e3134c3d986d70ee103b600b87b5002e0fcc29485070a3601ac07880ed052a14e42b784070aba32fc20b841b874a336a14ac0ed01e2005c035807b0a36242c11781eb052a15ec66d83b31bf50a561f9848f0b8a048c20d8807052a1f7a20dc5c5176e1d5419d8c0d075903b603d80f1002e01ac1f9890b045e07ac2b280ed08290bee62781858ad60e946d640f1802e01ac1f987670a5201ec283890b01e210540c285390ade101c2ae8cbf0a3a285c5ca81e91a7a082c1dd8c2b018636020c2c017121601ec1f9806b01e2105428d8185100e1fbc3ef85c702420a5614a82478c96322a0c2c01712160fcc28d81850242171c2478755075a255c2c0841a81e3123c283851b03d603c417d8251048d03c6078880685f706c4329864b030a171c17d8755067618ec1d647bb820a10aa3dac7bb10120c1c3da47bb86020c0c3dd4413931e104c4c647718ee225ca069cb1301a62ad23dcc89b04de21ea24bc9ad04de252217dc5c705f6125a3d9c403132503b628d8a6916b603b42bd8cdb07662f14138c4ef04e1091e29c856f060e159432c8a6901da15ec5c78735074a37dc5e38b8504ba091a3c3c7ef030b06143fa477184de24c23b5c34b06921f1a078c0f10fc1123e339866f100d0fb63b8826d0ed506d61358934830b09b43ed416984da1f043ff884f1016069c2478353030a05a204ec3ad04da366c3e2407b80f6192c645809d002e242c03d83f3014e02bc177851b045e07ac20a8671036a0fb423785c50bce1d4c2b884ab0ed3100c4aa870984d6264a1f6c5070cb2134c2de82fd07660edc1d2856f116e0fb22dec79b04de1e1a269c28104d625521f6c5391615027600b809d00d50eb63f6826d1049027600b87fd002e192c485807b07e61d9c05380af04120bbc283851b03d6197c32e85650cb20da404e8c91082a14a4076857b07da15bc26985430a720bf40968257075a11940ba8023018e03fa1f6c6590ad60e941f6839b078d0276325890b07e6029c057851b07f60edc04e8c8b082902760d7867306d2159432c80ed1b3a1ca43a7809d19b615ea04ec09d0b7a1da417e407b80f6141c32587090a7215bc20384ac8e13005c03587b3002e0fcc3b3820505de025c4858659062e1ee4137826b113604242948b8b04ae0cec3de835912f605043848607023e30ec3998df08f7b242456785b5172e09745c647b98f66005c1f9876705de025c48585291716095c3de89450f72220a3dec33b062e005c1f9820505de242c32c828110f61ef41ac893702821c2408f81231be236dc23747bd850221ec084866f06760c5c0d682ef12922b3c2ce81650b6a0f8459d894108de335408b47b3802e1ecc035441b8fbe1ef43ed81a90b8e106a3d9c01707e61d9c10282ef012e242c1178529171619146f987b3100e1f143dcc6730c811ece04b82ef0c8a08240f5826d0aea1f045638109077a14740668b388c8b1f7c3f487bd0cee19060848a5f030e22e220bc4170f6617140918581852a201c3e2867314bd0a56136866f0f820a542f344178fbe)) (q (ReplayFast.packedGroup 6 0x137a3e3c1b9015a05fa0aac1550f8d1f2e26a85ba895f06f4257415782ae185c19a41638602058a39ac5cf0e691ece1c384f70f651f26021839a8f8f054401147c580162972313c62706ed1efe66083768c27055c64b460f8c1e184c26f456d8ada27623dec0c107ed024604883dc8f77030461f47b98a12174c26f47b58cfe12b23d9c53d09bd1e76266855e8f1b19f425647898a6630ca041c08301120fd23c3c0fb00451e0e00a81df053d1dfe27787f08ef706dc46f45fb89ee17ec469477186e617443314769812627aa3b3caaf03d11d662eb84668b1b16442c6866288d3174c331859108d11d2e4e0859d137d161e2c385850cc519ae3068338894b19ac24485a30c0a1d2c252473f94da29ac0d247378b9a172c26f45bd8ab216f2139c5db04e51cae2e783a50e6a06741fb4717874a0f2a371c5210dc51c162d68c848dc714942ff46d38cf618d2368c1b902f50c6e2d28c8483df0dcc18d82f103de286a0f9c005145e07cc55046c798a62e7235bc17b012e1b8235ac42308f5177e2ef84908d570c043ac456b8d5623443e7826b11b905a62b581688d571aac140826d0f911aae463826f0f951a9e22c8c4908a11a6e34d8d228907168c2418bec8d2716b431e4273825e336c61d81e704e51a1632386510be912ce33f84b28cbb13c4266853b0e5a14b2322c86d10e609b4437464189f21572184c3850611160633a866b1359129e4f189e7090e22d224bc4a7092d150e2a18580836719c40d944d3835a134a2b4c56919350ab627582ac8c4b19fc3ae45938bb61f5a0f3c51703cd12660948592861f0d6c676418989320622185c27d04da2322184c50f09bd07e60fc830b06122652185c30b061e2132310c3e3139d0c26184885e8c0f244c48c83fd12351796278855e8bc709944aa45df8da21bc22d0c26504fa257a2cdc40d01c9129e253826504fa259224bc49711b5160e41b883304da20c22c0c5110add15ee2878d6e80570974015427995ba2b0413c4565919a236413688ea83f320d4473830d11ad00ae0fc802a872b0e542c14507801a2352255c2691079129e4d282691285125e476826d119d124e24984970f3a09a43c4449784fa09943c744938f061dec136877e891f16543dd41c789de071a225cde9089511be3828cb288b712044dc444b904e379a20bc0ff084d0076007801d016d042e0858d0c838f08ec0e34355870a0e0c1e34323871200441c18021022a114216bc5050d8d0b4661d8daa859f19c441742958ce21cac63042938172221c1a987b8850f197c32e8543045a224404581a4848f0b5c0c38322817312ac140849680af0d4c405401780ae005c485845b07e601ac28380b9091e06b43b38769060e1b5c0da8247052a264c18381ad0ed20a54616424786ba19c40d687691b3a1ca43a78307048e186c0ac822f0ca60c7c0a58cf1066a072c14382990526105c1838671021a321c033857b04b50a4e18381ad1b3a1ca43a786d30ce20a0414985a1021a179416782d1190e0d5435a80b0848f194c32586590c7206045cf859908963404232846e8173116c12380b8888b048c61b8d008173005c22d806b0a0e06b41f984150aca12ac6ad8493088a129c6b4847f082e12ac329899304d602e44b18d3f08dd11161a584448927005c485845b00d6141c20a83f300ae15942558d5b13ee06d42ce8671035a194c1ab8cf10a86060408383e10925159633881ad0ca60a041378403092e367439487270e9e1c54183859d1aea166c68085e50c860a4c23785730c4234fc6e9448f85fe105222dc45b091e264a22dc48f002e01ac1f98507060e19cc13588830eb2032c22d448f9a9a141a1f7c18d096106d60da878687cb0d0c1a2889e86070d2419e87be836719cc4f04039807202ca0b2c35302c9058e0848de280f7084c170820e80af005c02b807b082a192c64c40b98b3a199c0d983031a16177c680407b80f6005c02b8247082902761638b3080f7005c035890b07e602741f78307035a025c2b2865900f6116c3dc8945021202e4247833b06b225ec0a08d8f0c0e058c0da812f0d561bfc66d8735073a0f944cc448f9216005c1f9809d07de01ac04b845b0f72042403d89450a3a03341838c0d04a2123a2bdcdcf0bc5123e58a8b03163e097469d8b4915f9116e183867308b501ee485801700f60fcc04e851d019a285c5ca806b07de1d9c14087b9021215ec32081090cde0c1c0d68659091e0a4c349846f025e36c429c8c690e6a15ba247c1ad0ca6192c31d86390b3216a41f085e30b0211ba1f7c90b002e01ec1f9851d019a01ac3da848f012e19141f788070f820424312864184a636c2312c90b002e01ec1f9809d0f6a025c247806b0c8a0fbc28e80cd00d61f0408487b5162a18940598039041e2d2456146258212021c04286d90fee0d0c58f45818a1e336a2bdc07b110915ae1498417882e2672269c1af034e1f0204ec01707e6027404b806b1a9a12ac333830708b6264a255c49704d625b220bc26b12bd05a620b87fe813b005c1f980970f6a02742ce806b091e19141f788070f8205a40d3810906a605941f088030af633546e2878687df34541f74417903609b43f143ad8a7215720b0c1b7095503c60db834b0d0902761d6880a80af03c403d8017121619640358767036202744fe8417060e015c05780a70ed2) (q (ReplayFast.packedGroup 6 0x70c539800506e20854319836104a607b4504802f031201440248a8b076a27e20acc1c314e60dc40ac8363044e2a8c3198216842b08545534227838629cc1b8815906be08bc1b1861b000a086451784eb044e282437a8a4304ba07b43578554844f28bc2758371038629cc0ac836304322a741af822f0c36067c0d0819103320dcc0ae855514221d0c66e86c114ae0ab415587f90e7d08661b885330a62290c4248a8e838708640e18a110562351c52b421f91260f944454219838628441658aa6838728bc1b8837319ba18720c4c22f000a062428f8a4281df03bc551838b0432087c50481c30dc1087e0778aa30432062452182170c6628bc01b800506e208ec1b181590d361dfa10cca2f09ca295c1578a72842f085c55341d789e215720e1c37104a6349a077c37106e6085c55380ef1a4a295a077ca2f0386025c1c586e101de290c11e803709d2067c1b881a10322066415782ab14e61cfc0bb83630ff2186c3c4876c838703bc521853309d20dec0028a09006208fc03e81d702b2348c0e1869883af03bc5218a09145e0abc539807d047e00c429984e906f6001410c81c392ea087c6a281c3051e0a3426081d7092908661b8873d0d96186c1b141d584ba3512077c0ef14e60abc51740ef86e2212454784e906f600140e183730dea2824018807f043228440778227153a057421f887d1112354c0ea8764844f0dc442486f50432064410dc19902f508665478217154e195c0cc8479153a344c54b846d08620e5210bca2f042b0dc41b982cd056e284466e8a5683eb127c65a41dd898e1572034c4310429012e02581f50a0a01a455581dc842b13bc6a941f780761e1a0f2c31d05d5076e26184cf0b7507661a2824683a708940458ddc828317442fe41318e96168c4ee40eb891e247a073c7990f2a008a067c7770eea008a050c53d07b9026609881a4809f013c46b893b04d2264a027c30b0bc62392026c025182500a6278855d099a1314296402589b2132c2ae4001800a028404c89f303ea01240278217149600045428025148214cc36a804d045e287c27580290eda1ae44ba856304360a240ec40a1809e085c52580250daa0004542837106e62a0c2b98939051224d204cc0cf004a1b541b880a10412026446240a1943e013c10b8a4b0556298a04cc025009e085c52586d506e60a24461404f804a0134000809704b1009650f8025140e013c06589f3019e02841b8884914f200045428531009a08bc00282ad01321ae42b9856315061c341dd404f809e033e00281ed143d02860028373014209940e9897081430dc44248a7900022a140128a070a620134117804f04de026450f402d805a056c04f409989d60984156404f804a281c1b8884914f201341178001150a287c156802f01421afa012c0970dea085c5388025143d01360008a85009a091411b8661140d0136067804d14c602641b9804f11dd033e0268a6301320dcc136890105f220ea04cc00506e20dcc47988fd0daa0b5411382251496135413a404d80022a140268d1b140e091404c80cf04ca03ac07388be81d70264067826d06e2013411384d506e6089400d82a7149600045428d1b140e09141158a7906fe14bc00281c31506140c62284e31202241c148873c81cf0dc40008a85009a346c5038099019e09ac11384d506e6089400d82a7149609140d08191041203843ea82890fa5033e04c8001150a013468d8a07048a00140d0819106e623f40e988bd019e15cc3e88a8304120382067c001150a013468d8a07048a243a04cc001150a013468d8a07048a23d2026c001150a290436a8237009a29c41b988ef06e223c404c82891495026632b83710c9e351c31a8360809b0dc447888f30cae193c19d8341064223ec5258d470c6d00061b88001009a32ac52086d5046623cc19e88f0809b287c0008371009a290429f822d003600941b88373053d013650f833b042a095404b8217004b0abc5254001800a29c40c48a410daa00044f9804903ea039c1178253140e009425a8a1e800329c40c486d5148200141b98001009a287c0f68231117623cc477820914c6013e17c8838809b0624002822f04a6281c50f86ef005e1b6a000ca7103121b54520800503a227a41b38a8303ee0004073822f04a6281c50f820d0dde00bc12082ef03b61ae435f86bd00a2013c02689750d3a1ab453b8219019e0a0c14280990aee06a40a08682819f033c1dc8a7a81cf29c450f8741150e0e5c1b8837319ba0792000c005150607dc53881890daa29040008a0704a6287c11888ba8003001454181f714e2062436a8a4101ce29e411a80eb0d9a25d436286b9143e00042544189849e32aa073c6ef012e001454181f706e206841b38191079e317452086d5046a23144638a1f005e12a425a86b90d7e0144027804d12ea1a7453b821d0a6a15ac06480e701320fec1f381a90282062446546db83b601441ddc3bb14ed076e52080050daa07b40ed46d5800a097452046cb8a6615522e3c8a3138212344dd451f84ba12d2124c03f049112e627c8d28896b01f40edc4b9096e12d40ed821c89731db42e386b9097225d410e40b189ce07fc0588cb10a3d171e365876c848f0bdc14485c70c0a091c3a68d74848f1b5436d82468faf0c3c0a58c4302fa00fc66447cf8b9e11822d7c10d036204da2d3c5af0b4e) (ReplayFast.packedGroup 6 0x3ec22481188463151c1b64011802208c21cfc0110b7907de00881f6872f00442d343958022183a1c8c0110f7105560088154871f004465d438d802232e21c5c0110e6d0e260088c9e870f004465e4149802205221c2c0111a09038e00880e28707004469e438180222fba1bfc01119290dee008863e86f3004434541838022060a1bac0110bfd049e0088126825b004409640238022008a1b6c01109bd0d9e08e836286830aac1d74021833200820d5c4c7068100b60d5802c803f10c400f428986760a22191c08706450c8626e832082c3053c0b0432d806e0cb20a8c1510d690c6e2e5831a86ab19e42c04341899e37520b1c1af02c50c8e2a08dba864317546f6431f8cda1d52185c3010d650ac619e83e4855b0314586426f860e1b5a135c78b055a09ac13742ad87da1e2a155c0c107e909be137879a85531e543c5826d0f4d0a3e203871684bf0a3c3be825f0f150a3e3c582650f01097e134879a848319ac1af421197da2d9415b8ba683ff07340e5835918e507160dd817a82c30a5c19c411b802216b432886e3190903ce19a83310a8e2a32073cda51786341a067c5cd0a31027e0ff856a81370d2c1a488b2805b122c3d4401181ce00b400840818a56084203fc6530c7101e63288638806b06c46b140318246347a016c25f04ee1e3a010c19b0cc5007e01b84ef0eae291a00cc2c9058e2cea008c01f003200c4016877909b60084264838300220e1c1c483230f3e046c2dd810f055a2cd45938b3313e22caa018c02d00420e0c00883890062045422a4031804200443cf811b061500b63c2802100220d7401687a5006237643cf8119061500c626d84c90e6216d2016c78506ba1ebc1ab87910c0a039c19d81b7005a1664623847f051e1e8a016c78501ce0d743d78383071200b41778b41006900b626d802107060e1c01682c305562ee46058bfd054a354418f83250dda05845cb402d89b600841c1838700622f141528d51063e0c943768975005900c66288b9c805b2f245568b8e8033007c00c838317b20e245f3802d00622fac21b8035889e1e7a018c4db099200c43d785b50e621e9414782b117d100b626d84c9005a2fac01883230b7500c61c48be7070e2f7c5f482ad173100b60108011059a045458f401980321de41a480e68033007c0678019070600441c3803500622fcc13881eb055e0b1c5d6802d165500d60678019070600441c48bf704e207ac15782c7176200b45994031803e0a3c5cc80cf00320e0c0088bf904e207ac15782c717662cd4016c70b00f21f1c3c2401f8f0a007c0188b6307122ddc1c38b6d07062da40108011006a2b6403f802d0d321a7c37e86f7072212dc1548b78805b00b404f8a3915e900d60408b45003e00c45b1838716da0e0c5b484db099209445be84e90a620e4438f86f10c36187c06c8b7f0aa216d46b585f106822d6a018c38316d200840088031006a2b6457a811502d6335c5bc83550f45007e1c18b69004200441b68081168a007c26b809b049a08a204dc38716da2b6403f838316d203cc1c786f70d3e026c0408b4504820e1c5b6838316d2033c1e181c5049e1e120e2cb7d1ad61432079c38307120dea040c38516d60e245bb838716da0e0c5b484db00420de40e280810a6e0d9c3678aad063e0a945a7832116c60dd4079837b98be2de2079c0f3071e1bb437e868f092a0f441cf838086eb0e0c5b4802100220db6018803515b20e8457a4367870e2db429b808107122ddc36183d308da2de21aac38707122db42368b7686830dd4073416192ea2ab2067c7ab06aa033c0b0432d89de1db2140cb7f09da1ce20b0c7a5081a1dbc14080e6819f1eac1c283830792124c295851b06aa0fec0108019003e004433a87ad065a0584394874f0bce039c18680ce82c319d40b0432d8b7e17146d487a082c30584073430b87060e2417ccc7917fa2cec21c8c1e82b317dc328863681cf008400c801f0022039a077c15901dd0b560d88d68856311fc3d142ad870e0e244fa429f832a06340be4291983a2fe421b8c22851f053466b428d85922d3a144c289059203ba144c28915f20acc576428985620b2c5aa428587d6377a141cbf51832110c596427f835612041b6427b8a8e0cb411642758a7214ec331426789861aea130c4ef0719092e1d585db19a5091e2c485ba848b0b0c15d8bea848335cc5b7423f8ba2336211dc5d1046f19ec2fe41e3990a0c7209dc4c503c504962e481230276049211ac1d5020a30ea119c12903d908c62d285ab09bd08ae5698854844f151c19a421d8a26173c1d74207840e32c4120421992aa1c2440a407d84ba01f210bc5a1127a09a44ce4215870a0eac5a141ff84fe07fc1338265100d07fe3f4827b128907ce1c283ab0252119421084de80fb00c403e809b0d321a7c4ba86f7043a12dc1c841ed8b9e11920eac5db18e9070e1d284090f79062630a833882b30adc16482cd160d03be07782b5058e2ea2077cb25055e2c3a028c4c50f9501260ff8404805f00140e18a7300922a8c10c8a2f09d600bc50486f5148608f40288aa103e609742b9871080a301245518a2f038629cc0178a090dea290c0778001000a0ef454a823d09d607b412e85750e3900be0248aa3145e092c0178159000a0dc40f682ad0d721afc4ba869d03aa290c4248d2d151d012651780ef0002))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc24c406f80de324a18cc1270631163e33785e68a270ce430885128b1b09d42af43a5807e0e92285c50b0eb1161e30883388a9719442a54581871617d21c7c0a3071d152e2a5850c8aef049c18b45758c2e2aea2b5c2750c3114d601785348ac7116c6734165821205922aacc8103d10b5642682d5132903860c881a101c1154626184388a930a5c1c044a78952129a2a3c4a912a50de606383788a8b194419482ec8a830dec21c421d843a321227fc37b09fd14f606e80d5034914de20684ae8a6b143411c45338cf61082283c507019914be25e823c8a5b14ec308836c83eb07d42eb836c89271a5c2498c8916fd14962218aea8a3f1d8419c85138c2a0db2286c5d90baa0db2282c53f06d904e608681388a0718b4318823889df06440d080e889db022c06344eb871617da112c51906e9021e04380f3044913a663f83c889cb074400281a5024e10e2271c67b0c6d058e33c816289bf065c0c7817c89bb127457944db89e217cc636429d853a0db2166c2cd17c91366317845a89af0fe4207426384c62afa264c2db1a650e0e6208382858b0b145b344c186f607a225fc0f90045091e27d8447048d12ee25d810d021e1ec225dc7b702121f0a25bc1b9029605ea23bc15508ed128604a8022893f0e54239449d85820b145ba41a3872e068a166c2cd1639126e1668bea892b0e5423c44938d2e0b3415a8bb889230f8c67c446f88de32b215cc1b9072503be07782b915e1121e1c882fc8903043418086790692372a02fc05f00b6069223fc1050b2a256a1edc03b067d0f661ed83d90a8a11da02ec1a5071a0cfa00fc01f00b909d600f82748133007c04c41d3803e074a20bc01f082d11a600f846888e3007c69c4461803e163222dc01f0b0d10e600f8766886f007c32e4421803e1dc21f1c01f16110f7e00f858e87af007c6754393803e33ca07fc01f01fd0dee00f8c5486ef007c1bd4369803e1cb219fc01f186909fe00f8c2e8473007c33141a5803e06920d4c1a9067e1efc63b41a3871617e20cdc01f02d630d20a1c14304fd064e263852c828b01ac0868168801300243b1401f803e2a7a06cc03b14b501a601d8114803f12742308069072601a400f80d903361f1c0354069893a128432a80d90c9a051431d8a010c72064c0cd81a3086e283c3eb806902fa28f426441a388c203640a286550c9a18e42cc863b093a1284500849b0326066c25f81a3047205f421c842108b60a541f141a3893e127425089c3135e27341fe83de828b0364230801f0326066c24e84a1095227243e3817d020e12dc0d88123028a04dc35286e50e5200dc67a8ca9136a0ffc40c40d988c2007c0d18193093a128419d847106ba00dc4e481b70cf203644d7836906ee1b9c2b884b70246328463d8d8700ce0fec1eb4369803e11c41ae8145893a118401b8301096d036600f847106ba127424d8bcf003e11c41ab835d08c211fc4c08145094226d424e8037139203641fe867906d202ec3a484b688e3118424e837d08e2120423ec8ab04da21f2238c9cd04da2542230c49b08c22642236c1af10b5118624d843f93a609b44a943df8b3216b414a89ce87af03a4408437d86fa22521c9ca25105104ae0958995060e213211cca7f152211b454c40d992b211fc4a840698326066c6688a4f02f500de4c7847f132d007e23881070936124c00f849d0902121a00fc471020e126c24e801f179e00dc2308355096e2724091849d094201a44da899707fa3682034c1b108fe0d44530898e806f126c24a8918803f186c13b8471093e1274250847d085e12ec00f82390b5a28c45408a99006e13bc1c986f30dba12442368a9114160f7c1eb8aa501b2291200fc47104ee11f425d8111085e186c32a864d093a128431a8639140210fc0bb835b142a0a9400f8a2d143228843878a26803f01a415b8a9b1512007c5494069940629545288a4d00d211b42ef44bb8222195432687010c6a18e45548a31087e0d6c1528a5288fb11c426084710976041c32a864d093e127431c833b09ae11f424344d7937a26dc42b898b0cea048c0d88a60899328c45408a591532007c54844c1941a2a6424e84a10e022a044f884311522245450583df0d222b5a25dc1070936124e48c89d31322126c42d81af093e27140918677068e298201ac123006911c60c9819b092605ec238827790ee22ac13b8894852b06c4183829488e3127425d848108e2284a25dca130336064c249817b093622a4084885a895312d4457847f114d124e50984a9092512de430847f10b112d6240848d13a112a65158a59056a28c224ac2771321124e249849d0942315a249ca99093a11b4243c9cd122e09dc4c7447182122162230c91708fe247222dc3fd115612044e64437893a10dc224c4490916116a224c8a708fa228a21fc4d5098e157a21cc49b093a12844d789b10902228205ac009016910de24d88a9093629244dd442198b62292202c75f059a12ea1f6c1b1021212346728ce287cb1124527423d847a04a423143dd83aa0c5a1e9c487077501860cc81910d6d0176030805c87a31494290836c8453024c2a48228878734c41ee85450c750ae65b382b91695031606280228777050c23885e10c5108f62308cdb0ba60a8a06cc23d09d61bc406c86cb0c3604ea197c32f06c50eae0908034874b02146e643a18086) (ReplayFast.packedGroup 6 0x97c10781c90b020c5a12fc31504be1602210c2550c6618c431685590ab61084356820f03921abe00b85348d5b18cc3168631063a10866ae84208d4f1a541e4469b868e339a2f3c371043d0abe5cf82af0c922192158c40709d1087e10f8893056107560ea85e701dd085610a8c7e8667044c088838d066516462c88238818b030c062469584ea15ec11c4343912a0d0c4bb45e780120eba201c26117e90c0e2f386fb08060c0c3fe4501813a28ec219447384c21404239407f8c9601fa280c2610a0101e6324807888d3109462584691b211a3e1bd839e84e304c4138443388661a52346c00b1a4116461bd856e894300041308a1c86670ea41f583e709410a36146833317d1139e154855b06ea18e2239cb5f17420adc5ee42258552156c112443d824e0bb2112c6390ca6089208ec60b19060474239812702aa0ab44f642cd96ca09845ed42918522139c21e82cc89cf139c5fe448f8d1e0d2c19e898686672fac21e8bd8866327fc2478333066216446b0464d933621fc4ef461d879a0f241d3840e855f06046218a3a84e32dfc1388bfc84230abc1084437886e075a292c4bd01dd10ce3468720855f19345c082af17750ace219828d8a4a0acc146452597720abc5bf443397d62e9415b8b628203040415142cd88662fda04ec09d059911ee25e82f8813b02745ba82cb15e50e561ca847a88e303e423844438a4a032c55c844315a114962928ad480af1dac02b87c08bff17fc46b45b1833a025200fc11102d6007c011450b8b5216c41b64389815e029c1c443918a160db41c8861c8353228c42b89bf131625fc08481a885e3161c126833485931a6c5cd4245848a0b22175c2f10a1a0baa34fc05f03f91a760bb85068d372f3415b8b588d330e1420482aa848b09145b182bf16fd0b265ad8bc105922f5a34bc0fd0549014e0e7805286170e141f8409b81360c2a218cb27166610c459a468f92f20d144d4409d85920272166c2cd16c10d361a6885a8c3309d40eb450f821e0434414432785ba0c9c0d242018c8a143c100450185920abc5d542898ab21402077c28901dd160e443899706a622522a5c62f0c5614d2255c28b0d0209d20bac1cf0b9e1f3c11b824682df05d40b781a484cb19642a541f98b0607e4421826510a503f607e8618828319fc0a0434f863a0c4c33f827d8ba217d20fcc27d0955014e0fc80528203040407e834f054119ae24a86a68a231444100445b8cd62dba200cc4108b50ffe1ff84008d1304ec14543ff8d1220541ff89b28d1b0acc1648b4c80a30144145468b8b5a073a341c29b004519be07d80688cd709c45fa466386e6174413a43478bde0d1a261c5610cf6130c2fa442396ba108a330c2750ab9197633d86388cab0ee426b464586360e7a280c55b0401056e573815b166909a6280826904fa19122b2c27b0471085e10b85648803204c4d8840113a50e5e1cb88aa82af1da40ab88488a03140444d454f8d02153a0c9c4cf0325139e2188c1e8007139c00145e1934a17844f342018cf608022ddc2550a7e075a2d2c94d137a09b44c5458d91ca1f3420188e28a031914132888284d31914134887a89ab22ac4c989d31b36276a261c4f70c5e16321e9c4c30f39081e5e98bc70a02081a0eec4d503b90e5e4ed899307a62732197c42f0b490086010832e868f17ac13a8396860f0d1c2dd4139860e04e20f7c1eb03dd06ae26a81aa89b7081426d465180ea01c403b826b00450dee0e8837a8497092c66d44a5868a129221bc539086d0e1e0e6838681c70aa407140c7818e069214ec023029f053c14e444197f22ff42208b26893b1274684464d85920acc5a84499932e123444a42e785d20b9c09341fb83f62b32172c49903920b9231fc453073518de12c832504b5081e5e58bd315be081c5ad430b933e0d4c44b41b383660c2a314c6eb017a227216ac57d05a905962258851135222644d18165134d08c6118823887130b9c1c4462786b2187e39984508c3b1184232433791c631ec46b429d85520a7419b46198202069230bc9950b3a265a30ac4a90ef5183e00d815314c917fe1a588e88bef31ec1fd8d4e8bcf179c1a4834312f1179e44c833d111d178e0d7834b0bc10d364eb88a9069a26ea2f0c66d0c4d06a633981a88bbf34ec58f8b63056a2e922ebc66d146a1c1a1ddc869105a218c41583ba853b088c14e833485630ac44be404998422de46008049159512262448996845b06c4426408f811e08b2245c4a30915175607f837e8917171c244848b115d174e13d825885af2f141388b5a84bb097416b41f583ea08e22ddc5bb10ea24422e5c02f040117261c587048b7b0e2c642420187161604315823883fb028c054802281a706c4069414d840207f455e4021829a008215cc36505720d822b5c39d0ad1052e1ce8d0680430664010814b0ad516ee1a5834910f10906120836486f700141bd45b585320c4a2d3c2a902fe060401d838c812b065404a81268b4b10a417c448586e6049c01181a502020bb20a8c02313da0542048c155012111a600d89ec88c7048434644498892272c4dd84851151108e234875906d904a6094846285ab0b544cb4351884604721a7c37103490d1e1a3834f06a2227a2d1c1110b430e046aa44dd909a2654683898c893b137424e82c31661126628682e888c7107423141f39a86)) (q (ReplayFast.packedGroup 6 0x34e20a83f30afe034c03541a9881e0edc295835d04aa1bac424808b04d1023e04f80210a560084278855904d6023c1ac820502cb148c1cf8317018f143414c8d931899023e04f802104d61564278852b0a460dd404786310d5e09ca04ec017005e140a047c26b0042148c1cf8559011e0bec04e850b035603ba04ec273011e0bec13580210a5615642788215094e03ba047c27304d60084291808f0ab2142c0b2408f84aa06fc1358523073e14ac102855909e20bbc08b8045040202741818849011e125422481a90a1e2c8204ec11704d6031c04e84490b120472100c2550a56103c1db8201033a212413442739a3a0082100c255081e0edc42486eb050e079e04583f8838b16340f38278818f2cbc06384ba82cb113c39982b2825f356421c40c795ca032c5644025989a1baa010c02102ca009409780c7035f077428888d306e21cc41b140c7804209cc01080c7041e0d3a063c021069e04bc127825302ca0094010854d079232041008d33099208cc1478c3b07e60a141ab80c7008a0e340e240c7837601ac0e8800506760bbc0b68c8b018e191c3468d3f017216740d7893b0e761ff20d7c1af0bae261430287dc850b104417783630aea04e61cb8d4d1a9102e605c8818825f04e40978165004a083c688851082730a14097820e81a301ac0b483f30afe05142e2812308ba1c6c38186a90e9a04e409b8d1f1aea0344405429383761cc41578c8a80af0a4c02b412f856200841398165025e09540e88005004a00841e683c90402320420384c905c206ec05380af06f10b8612a828d880203ba097c28504a20594010822f03d614fc1e683c90402320420684071a66132409784ed051a0b840dd817f0726023a170c4730b062d8a158c1d1000a05940128510850b0d3c0104273881a0f32100c2b1079905960b280210cfa1d741e4826b0ab2156c1004165804215642ad820f03920f341e4857b02c9085600b854a83eb0a440b4416587920f3433e82b11a6a345c0fa409b8b920c72010c1650042094404d80e507f6038429f81cb05de0f242bd81e704f2085419b82790bfd0856144831c82f335642d0817882cb0b6c10a86810136008412880e5081214fc2ae8273041e0fec07081cb0a9a0bbc1e48c81092e34cc61d8cd508be104420e86950c0220341108023008a16842c1816484e7008412782510136085429f828b041e35641e484c90f8e045c0774269802e0fe210ac021041e072c12f80210136083c12880e50812156c29f81cb04d20f2410a8d3284d3008404d825101ca10242ad8d5901c2093c170855b041e0f2468b84c9066a1bac34680ee8137026c32c864b0ca6197c1f34233841e0c44699409b813e008410781d1000a026c12783c9099234cc18886810ac60aca04dc3cd081e0f2430e83e903f200840e5839f049e34d426c84c9056500ae0ee826709ee1ecc1d683f88043008401580ad013607e6107809e8137008401581f904ce02b405780a7055207440028511079a0f24640840f07d60e3427284c9013507e6010802b015a0aa430e8645050a02bc05382a9079202b41e6840f07520e341f4861d073e0fac69a84c909ca136404dc171092500ae010825304e608cc10782a9079a0c4c1b98511080200ac22c809a8057083c04f826903f20324084802a8467008413982328a230774133869b00a108ce0e8800503ba094c15483cd0792320420082330a3a256c288423383a2001420480dd01aa0dfc63f80ff04661342288c1dd04ce079c0f4831119ce03ba200c0cd05f603d407b853c86631abc18b42e18c5e10042dc427384e6008212fc1d1000a15642ad825e84e715642ad82a9079209cc1078201863a0c4c1b9820084e70f241e685590ab60aa46408d351a2e145c2bd8d3309920e7c2a5850d0b2e09cc06e80d50ba909ce17d849284bf1444322402b96022c6c5918ab700562bea10bc64d18f6262a063c05f05c2031a04dc09b043e0cc417c41db873e0dd42cb405d882a01ac01a857e8043097c12a802100ba0d5c10b827303b612ae6ac86d083b712ac0ed809f041e0c442aa44ab8926129e39983bb85f205a2139c25f04aa008402e821706ae05cc0b683bb01c21f641f18d2b05b60c4c139849784ce17a21ddc3bb03b6027c10783150897074400243bb9a1e099c199c09f062b083c1888438842f0c740f5822f05e609c202ec05d0042045c10b82db841e0c4418a4217842e125c0fc810b04d1017602e8285841e0c7202ec02104be0c5c2d9811705b6124a010c021009e083c0e8800504be009402e8267068e116202ec021009e083c12f831703a2001417184ab08b10086027820f03a2001412a825f00420c4402e817302da0cca02ec04f0042097c0048311041e099c0f4402184aa013c10781d1000a097c01282ef062e2d2403d82e3004205cc088811302da06941c0805d0799008612a833b0a9a0d8c2ba80211ab203942c3833907f6234c300844f08220596225828502ca12a43a88996850b112c30a83bb050a178c42085e0850b151c13684a680430d8c3408025037e09d41e683c907ce15ec3088021034a01741e682850791168608881130b411086171866087cf1a9c1e6433384ce10e218acd33079102563468119024e03e4176405d86e6103c1e483e707d60ea404a805d066606fa12fc2550c6218cc2ac855b0842) (q (ReplayFast.packedGroup 6 0x156c18d85c90b02097c1e286450c56033c32f8385081e0bfc0508117031a108c2348169028a10c2048c017009d00860278017004101662ac855b0c5a06a2010c1510036001c045826b00b219f4027820300420c5a046c07100ea022c13580590ab2156c1f883f702ca02440c7808d018a147469885b703ee05f20b2c20304aa049c30682210ca2053c28c85d9062d054600d80070ab2156c027808b078a0fec03382ef0406030e20a83f300d6020c33886c9049606d200dc007003619ec2ac855b01160c6c13583090b95022e03b804e80b315642ad862d0c6206a200dc007003619f41dc84ac8037001c02785590ab601dc135801b0c5a18c4198401b809e04c400d8017000e013c03b82030ab2156c03382ef00b206fc1ff808387e601ac20a8cff0afd0166003807704d601d410185590ab60e9c041839f06ea1944059814f0115006e003804f00ee01d409881eb00b2005c135855b045e006c1ff845a803709541d3837500360fd406180c5029e1baa098c3b9000d028633d84b080af10fc4c8404787e6167405c4037889e002c216402982d211ec24940218ab2156c286854b0449001e0038057004202b42cd4021808e008427881d7075a14ec01b8007008e015c13580a1035e0d5c129802103ae14ec2788d29191e07740dd8029040a04c4670844f054a0f74216413184d606bc0eb853b09e234a464781dd19ee322c1db8649172610940fa40d385be124a050c021008e075c29d84f1075a00dc02b8021008e075c29d853f000e13c46948c8f03ba04ec12a80af014e09ac0508c8b19ee002c32483b7089e0bf421640a187e605a40508d7900d50286632829080af015c00382a9037a011c01084f10eba189420682671a520eb426d802900e60aac074806f078e0e041d78235062d015e010804700ae17c409d81d680af011c050825305f6015c22c816880af015c66640a18142008402384f11a5204c422c816901a61102098c2ef06c630a408b844f082204e207ec0fd02d1039e03583f301ce15fa07ec06b1af20fca069c4431a91028601080470b75023e04a8316808f001c33e875d008e027a03ec1910961011e010852305520e7c2958205000e19f4023858b0b0a01f418b4047808e008412984f10a460aa41ba80070cfa18e2023c0070b3600842958007008e0c5a03ec3ef05d9011e135867d095a19f42ac84f10a460dd429a8407070500de0178368800f001c0108047004213c4003803700fa34a40ee825305521a640eb8267015a08142958681062e04ec1b9827505be023c0ea83c6811f0dcc146407d8042001c0eb807d0be614ac331831280fb01f401b82530042001c0eb80af014e0bbc340831702760dcc30c85db05be0aa404783c7073a0344077801f82e2007a047c51b07f6034a03ec037000e008403e85f30bda14ac18983730c3101f618b83730d02094c154861905f6144416f80ee809b09ac278851b03ba34a418583ff01a500de0108037000e011e1898373086d00de0038021008e00dc2f885fa806f0084003803701c201342f985ed0c31013601b80e50042001c1db804d008e093c10280c903d608bc050831705a601f421785a10066023a03ec0c902622e5c5758b8d00fa2ff2050c0070d0200dc07080210c3201341338d59008e093c278831706c60b7c2894037804214ac023824f0042001c05084f11a52099c340826b06760bbc18b83730c3216fc16f8493082a0fcc05c806b02da125416a831f006d02860eb853b03ba1a041b183710c320c5c16f85db02c215d42168291089e05a2023c021000e16ea00dc2a91092024c14e401396ae2272003c04f000e00841ac81ff040a0592003c013000e0d7405686288017070422c40078042148c005825305520e7c10280130a561564278801b1b7e001c285844f00f216544324007878e13bc665825305520e7c1ba80ab014a07ac0648559045e0284003856f08f21364224807903e60ebc0238015084e0a4407e8bf8814336fc66582a9014a0ab41bf83510142005c155401b8042148c005825305520e7c2788375040a004c05580a503d6156420480dd01aa0edc2b784870036142c22c84e70c9e0cfa07ec26105022af200dc007045e006c0138195033e11e426c841708920a445fc826116f1006e12982a901560294064822f06fe0544224801b000a000451981f113f5006e26c80ff01fa01e42cb400b8042148c00982ef01c203941fd840900160cec3198631055215642b7839f08c2113c14882168017008400980e5076e10243ec80e10a4614ac10281eb019208bc154839f0dd60e0c005801b09b201e42338317022a0b4c1768033065e023a0d4c535062d023e0478261170e2fc40258ac4811f2cfc5b5804b1579004e2ac802104d6023c1ae80130c1a33c41878251035206ac2da83d083570c3c3a28747032614240c08b9f03ca0c120d4c013011e09ac010820506ba05962ac84f10a560592009c013013d049e12a86eb1092079a009c08f002602bc053802109e215641358523073e06a42958205078e022e13583170a1a049c17687330536162c2db802301420ea41ff844f180d004e01084f10ab2023c1358523073e06a4295820506ba095442483c70dd6004c04581ab075e06fe12583168357005c1fa41a98a560814135840f0352029c05783170a1a049c17682ad0d05) (ReplayFast.packedGroup 6 0x194001805d018612e4006845300420d5c39986a2804310441778363185204e2006c1dd097213e41cd800d01720d8c0688c29089210ac01040c389f200a41da83b30466071205cc357054a1a8a02ec4b909f20efc1de83ad04ce343c02e409d800e13e404e855d0a7e000c12a8cd108a600cc001809f0622149204ec0330ab219ec31c84e7099e09ac1e8868480cb001c27c803304d615641c580651909020e1888ddb041d0196295809e80bb006c0cb818f066501361df83bd041d012e062838507e900ce18e8083040a09ac00384f9013a157429f81dd077a0ecc1e0800305de01ac1f980c3073200cc129804b062e03bc16e80650549012e28e812900b900ce003800301060f041de809d040a01ac05c83f30cce0ecc28d82ef00660c5c02382d319b601342bf80e719ee171409184d3156223040258b8c818735e40b4409d8106148c1358559000e000c27c80c3062e143404e8dd701dd030e00180fc8107020c18e4065995e30c40c5819702a60b7c032848481271dcc011408d8b8a048c5e8845c81070c5c04181eb000e13e411782ef041e019c1df83b519b602342ae853f012502ce12a80b30a3a1dcc152409381720fcc03580470afe199c60c8445172e2e346028c270af206b412e408d800e020c10783bf0f1a156400383b5077e019c27c82ef002e030c04683fe80430084607843b165d020e00180599692124a010cb31182210d460d4003813e001c02184f90736000c1d9852b0a460f9410283bd041209ac177831718760084127805903ae0174034ca5b01050166318835d073e016408a8a5b083d00861f28c3b07660ef401081d70a7e095417d805d99ee0132010c04309f20f9461d810704d6156403f878d073e139c063811d0cca017469883f100410176093802187fe017200dc3b109ad000e00d824f04a60cec00383e5008613e41cd810704d608bc2a682ef00d2157413381dd0006083c03383bf076a04c43da87cf00520082001c10703a2080c00280030622024c1828082812705b40b98314810704541b180f70311000e10181eb05de0c5c61d857f00d602e41f98047024617143338b7f15a22bac6cf8c270196069c00140698ab218c42e4801700b1006e00384f90036157429f853b03ba010c0348a5b19e228ea034c00709f2006c2ae8043073614fc00f83e5020e30c4034808303ba13e410783bf0f6a00a42804083876a083a034c0b900d60bbc18b83f3008e30ec333857f0b8a0f8418f8beb035a0d143fb401f83a2001412a82fb02220dda00dc26b000e010c27c839b0ab2172403f83e5020e0bbc18b8c3b00d2006c52d80f905fe105403583f30afe19c40d88123006a04dc1fd83ff0d420314381814b07ed006e1b9807904d60bb400d8195031a067400f817f067d01a618b8b4903c200ee03c81da803701fc03c851903b5001e003801b0412013a015c50304cd00a613581dd1a520c2c1ff4021882a0d5402e401b803600a40038083003607740458021078a00ac01d824f00d20d5c049804f06220a842494069809e0774045826b06220d8c1b885110d0a036430784bd0ca2040c19c403b809e006c01080070116020c1e28069012600ac188803a81270774133826b0f661ba41a387310342135a034c04f0056001c041801b03ba099c045826b045e07ac18880690dd20d1c21785e7094101a6045803b81de12f406c402b80420f14003808300360774133808b04d6013c18883050126093c0348731081e00ec3748347034200aa01dc007011600841e2801b04d6099c041804f03ba0c441828093049e01a4398840f02e600ec038838d0676041c1fd80670a9a0bbc68780cf0222194406283f9034a0f5408f80b9082a01ac0d88d03026a1a943728cf5131d033e17780ce80d301a41b180f70a3e0ce427b86848127006c0ee8083000e013c188830500e2022c135812501260954053865103ee044402881f48127001c027801b0042020c0ee8311060a04941e28251012504960f5808b045e0bec08b806904aa10bc07b853f05161a1419a821f0249025616f83290471020e010801b03ba001c045822f009e07ac0418ce7062e336c06c80950852124a04ac42f0129036622a83ba8107006c0ee8ce7020e001c027807100420f1400d808b04d6019c2a6808303ee19bc0538145012701c404580930b4e2d5c0dd84d68107001c027808b01060bec0538651001607d2049c25501b2024c07c86508107001c01083c507f6006c0ee808302a103660ab82548107013c101808b00ce0bbc11e80d914760d5c149808282a3041c003808b0036019c2a682b3028b0cec098c2ef008e0fcc03583a3017104965ec826116c503462e38b70819f10540b4806b0172118c0da409182aa0e52010c021003600a629c828b1aba0242010c0070116013c01081eb0262006c117802909ee09ac28880511a5206440d08001085e12cc1fa826107fe28a2014c04f00420c4406784590051033e010800702620e7411780cf0f6a013c18881eb00ce0bbc217806b036a10540d880a1024a0ffc395857e819f001c02780751a3207d2010c01b0d120082050c40316dd00861ce8021085e013c0f5801b045e025200fc26b05f6029c00f4095808e2ff41308b7e8043001c02780750406006c07e831704d60bbc04a85db01a1006e003808b04d6008433d801b0ab2)))) (q (q (ReplayFast.packedGroup 6 0x14ac18b80f9040a093405683630d0204a46658dbf0a8a0252094c31701aa037407fc327092503e601581bd081a01bc6df8ccb0a56081466380ce812b025419c4027805602ac27a839b004e0d64249873308a5009e0158205077a36fc1d980270a56332c067c24d015a0c5c1b18545067205840e6837e818306f4060840b01d1032e17c845701b100ae249802b041e13241e540a185060282041c4f9000d00ae015801880f7156427c82a90b79016613689588057242c02c8253041e35643ec8015062210243688062802b072400384f9049e00ac00a83e3062e3574144855d03ba0d8c4ad81888057376c0f4851500550196097820e80c7072400384f9049e0c5c5a481e105c6144c1b186310c5a15642c84059881a006419d808301ba035410781c90812016403280630a2e0ebc1c78365043a083c1fd8b49019d019602c808301ba0f240208d6d0a7a01ec18b868500f6083c18a8541099a133c33d8a8d115a352a02cc4090106037406a820f039202ac052805900c6145c1d780cb025a03fc0f684d080b3020c107805906221774056822f06760fec1778065027203e4229847f092503e609480f882730d64343849280b30164107408381060062024c07d0091020e249890b041e2d24255863706c61e0c53e867b01060f7a067c2630272359c2b980ce828321243b483590a9d04ee03e8be8812b005c04a413580ae31ec1be8135112a042442640d984c60362026c63107a6013209cc83b125624b466f890e826b31ec44a899310d6213207cc84f0afa03e200fc607003d049613186070d45047e0038c1282372dec11381d2821f02f42e940fd877a1f242a8820e81f322040878d7b10fe266a075c0eb189d036647b8922819f10145de8b83056a2cf2065c1c900c6008a063c2a906ea1972062c5430471030e08d84e2816733ec1b34093829a07ea034c267097201a2042cbb318460adc5bc40758446095a038c58301f222a44ea89910366216a034c49f00f9014666d852e809b27bc2af804b0a25011e10284e8807b262c244899080530f6423a402191fe249449381d91209007e4868c7b1241000e1358011013e000c31985590ab618c400f80210a5613aa010c0110006007c31686310ab60d642ac8633013e008409a802904d60fcc00b82f70a6a06d2014c4ad04d600a41ff801719de14d41fb8085032e063c0d083c10a82082a014ca67093a0b2400b8470804308bc008809f03d6000c00f809d05ad000e008809f0042000c677804d008e14ac0e787b509f2094c38080291afe081a001c26b00220084001825300a21c040c88371007a0d8a026c021013e04d402681d1000a01461358511000500860388093008e0a2c27b809f002214ac003820d042601d4694826703d6094c127822f04d615540a080cf00a201a422d83ff00421142038c093008e0a2c27b809f002214ac003820d042601d40388d2904ce094c127826b016607a4034c0cf00d20d5c51e40b38022093c129809f008e14ac0038267012613dc694820d04260eb4028807504d615540a080cf081e19546c280c48127027c0238007023d011e0498689008d024e00386410276000a024c0cb009100f610d8510803f18cc0014011818e007c2ac84f704d600f404980110716148411b4093807a007c2ac80c709ee09ac04f8093042a18bc31584f7010a039c29183c10b52082c6d1839a812709ac063801f013e156427b8215007a027c0f5822f02490216109820d00e20dec0f4403d818e007c27b826b000e02142f885ad04be0e6c01e81f8810b007c063855909ee09ac18e805d842a0c5a01cc6510415007e01c809f00ba031c09c852b041a02140f084f703ba014407e801e810b14ac1098071018500e6063805100ba027c01c813504d6031c27b839903ba099c2ae86890f6a03f42958213041a019c03883b503d200a40ba86630cca02cc0428093186102ce58e8b6105822efa042c48f00d615fc6ab82bd165900e60638051013e017406384f704d60774133868901fa14ac12a8213041a01d42aa85d10072029c06c861f05cd00e634484f70aba198c0ee826701fa0954694826b007214740598085189e19aa067c5d1019d04e634480c6826f334412a4135877a0efc109405d818e09ac003805d00a104c611983ca80bb091c25c84f7089a099c2ae86890a22127c2f585ef033206441b8805d02fa087c53a807d80fa12a4454412989160d344c840cb9596032c5734127871617f429081a281270a5c0494125908e0b5a08fc52b039d04762d4862b0c5e1a3a05ac491016903b60cc80ec80fb12d403e41138c220bc2081c1cd097d03f60e5850481f304ac16a40ef86a60fb2076c18b0335022604483c281cf13c4291836c808f027402340d98a5a33c2068c1130222008a067c5b105d1031e0678132808f011c5eb40b18162031c06882c515e1034615f82bd15f1033e0018244818f0b0415d82c31649030e13381e9041902e6151814f054102c65eb8bc105962c5204ec0ed07e500ce0918db2803300cc00c8da715e901f66e089d680cb2bd459b8ab901622ca202ec07d04e9012e1b982df04e900ce58f849b16c500862ca81050095000e04e824f0066001c03280030cfe1ed42588731077e0ef4320818b03220d8c0ee8685069e198c0c484ff041d003629583b50465000e0038033013a) (ReplayFast.packedGroup 6 0x124a00ec317012a0072015c561005604cc0dc84f909ee131c020806102f612dc0cb86970925010601581330996010401581330372032427b84f102fe18c4000803f008609f418e8077003d010e18b8313190a173c006806d01ae026201fc13309e2022c01f400189f213dc27883731a1e32ac0f78847062e0002015c13309ee13c4265856101b602a4051803f00560e941248079190a010c32786570c71010e06d800d063214f2015c4f10266036c01f84f909ee0184015813c808335640a4804e807f084c09e401d8302007413b403b82420bd42d74029993a013a010c95512a60ff44a54019803211b44c84019836e08b2000c001140a286c0e38a3e802b01644ed400d802a039400c801f005200540108311001a06e4056816b0ac20f4c06384390a4e083a006c03f0f8a02dc003852b001a0f2a010c0e504a61a7200ac019003e00a402080150552008402181b9062200ec1e980648087007c00c80090052010400a82a9004200ec1e9831103d2083a01dc0070106095429f807b0ab9008606a80dd080205ac13f869f041d005600c801f00520104188803b002a00841e981b900c9010629385ed0be60ef413a80070abd005600f83111ab21f6400a820e8053007c2958028807705dc2004029803e04c401d8041004a00a201dc01f05b600a400c80410076007c02186850da6011c1cd8cc9023213146a58b7b07ad011e15480430b45010601481b9003200fc06a80ed014609fc154802300be083a01dc029015a356400c81b918261f64020801f062203f416d40298032007c014862500760aa408b80c30d0a0c1c0248409089e10bc0f58263041e0b34023841900f9012615480090742010c52d847700fa084201dc01f00520d941af867b0c1a18d2014c0190802096c010c021003e006420082db08120cec6ac87c507f60bbc1d080290269008600f8019080235640de867f0bea173418a401f803e008407283bd0076001c485403b9216008400f803b0fb2356400c80e5077a07ac117825b023e0d7402082708077242c010801f01ca0ef4177811f0076096c19d825901ca0fec6ac85290a4610242ab8495026900ee00f859a8043007c01080e4804b06e46ac817e8043242c00f80191ab200840038a4f0086102401d87c70f8a296c0418d5904aa14fc012855c80771f646ac8019041e072402080628043007c12d801f003200ec08b868d0cb60d7444e8357081a1a041078259021e36d4010403b803e304c3ec8d59003200ec020c3e3113a02f4068403b803e0964107840d067635641fd801905de1f1401d8359062e36d4171814104f611e409a403b881a1a0400c801f04b2083c60987d9007613f42048543089e011c1e4846118d2117c118403b8f8a356411783a108120ec40148048804308e417184c0803f006401f804105520134102804b199636fc00f80210a0e02d42b080a301a201e4047402189e20aa401f80ad000e296c1f28523095e00ec0348210803f01340258dbf1996081400c8041055200fc00f8507016a06e4051810303fa0344695863d010e03cc07d83d9168e14a41cd805105220082028c26505d9007e026804b040a006402085290a4600fc05680cd01f60aa40048a5b04ae055c0488dbf19960c5c176801f0c9232dc10f875b027501360208019009601440268507074a15840dc8cc71b7e083c6958b49014210ca026c051009601041548019007e02b40418007041e002452d83e5009a0f2c28b81e900761a042104051809601041548019007e014428383a50372028c6df80e9016a34ac1c0810301a203ec08d80f3005218f45a389030c7a08ac4918929090624ba028c04b0082006401f80ad019a002452d80fb0796332c10782570a2e0c5c61d832302ae0d02026c0c105a20c5a025c2a9003200fc06a80dd080203b40d280a30aed01162b68994808300640bb840102ee141c12980cd01ea03dc0048055062e010410280cf18d60bb2020c17700aa033407b8507049a010412980fb0676025c0598085182a015c31088ab02ce2732020c1bd0eb6331432389e4804f03941de8006803b00740af815a803b2c7c570815d17d1006600e8018803f095c1548075070e044c1b6401d80560074072852b0a5210341db8409077a009c0208d59062e007c2f286310da227bc0258240803f0c5c66d82ef09260cbc574833b08b2007a020c0270056007407283bd008a14ac3ec831705720d8424982a90a91009e015801d01ca0ef41db852b004e0c5c66d84930c4e0cbc2d24027805614ac00e80e5081a1a041de800704b2047c29487d9040a0c5c013854504461aba013c3170d021f641b181b91aaa0a1c05e80d30ac9007601585230a5214ac013820503d601bc23580f9003a06e4054835b0c060494399863f0195007607c8dbf199611ac18b801d06be03fc020804d06be0c94028841b065e116406c405180a20286131860680a3090c0504041803a332c020884b076601441cd84950df2114a07fc35f003a144c176865904520aac09240f9862e035406e80f902de0b7424940f9862e025607f835e80df00ac2958317004e08141b083650372180c07c812900de0aa404a812482530c5c06a80fe81f30d940dc840d1b7e1d6c037864905520bb404ac36106ca0a5c0fe4027804e02541ac80f909261ccc17c85a481f3189c24940958056)) (q (ReplayFast.packedGroup 6 0x15c435886df0016271c2e7862500ae004c455848d195a03bc3978162802700b4485804f015a06e4045860301ca1f644d983fb0ad6119a005c009000a09b4016885d13b633d437286a5069600dc180890b0246002c02b8db30e6222aa005c85d094600c426a8107015a17da004c0051326213400f80570cea002c45b89890012262c65287290e4a1a9438986ff007632cc2b48971079e0e740098997007a12940c289770822247c30984128027007c02b8009131600b442689930cea002c45b8ca50e521a9401d89710ba2013c1888989000a1c9437f8569073a242c33d8013112a00944bb83590c1a14cc00d898d0b2603ac2a189fe803700bc05d836f0e9204fc0458081199e1642004c00b1312007c45b899300ae19d4002884d009e006c44a80211aca00244b8400d805e173c2fc808b0019006e016890b009e022c3ca889d017e02f4068801a8043265c42688950b0604241b5846f028625dc1e78c29131d002e016804f0a56022c204800b0795007e312802c800b24ec016883f04c623d4312801f0602001200fc6250116255433b883f07f600846df87bb0e6a21f4019894e800b20fc4a98679009e14ac002894d021a2d0401a8959129e173c00f4005805e14ac016808b004e25642d6868b00120012013c0f112a5007e11b870506222534499810d0755006e05680070da1003e1fe8d70801708cc1094009862208fa000c0ad06ba0002003c1491ab1000612d800104a9001600683128003022c000853f000a179401389ee800b09440724001800e14fc0008251000a15740eb80830116038400f8052800300044f7400789ee27bc29f80030515001648580038ab2000c0458005000e002c1de800919a20392004c0090be216a415480e70639002e002800b001e156c2ac82a90135003e001808b001e094c00d82a9023a083a007c0030116156c2ac801d0b5a0aa402e400b800a001c001808b0ab615641cd8cd1001e002c1078073003a038420486330c5618bc09b81830189002e001800b0116024a005c005000e156c3e488e100060044438883508d6042c4714005809e002c29581eb0006022c117812b000a094c07283bd05ad0016001804f001614ac2ac808b1b8e039c008820b03a2001401c81170162005c26c403980060474004400b8016000a01bc0370cee19b44ed4037932619a44cb402d9a92353410c402b801a0c72013c4f900020f3200fc00d0425006e00d80790012022c6428027041e112c00f402780f2078a00dc0090017022c109804e801313c44858011004e094c004801b0cf61384063400985520ef4005845900120dfa00dc90b004e029405582530056094415480110ab2022c66586d9009e039c1908847003500ae154855909e2022c00383bd09de003401683d10639009e485808b004e00aa016c4cf018e064a015c90b0022022c015802d006e191c0728d59077a113c01c8595066a006a01cc2a90ab2039c0274037805a01fc154890b0ab213c42738639099e195c305808b01ca1f641de8391006d00b6015890b01160d6407283bd089e1ccc363402b921600442ac84f1011600ac318835901ca1f641de8c630016113c08a8733001e0b9409388468057242c2ac84f101160aa401684e7024e148c3ec802a805b01e4154890b0ab213c4045867b01ca1f641de844f0056148c16c8a22805713c43a282ea8037006c5e0402598fa00b200dc34306920cf44464013803600945e2801117aa004c5e9822f0c3615cc2a987430d82013c0f5832d16b50096008801306ba0094423867b02b20d7401288470056182433d80110c7500ae0088025108e16ac1ae869300260aa40c18236804b004c11d812a80470aa40bc401b86ba006c00180ad01c61f1c1df8d5880370d744c1801b09f6009401184df0056111c2db829f196e11942d680ad0b320ec41ce8c0d05fe01041fa80890cca00fc40b812b00d602342bf402586ba008c00d898309be13ec01584470b6e0a7c65b84650b5a3034056859900720fdc34882ff004900e600d84fb130600ac223835d00460a7c65b84650b5a02b42cc82ff007100961f8804080471c0400dc35d0c79004e1ae80110c7a0d74008825b06ba0aa4012852b002202bc0538cb70026006c011843d062d010e6dc8d7080730fec01f402386ba004465b8013071213cc012852b03d608bc01185a90056211c6fd4023802613cc15480250a46029c295836d0046330c088803880470d742ef801b80260d7415484f3004a148c2c5836d06ea00446068cb7015a14ac2cc82ff04ae01d46338a3d004633a418b8a370e6630ec0a3817d031e006c1fa804187fe00fe1f9841500d60a542bf40238a460e2405c401389e60d7415480250a46004460680a7015e02b429582ff040a095c009858b06da319c03a8a3d0046051c082817d031e330c00d83f507fe00fa00dc01b08a100fe04e8bbf16b20b1c58940238046077c1534013804a0d740088257040a148c6068cb7014e02bc05682ff05ce34cc0f4815700b60fe420783ff156500461ae8011015a022c009401186ba0042012c025015a027a012c35d04b60d74008808b004900ae057839a803b03840064001826613dc278803f00020dcc68783168003000401f84f709e2003418e83130ba2130a000c03f019200ac27b84c701b6037c06b804f00020f6c00e83110202) (q (ReplayFast.packedGroup 4 0x2b40dc835d0022304c003817e801304241a48db30d5631ec0c3806707f61c8c45c40058006001400a4003805a00144cb846b005a21344c9893b000a0004022804f002e098c02b812b00161d4c0048579000609bc4b840039276264c016800100ae0064131804f002e0114002812b00161d4c00485791b1a1c9437f800318c226340e189891b2a15a2001c02f1326098c0278001002e011401680051276015c095800b0ea600242b989971216000c045859900562f52004c9930012163a005c84d0ae21c640078d7113120fec0e187bd073a1372004c0191326159c42687970f26170c2e085c5131a070c45b89891b1a366402187250b3e1bfc195853119650016000861b0012015c0058005093201c2002c61b0002002c485804f005a185c09581b9015a002442689930032015c02286670116180c45b8d8d00860b3c39385730c861c54002862305e60cec011400b8012015c0168001008a242c433830d1b3611f4056834b18f60fec01440098a6e00b2002c02d009e022c00e8bd68003242c016800b000200b4002800904da217400689c7001622ac009846b00ad004e09186791b6500360058009005a0014136885d1216013c00689bd000222ac240862500ad003633d85ad0019002e0168005001209b442e830113b633d437286e70d4a) (ReplayFast.packedGroup 0 0x5000600040228867061a19cc016890b009e11ac02b800908fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20547 : (runProg 6 (evenMask 217) (s20547,get4 s20547 0) p20547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h76 h82 h87 h88 h90 h96 h100 h102 h108 h110 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4853 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z989 24),Z6050,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2040,(R (R (R Z7787 u44 44) u108 108) u110 110),Z2040,Z2040⟩,Z3124⟩,⟨⟨(R u1 Z213 1),(R Z5098 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1202 24),(R (R Z6552 u44 44) u108 108),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2352,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u65 Z449 65),(R Z5349 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1406 26),Z7071,(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u49 Z2597 49),Z3668⟩,⟨⟨(R Z722 u110 110),(R (R Z5679 u38 38) u102 102),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7289 u82 82) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2929 49),(R (R Z4218 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4898 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1057,(R Z6196 u82 82),Z1057,Z1057⟩,⟨Z2125,(R (R (R Z7843 u44 44) u108 108) u110 110),Z2125,Z2125⟩,Z3198⟩,⟨⟨(R Z273 u38 38),(R (R Z5157 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1283 u90 90),(R (R Z6678 u44 44) u108 108),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u127 (R u79 Z2447 79) 127),Z3432⟩,⟨⟨(R u15 Z518 15),Z5399,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R Z7124 u110 110),Z1452,Z1452⟩,(R u100 Z2681 100),Z3746⟩,⟨⟨(R u79 Z754 79),(R (R Z5740 u96 96) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),Z7578,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u26 Z2981 26),(R (R Z4600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4962 u76 76) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1088 24),Z6310,(R u24 Z1088 24),(R u24 Z1088 24)⟩,Z2155,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z335 79),(R Z5205 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1302 26),Z6776,(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u49 Z2524 49),Z3496⟩,⟨⟨(R u15 Z621 15),(R (R Z5459 u87 87) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R Z7185 u82 82),Z1504,Z1504⟩,(R u113 Z2738 113),Z3816⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5801 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1860 100),(R (R Z7638 u44 44) u108 108),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u63 Z3019 63),(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1185 24),Z6446,(R u24 Z1185 24),(R u24 Z1185 24)⟩,(R Z2236 u108 108),(R u127 Z3262 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5278 u38 38) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1375,(R (R Z6987 u44 44) u108 108),Z1375,Z1375⟩,Z2541,Z3614⟩,⟨⟨Z691,(R (R Z5496 u87 87) u120 120),Z691,Z691⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7241 u82 82),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R (R Z2803 u102 102) u120 120),Z3879⟩,⟨⟨Z952,(R Z5857 u120 120),Z952,Z952⟩,⟨Z1977,Z7715,Z1977,Z1977⟩,Z3093,(R (R (R Z4804 u38 38) u87 87) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4857 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R (R Z6082 u44 44) u108 108),Z1016,Z1016⟩,⟨(R u100 Z2063 100),(R (R Z7810 u44 44) u108 108),(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5118 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1236 26),Z6568,(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2360,Z3320⟩,⟨⟨(R u26 Z471 26),Z5362,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1411,Z7100,Z1411,Z1411⟩,(R u113 Z2622 113),Z3688⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7378 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2946 113),(R (R Z4328 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u87 87),(R Z6206 u82 82),(R Z1072 u87 87),(R Z1072 u87 87)⟩,Z2133,Z3203⟩,⟨⟨Z284,(R (R Z5161 u38 38) u102 102),Z284,Z284⟩,⟨(R u26 Z1289 26),(R (R Z6688 u44 44) u108 108),(R u26 Z1289 26),(R u26 Z1289 26)⟩,Z2478,Z3439⟩,⟨⟨(R u79 Z551 79),(R Z5409 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,(R (R Z7140 u44 44) u108 108),Z1480,Z1480⟩,(R u100 Z2689 100),Z3760⟩,⟨⟨(R u15 Z761 15),(R Z5749 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1798 100),Z7587,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2997,(R (R (R Z4611 u38 38) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1094,Z6406,Z1094,Z1094⟩,Z2171,(R u127 Z3249 127)⟩,⟨⟨Z353,(R (R (R Z5213 u38 38) u87 87) u102 102),Z353,Z353⟩,⟨(R u26 Z1306 26),(R Z6865 u110 110),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u113 Z2528 113),Z3505⟩,⟨⟨(R u79 Z646 79),(R (R Z5463 u87 87) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1512 26),(R Z7215 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2745 113),Z3830⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5806 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z7662 u44 44) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u63 Z3037 63),(R Z4769 u87 87)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5053 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1189 24),(R (R Z6473 u44 44) u108 108),(R u24 Z1189 24),(R u24 Z1189 24)⟩,Z2241,(R u63 Z3266 63)⟩,⟨⟨(R Z404 u88 88),(R (R Z5284 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1390,(R (R Z7029 u44 44) u108 108),Z1390,Z1390⟩,(R u49 Z2547 49),Z3619⟩,⟨⟨Z697,(R Z5505 u87 87),Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2826 63),Z3998⟩,⟨⟨(R Z969 u87 87),Z5915,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2009,(R (R (R Z7723 u44 44) u108 108) u110 110),Z2009,Z2009⟩,(R Z3097 u44 44),(R (R Z4810 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4871 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1021 u88 88),(R (R Z6150 u44 44) u108 108),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2083,Z7822,Z2083,Z2083⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z238 65),(R Z5135 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,(R (R Z6612 u44 44) u108 108),Z1248,Z1248⟩,(R Z2373 u38 38),Z3326⟩,⟨⟨Z492,(R Z5372 u96 96),Z492,Z492⟩,⟨Z1429,Z7107,Z1429,Z1429⟩,(R u113 Z2633 113),Z3703⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7469 u44 44) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2955 113),(R (R Z4480 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4922 u76 76) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1077 24),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u24 Z1077 24),(R u24 Z1077 24)⟩,Z2141,Z3218⟩,⟨⟨Z294,(R Z5175 u120 120),Z294,Z294⟩,⟨(R u26 Z1294 26),(R (R Z6726 u44 44) u108 108),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R (R Z2503 u108 108) u110 110),Z3456⟩,⟨⟨(R Z562 u76 76),(R (R Z5432 u87 87) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1494,Z7157,Z1494,Z1494⟩,(R u49 Z2706 49),Z3764⟩,⟨⟨(R u15 Z765 15),(R (R Z5792 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1845 100),(R (R Z7618 u44 44) u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3008,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5008 u76 76) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1112,Z6420,Z1112,Z1112⟩,(R (R Z2184 u108 108) u110 110),(R u127 Z3253 127)⟩,⟨⟨(R u24 Z370 24),(R (R Z5219 u87 87) u120 120),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u26 Z1312 26),(R (R Z6877 u44 44) u108 108),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u113 Z2532 113),Z3547⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5476 u38 38) u87 87) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1518 26),(R (R Z7223 u82 82) u110 110),(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R Z2776 u38 38),Z3861⟩,⟨⟨Z917,(R (R Z5810 u38 38) u102 102),Z917,Z917⟩,⟨(R Z1894 u38 38),(R (R (R Z7678 u44 44) u108 108) u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3051 127),(R Z4784 u87 87)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5064 u38 38) u102 102),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u24 Z1193 24),Z6494,(R u24 Z1193 24),(R u24 Z1193 24)⟩,Z2318,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z415 1),(R Z5315 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1395 26),(R Z7042 u82 82),(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u113 Z2568 113),Z3635⟩,⟨⟨Z708,(R (R (R Z5599 u38 38) u96 96) u102 102),Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7274 u82 82) u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2871,(R Z4038 u120 120)⟩,⟨⟨Z973,Z5978,Z973,Z973⟩,⟨Z2024,(R (R Z7736 u44 44) u108 108),Z2024,Z2024⟩,Z3112,(R (R Z4829 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4875 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z6184 u82 82),Z1044,Z1044⟩,⟨Z2110,(R (R Z7826 u44 44) u108 108),Z2110,Z2110⟩,Z3175⟩,⟨⟨Z268,(R Z5144 u96 96),Z268,Z268⟩,⟨Z1274,(R (R Z6656 u44 44) u108 108),Z1274,Z1274⟩,(R u63 (R u15 Z2421 15) 63),Z3372⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5386 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),Z7117,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,Z2645,Z3722⟩,⟨⟨(R u79 Z749 79),(R (R Z5729 u96 96) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1753 100),Z7567,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2965,(R (R (R Z4520 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4937 u76 76) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1081,(R Z6230 u82 82),Z1081,Z1081⟩,Z2145,(R Z3226 u110 110)⟩,⟨⟨(R u15 Z308 15),(R Z5191 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1298 26),(R (R Z6743 u44 44) u108 108),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2514 49),Z3488⟩,⟨⟨(R Z589 u44 44),(R (R Z5451 u87 87) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1499,(R (R Z7165 u44 44) u108 108),Z1499,Z1499⟩,(R u113 Z2727 113),Z3795⟩,⟨⟨(R u79 Z786 79),(R (R Z5797 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1851 100),(R (R Z7626 u44 44) u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z3015 u90 90),(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z6432 u44 44) u108 108),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R (R Z2188 u108 108) u110 110),(R u127 Z3257 127)⟩,⟨⟨Z390,(R Z5261 u96 96),Z390,Z390⟩,⟨Z1366,(R (R (R Z6912 u44 44) u82 82) u108 108),Z1366,Z1366⟩,(R u113 Z2536 113),Z3579⟩,⟨⟨Z671,(R (R (R Z5480 u38 38) u87 87) u102 102),Z671,Z671⟩,⟨Z1535,(R Z7231 u82 82),Z1535,Z1535⟩,Z2788,Z3868⟩,⟨⟨Z938,(R (R (R Z5814 u38 38) u102 102) u120 120),Z938,Z938⟩,⟨(R Z1919 u102 102),(R (R Z7692 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3062 127),(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5087,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1198 24),Z6538,(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R Z2345 u110 110),(R u63 Z3274 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5324 u87 87) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z7052 u82 82),Z1400,Z1400⟩,(R u113 Z2573 113),Z3642⟩,⟨⟨Z718,(R Z5659 u96 96),Z718,Z718⟩,⟨Z1659,(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),Z1659,Z1659⟩,(R u24 Z2878 24),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨Z980,(R (R Z6010 u44 44) u108 108),Z980,Z980⟩,⟨Z2029,(R (R (R Z7759 u44 44) u108 108) u110 110),Z2029,Z2029⟩,(R Z3120 u108 108),(R (R Z4840 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4854 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1004,Z6052,Z1004,Z1004⟩,⟨Z2050,(R (R Z7789 u44 44) u108 108),Z2050,Z2050⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z5099 u87 87) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),Z6558,(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2354,Z3317⟩,⟨⟨(R u65 Z450 65),(R Z5352 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1407 26),(R (R Z7077 u44 44) u108 108),(R u26 Z1407 26),(R u26 Z1407 26)⟩,(R u49 Z2598 49),Z3680⟩,⟨⟨(R Z723 u110 110),Z5688,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7292 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2932 49),(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4901 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1058,(R Z6198 u82 82),Z1058,Z1058⟩,⟨Z2128,(R (R (R Z7845 u44 44) u108 108) u110 110),Z2128,Z2128⟩,Z3199⟩,⟨⟨Z275,(R (R Z5158 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1285 u90 90),(R (R Z6682 u44 44) u108 108),(R Z1285 u90 90),(R Z1285 u90 90)⟩,Z2454,Z3433⟩,⟨⟨(R u15 Z519 15),(R Z5400 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,Z7125,Z1470,Z1470⟩,(R u100 Z2683 100),Z3756⟩,⟨⟨(R u79 Z755 79),(R Z5743 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),Z7581,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u26 Z2984 26),(R (R Z4604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4963 u76 76) u87 87) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1089 24),(R (R Z6330 u44 44) u108 108),(R u24 Z1089 24),(R u24 Z1089 24)⟩,Z2156,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z341 79),(R Z5209 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1303 26),(R (R Z6824 u44 44) u108 108),(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u113 Z2525 113),Z3498⟩,⟨⟨(R u15 Z622 15),(R (R Z5460 u87 87) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1506 26),(R Z7195 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2739 113),Z3817⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5802 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1863 100),Z7642,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u63 Z3023 63),Z4761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5047 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1186 24),Z6454,(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R Z2237 u108 108),(R u127 Z3263 127)⟩,⟨⟨Z401,(R (R Z5281 u38 38) u102 102),Z401,Z401⟩,⟨Z1376,(R (R Z7017 u44 44) u108 108),Z1376,Z1376⟩,(R u49 Z2542 49),Z3615⟩,⟨⟨Z692,(R (R Z5500 u87 87) u120 120),Z692,Z692⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z7243 u44 44) u82 82) u108 108),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R (R Z2805 u102 102) u120 120),Z3880⟩,⟨⟨(R Z964 u87 87),(R Z5863 u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2001,Z7716,Z2001,Z2001⟩,(R Z3094 u44 44),(R Z4806 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4858 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6102 u82 82),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2065,(R (R Z7811 u44 44) u108 108),Z2065,Z2065⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z232 65),(R Z5127 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1239 26),(R (R Z6582 u44 44) u108 108),(R u26 Z1239 26),(R u26 Z1239 26)⟩,Z2361,Z3322⟩,⟨⟨Z472,(R (R (R Z5364 u38 38) u96 96) u102 102),Z472,Z472⟩,⟨Z1412,(R (R Z7102 u44 44) u108 108),Z1412,Z1412⟩,(R u113 Z2623 113),Z3690⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R (R Z7390 u44 44) u108 108),Z1712,Z1712⟩,(R u113 Z2947 113),(R (R (R Z4334 u38 38) u87 87) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4916 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1074,(R Z6210 u82 82),Z1074,Z1074⟩,Z2134,Z3208⟩,⟨⟨Z285,(R (R (R Z5162 u38 38) u102 102) u120 120),Z285,Z285⟩,⟨(R u26 Z1290 26),Z6706,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R Z2479 u44 44),Z3451⟩,⟨⟨(R u79 Z555 79),(R Z5412 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,(R (R Z7147 u44 44) u108 108),Z1481,Z1481⟩,(R u100 Z2693 100),Z3761⟩,⟨⟨(R u15 Z762 15),(R (R Z5750 u96 96) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1799 100),Z7596,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3002,(R (R (R Z4612 u38 38) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4989 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,Z6410,Z1095,Z1095⟩,Z2172,(R u127 Z3250 127)⟩,⟨⟨(R u24 Z365 24),(R Z5214 u87 87),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1307 26),(R (R (R Z6874 u44 44) u108 108) u110 110),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u113 Z2529 113),Z3517⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5473 u38 38) u87 87) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1513 26),(R Z7216 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,Z2750,Z3854⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5807 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z7668 u44 44) u108 108),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R u127 Z3045 127),(R Z4773 u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5054 u76 76) u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1190 24),(R (R Z6474 u44 44) u108 108),(R u24 Z1190 24),(R u24 Z1190 24)⟩,Z2295,(R u63 Z3267 63)⟩,⟨⟨(R Z405 u88 88),(R Z5295 u120 120),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1392,(R (R Z7030 u44 44) u108 108),Z1392,Z1392⟩,(R u49 Z2548 49),Z3620⟩,⟨⟨Z702,(R (R Z5506 u87 87) u120 120),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2846 127),(R Z4006 u96 96)⟩,⟨⟨Z970,Z5954,Z970,Z970⟩,⟨Z2010,(R (R Z7726 u44 44) u108 108),Z2010,Z2010⟩,Z3101,(R Z4811 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4872 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z6152 u44 44) u108 108),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2084,(R (R (R Z7823 u44 44) u108 108) u110 110),Z2084,Z2084⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z239 65),Z5137,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1251,Z6628,Z1251,Z1251⟩,(R u63 (R u15 Z2411 15) 63),Z3351⟩,⟨⟨Z503,(R (R Z5382 u38 38) u102 102),Z503,Z503⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z7111,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2634 113),Z3710⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1736 u36 36),Z7472,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2956 113),(R (R (R Z4517 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4926 u76 76) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1078 24),(R (R Z6218 u82 82) u110 110),(R u24 Z1078 24),(R u24 Z1078 24)⟩,Z2142,Z3221⟩,⟨⟨(R Z295 u102 102),Z5177,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1295 26),(R Z6731 u82 82),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R Z2505 u108 108),Z3458⟩,⟨⟨Z579,(R (R (R Z5434 u38 38) u87 87) u102 102),Z579,Z579⟩,⟨Z1495,(R (R Z7158 u44 44) u108 108),Z1495,Z1495⟩,(R u49 Z2707 49),Z3765⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5793 u38 38) u102 102) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1847 100),(R (R (R Z7623 u44 44) u108 108) u110 110),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z3012,(R (R Z4736 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z6426,Z1122,Z1122⟩,(R (R Z2185 u108 108) u110 110),(R u127 Z3254 127)⟩,⟨⟨(R u24 Z372 24),(R Z5236 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1341,(R Z6884 u82 82),Z1341,Z1341⟩,(R u113 Z2533 113),Z3566⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5477 u38 38) u87 87) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1519 26),(R Z7225 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R Z2777 u38 38),Z3863⟩,⟨⟨Z922,(R (R (R Z5811 u38 38) u102 102) u120 120),Z922,Z922⟩,⟨(R Z1896 u38 38),(R (R Z7679 u44 44) u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3056 127),Z4786⟩⟩,⟨⟨⟨Z179,(R Z5070 u120 120),Z179,Z179⟩,⟨(R u24 Z1195 24),(R (R Z6514 u44 44) u108 108),(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R Z2342 u110 110),(R u63 Z3271 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5316 u87 87) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1396 26),(R Z7046 u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u113 Z2569 113),Z3637⟩,⟨⟨Z709,(R (R Z5605 u96 96) u120 120),Z709,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7276 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u24 Z2872 24),(R Z4040 u120 120)⟩,⟨⟨Z974,Z5990,Z974,Z974⟩,⟨Z2025,(R (R Z7743 u44 44) u108 108),Z2025,Z2025⟩,Z3115,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4886 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1045,(R Z6186 u82 82),Z1045,Z1045⟩,⟨Z2112,(R Z7829 u110 110),Z2112,Z2112⟩,Z3177⟩,⟨⟨(R Z270 u38 38),(R (R Z5145 u96 96) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1277,Z6672,Z1277,Z1277⟩,(R u127 (R u79 Z2437 79) 127),Z3375⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5387 u38 38) u102 102) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1445 u76 76) u96 96),Z7118,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,Z2647,Z3724⟩,⟨⟨(R u79 Z750 79),(R Z5734 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1763 u102 102),Z7571,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2977,(R (R Z4542 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4949 u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z6274 u44 44) u108 108),Z1082,Z1082⟩,Z2146,(R Z3227 u110 110)⟩,⟨⟨(R u15 Z320 15),(R Z5193 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1299 26),(R Z6748 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R u49 Z2518 49),Z3489⟩,⟨⟨(R Z590 u44 44),(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1500,(R (R Z7166 u44 44) u108 108),Z1500,Z1500⟩,(R u113 Z2731 113),Z3800⟩,⟨⟨(R u79 Z788 79),(R (R Z5798 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1854 100),(R Z7629 u110 110),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R Z3016 u90 90),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z6434 u110 110),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R Z2212 u44 44),(R u127 Z3259 127)⟩,⟨⟨Z392,(R Z5264 u96 96),Z392,Z392⟩,⟨Z1369,(R Z6915 u82 82),Z1369,Z1369⟩,(R u113 Z2537 113),Z3589⟩,⟨⟨Z688,(R Z5489 u87 87),Z688,Z688⟩,⟨Z1536,(R (R (R Z7233 u44 44) u82 82) u108 108),Z1536,Z1536⟩,Z2797,Z3874⟩,⟨⟨Z940,(R (R (R Z5815 u38 38) u102 102) u120 120),Z940,Z940⟩,⟨(R Z1920 u102 102),(R Z7693 u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3063 127),(R Z4800 u87 87)⟩⟩,⟨⟨⟨Z194,(R (R Z5091 u87 87) u96 96),Z194,Z194⟩,⟨(R u24 Z1199 24),Z6542,(R u24 Z1199 24),(R u24 Z1199 24)⟩,Z2347,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z441 65),(R Z5326 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,Z7057,Z1401,Z1401⟩,(R u113 Z2575 113),Z3649⟩,⟨⟨(R Z719 u110 110),(R (R Z5660 u96 96) u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2880,(R Z4196 u87 87)⟩,⟨⟨(R u24 Z982 24),(R Z6014 u110 110),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2030,(R (R Z7761 u44 44) u108 108),Z2030,Z2030⟩,(R Z3121 u108 108),(R Z4846 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4855 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1005,Z6054,Z1005,Z1005⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7790 u44 44) u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z225 65),(R Z5100 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1205 24),Z6562,(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2355,Z3318⟩,⟨⟨(R u65 Z452 65),Z5356,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1409 26),Z7095,(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u49 Z2610 49),Z3684⟩,⟨⟨(R u15 Z727 15),(R Z5699 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7338 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2940 113),(R (R Z4280 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4902 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u87 87),(R Z6202 u82 82),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2130,(R (R Z7846 u44 44) u108 108),Z2130,Z2130⟩,Z3200⟩,⟨⟨Z276,(R (R Z5159 u38 38) u102 102),Z276,Z276⟩,⟨(R Z1286 u90 90),(R (R Z6684 u44 44) u108 108),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R Z2475 u44 44),Z3434⟩,⟨⟨(R u15 Z531 15),Z5401,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z7127,Z1478,Z1478⟩,(R u100 Z2687 100),Z3758⟩,⟨⟨(R u79 Z757 79),(R (R Z5747 u96 96) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1796 100),(R (R Z7583 u44 44) u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2992,(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4964 u76 76) u87 87),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u24 Z1092 24),(R (R Z6332 u44 44) u108 108),(R u24 Z1092 24),(R u24 Z1092 24)⟩,(R Z2159 u44 44),(R u63 Z3247 63)⟩,⟨⟨(R u79 Z344 79),(R Z5210 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1304 26),(R (R Z6843 u44 44) u108 108),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u113 Z2526 113),Z3500⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2743 113),Z3823⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5803 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z7647 u44 44) u108 108),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R u63 Z3024 63),(R Z4765 u120 120)⟩⟩,⟨⟨⟨Z139,(R Z5050 u76 76),Z139,Z139⟩,⟨(R u24 Z1187 24),Z6458,(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R Z2238 u108 108),Z3264⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5282 u38 38) u102 102) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1388,(R Z7018 u110 110),Z1388,Z1388⟩,(R u49 Z2544 49),Z3616⟩,⟨⟨Z694,(R (R Z5503 u87 87) u120 120),Z694,Z694⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7244 u82 82) u110 110),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,Z2806,Z3881⟩,⟨⟨(R Z965 u87 87),(R Z5869 u120 120),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2002,Z7717,Z2002,Z2002⟩,(R Z3095 u44 44),(R Z4807 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4868 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6110,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u100 Z2074 100),(R (R Z7818 u44 44) u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5129 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1241 26),Z6598,(R u26 Z1241 26),(R u26 Z1241 26)⟩,Z2364,Z3324⟩,⟨⟨(R u26 Z475 26),(R Z5366 u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1413,Z7105,Z1413,Z1413⟩,(R u113 Z2624 113),Z3697⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7391 u44 44) u108 108),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u113 Z2952 113),(R (R Z4358 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4917 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u87 87),(R Z6212 u82 82),(R Z1075 u87 87),(R Z1075 u87 87)⟩,Z2135,Z3212⟩,⟨⟨Z287,(R (R Z5163 u38 38) u102 102),Z287,Z287⟩,⟨(R u26 Z1292 26),Z6713,(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R (R Z2501 u108 108) u110 110),Z3452⟩,⟨⟨(R u79 Z556 79),(R Z5415 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,(R (R Z7153 u44 44) u108 108),Z1482,Z1482⟩,(R Z2695 u120 120),Z3762⟩,⟨⟨(R u15 Z763 15),(R (R Z5751 u96 96) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1800 100),(R (R Z7607 u44 44) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3003,(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,Z6412,Z1110,Z1110⟩,Z2182,(R u127 Z3251 127)⟩,⟨⟨Z366,(R Z5215 u87 87),Z366,Z366⟩,⟨(R u26 Z1308 26),(R (R Z6875 u44 44) u108 108),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2530 113),Z3519⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5474 u38 38) u87 87) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R Z7220 u82 82),Z1516,Z1516⟩,Z2753,Z3858⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5808 u38 38) u102 102) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1870 100) u108 108),Z7672,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R u127 Z3049 127),(R (R Z4775 u38 38) u102 102)⟩⟩,⟨⟨⟨Z173,(R Z5058 u87 87),Z173,Z173⟩,⟨(R u24 Z1191 24),(R (R Z6476 u44 44) u108 108),(R u24 Z1191 24),(R u24 Z1191 24)⟩,Z2300,(R u63 Z3268 63)⟩,⟨⟨Z406,(R Z5307 u120 120),Z406,Z406⟩,⟨Z1393,(R Z7040 u82 82),Z1393,Z1393⟩,(R u49 Z2549 49),Z3632⟩,⟨⟨Z703,(R (R Z5507 u87 87) u120 120),Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2849 127),(R Z4008 u96 96)⟩,⟨⟨(R u24 Z971 24),Z5958,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2013,(R Z7729 u110 110),Z2013,Z2013⟩,Z3106,(R Z4812 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4873 u38 38) u102 102) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z6174 u82 82),Z1023,Z1023⟩,⟨Z2107,(R (R Z7824 u44 44) u108 108),Z2107,Z2107⟩,(R u127 Z3165 127)⟩,⟨⟨Z244,(R (R (R Z5139 u38 38) u96 96) u102 102),Z244,Z244⟩,⟨Z1254,(R (R Z6634 u44 44) u108 108),Z1254,Z1254⟩,(R u63 (R u15 Z2417 15) 63),Z3352⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5383 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z7113 u44 44) u108 108),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u113 Z2635 113),Z3716⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),(R (R Z7481 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2958 113),(R (R (R Z4518 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1079 24),(R Z6222 u82 82),(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2143,(R Z3224 u110 110)⟩,⟨⟨(R Z296 u102 102),(R Z5187 u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1296 26),Z6736,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u49 Z2509 49),Z3460⟩,⟨⟨Z586,(R (R Z5440 u87 87) u120 120),Z586,Z586⟩,⟨Z1496,(R (R (R Z7163 u44 44) u108 108) u110 110),Z1496,Z1496⟩,(R u49 Z2713 49),Z3773⟩,⟨⟨(R u15 Z767 15),(R (R Z5795 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1848 100),(R (R Z7624 u44 44) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z3013 u90 90),(R (R Z4740 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5010 u76 76) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z6428,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R Z2186 u108 108),(R u127 Z3255 127)⟩,⟨⟨Z383,Z5245,Z383,Z383⟩,⟨Z1343,(R (R Z6896 u44 44) u108 108),Z1343,Z1343⟩,(R u113 Z2534 113),Z3572⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1524,(R Z7226 u82 82),Z1524,Z1524⟩,(R Z2778 u38 38),Z3864⟩,⟨⟨Z934,(R (R Z5812 u38 38) u102 102),Z934,Z934⟩,⟨Z1912,(R (R Z7680 u44 44) u108 108),Z1912,Z1912⟩,(R u127 Z3057 127),Z4787⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5077 u96 96),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u24 Z1196 24),(R Z6518 u110 110),(R u24 Z1196 24),(R u24 Z1196 24)⟩,(R Z2343 u110 110),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5318 u38 38) u87 87) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1397 26),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u113 Z2570 113),Z3639⟩,⟨⟨Z711,(R Z5606 u96 96),Z711,Z711⟩,⟨(R u24 Z1617 24),(R Z7277 u82 82),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u24 Z2875 24),(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨(R u24 Z976 24),Z5994,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2027,(R (R Z7749 u44 44) u108 108),Z2027,Z2027⟩,(R Z3118 u108 108),(R Z4835 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4890,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z6190 u82 82),Z1046,Z1046⟩,⟨Z2113,(R (R (R Z7833 u44 44) u108 108) u110 110),Z2113,Z2113⟩,Z3194⟩,⟨⟨(R Z271 u38 38),(R Z5146 u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1280,(R (R (R Z6674 u44 44) u108 108) u110 110),Z1280,Z1280⟩,(R u127 (R u79 Z2443 79) 127),Z3378⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5389 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z7121,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R Z2670 u36 36),Z3735⟩,⟨⟨(R u79 Z751 79),(R (R Z5735 u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R (R Z7573 u44 44) u108 108),Z1765,Z1765⟩,(R u26 Z2978 26),(R (R Z4544 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4955 u76 76) u87 87) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1083,Z6298,Z1083,Z1083⟩,Z2153,(R Z3228 u110 110)⟩,⟨⟨(R u79 Z328 79),(R Z5197 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1300 26),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R u49 Z2521 49),Z3491⟩,⟨⟨(R Z591 u44 44),(R (R Z5457 u87 87) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1501 26),Z7172,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u113 Z2732 113),Z3810⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5799 u38 38) u102 102) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1856 100),Z7632,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R Z3017 u90 90),(R Z4753 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1130 24),Z6438,(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R Z2214 u44 44),(R u127 Z3260 127)⟩,⟨⟨Z394,(R (R Z5265 u96 96) u120 120),Z394,Z394⟩,⟨Z1370,Z6944,Z1370,Z1370⟩,(R u113 Z2538 113),Z3601⟩,⟨⟨Z689,(R Z5490 u87 87),Z689,Z689⟩,⟨Z1546,(R Z7237 u82 82),Z1546,Z1546⟩,(R (R Z2800 u102 102) u120 120),Z3875⟩,⟨⟨Z941,(R (R Z5816 u38 38) u102 102),Z941,Z941⟩,⟨(R Z1922 u102 102),Z7696,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3071,(R Z4801 u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5093 u38 38) u87 87) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1200 24),Z6546,(R u24 Z1200 24),(R u24 Z1200 24)⟩,Z2349,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z446 65),(R Z5341 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z7063 u44 44) u108 108),Z1404,Z1404⟩,(R Z2593 u82 82),Z3661⟩,⟨⟨(R Z720 u110 110),(R Z5662 u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2920 49),(R Z4210 u96 96)⟩,⟨⟨(R u24 Z983 24),Z6030,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2038,(R (R Z7762 u44 44) u108 108),Z2038,Z2038⟩,(R Z3122 u108 108),(R (R (R Z4850 u38 38) u96 96) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4856 u96 96) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,Z6062,Z1006,Z1006⟩,⟨(R u100 Z2061 100),(R (R Z7798 u44 44) u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z226 65),(R Z5101 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z6566,Z1235,Z1235⟩,Z2358,Z3319⟩,⟨⟨Z459,(R Z5360 u120 120),Z459,Z459⟩,⟨(R u26 Z1410 26),Z7096,(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u113 Z2621 113),Z3686⟩,⟨⟨(R u15 Z731 15),Z5704,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7357 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2943 113),(R (R Z4326 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4910 u76 76) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1071 u87 87),(R Z6204 u82 82),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2131,(R (R Z7847 u44 44) u108 108),Z2131,Z2131⟩,Z3201⟩,⟨⟨Z281,(R (R Z5160 u38 38) u102 102),Z281,Z281⟩,⟨Z1287,(R (R Z6686 u44 44) u108 108),Z1287,Z1287⟩,(R Z2477 u44 44),Z3437⟩,⟨⟨(R u79 Z550 79),Z5402,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,(R (R Z7132 u44 44) u108 108),Z1479,Z1479⟩,Z2688,Z3759⟩,⟨⟨(R u15 Z759 15),(R Z5748 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1797 100),(R Z7584 u110 110),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2994,(R (R (R Z4610 u38 38) u102 102) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z4980 u76 76) u96 96),Z88,Z88⟩,⟨Z1093,Z6402,Z1093,Z1093⟩,Z2170,(R u127 Z3248 127)⟩,⟨⟨(R Z349 u87 87),(R (R Z5211 u87 87) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1305 26),(R (R Z6864 u44 44) u108 108),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u113 Z2527 113),Z3501⟩,⟨⟨(R u79 Z645 79),(R (R Z5462 u87 87) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1511 26),(R Z7200 u82 82),(R u26 Z1511 26),(R u26 Z1511 26)⟩,(R u113 Z2744 113),Z3829⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5804 u38 38) u102 102) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z7655 u44 44) u108 108),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R u63 Z3025 63),Z4767⟩⟩,⟨⟨⟨Z141,(R (R Z5051 u76 76) u120 120),Z141,Z141⟩,⟨(R u24 Z1188 24),Z6466,(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R Z2240 u108 108),(R u63 Z3265 63)⟩,⟨⟨(R Z403 u88 88),(R (R Z5283 u38 38) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1389,(R (R (R Z7027 u44 44) u108 108) u110 110),Z1389,Z1389⟩,(R u49 Z2545 49),Z3618⟩,⟨⟨Z695,(R Z5504 u87 87),Z695,Z695⟩,⟨Z1553,(R Z7247 u82 82),Z1553,Z1553⟩,(R u63 Z2815 63),(R Z3992 u87 87)⟩,⟨⟨(R Z966 u87 87),(R Z5870 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2004,(R (R Z7718 u44 44) u108 108),Z2004,Z2004⟩,(R Z3096 u44 44),(R Z4809 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4869 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6130,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z7819 u110 110),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z237 65),Z5134,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1242 26),(R (R Z6610 u44 44) u108 108),(R u26 Z1242 26),(R u26 Z1242 26)⟩,Z2367,Z3325⟩,⟨⟨(R u26 Z478 26),(R (R Z5370 u96 96) u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1414,Z7106,Z1414,Z1414⟩,(R u113 Z2632 113),Z3701⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7429 u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u113 Z2953 113),(R (R Z4360 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4920 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1076,Z1076⟩,Z2136,Z3214⟩,⟨⟨Z290,(R (R Z5164 u38 38) u102 102),Z290,Z290⟩,⟨(R u26 Z1293 26),(R Z6714 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,(R (R Z2502 u108 108) u110 110),Z3454⟩,⟨⟨(R u79 Z557 79),(R Z5416 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1483,(R Z7154 u110 110),Z1483,Z1483⟩,Z2700,Z3763⟩,⟨⟨(R u15 Z764 15),(R (R Z5791 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,Z7617,Z1817,Z1817⟩,Z3005,(R (R Z4620 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5005 u76 76) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1111,Z6414,Z1111,Z1111⟩,(R (R Z2183 u108 108) u110 110),(R u127 Z3252 127)⟩,⟨⟨(R u24 Z369 24),(R Z5218 u87 87),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1311 26),(R (R Z6876 u44 44) u108 108),(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u113 Z2531 113),Z3524⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5475 u38 38) u87 87) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1517 26),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u26 Z1517 26),(R u26 Z1517 26)⟩,Z2775,Z3860⟩,⟨⟨Z887,(R (R Z5809 u38 38) u102 102),Z887,Z887⟩,⟨Z1871,(R (R Z7673 u44 44) u108 108),Z1871,Z1871⟩,(R u127 Z3050 127),(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5062 u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z1192 24),Z6482,(R u24 Z1192 24),(R u24 Z1192 24)⟩,Z2301,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z414 1),(R Z5314 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z7041 u82 82),Z1394,Z1394⟩,(R u49 Z2551 49),Z3633⟩,⟨⟨Z705,(R (R Z5589 u38 38) u102 102),Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2855 u87 87) u120 120),(R (R Z4016 u38 38) u102 102)⟩,⟨⟨Z972,(R Z5962 u82 82),Z972,Z972⟩,⟨Z2022,Z7730,Z2022,Z2022⟩,Z3110,(R Z4827 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4874 u38 38) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z6182 u82 82),Z1025,Z1025⟩,⟨Z2108,(R (R Z7825 u44 44) u108 108),Z2108,Z2108⟩,(R u127 Z3166 127)⟩,⟨⟨Z247,(R Z5141 u96 96),Z247,Z247⟩,⟨Z1273,(R (R Z6654 u44 44) u108 108),Z1273,Z1273⟩,(R u63 (R u15 Z2420 15) 63),Z3359⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5385 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z7116,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u113 Z2636 113),Z3719⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1752 100),(R (R Z7482 u44 44) u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2961,(R (R (R Z4519 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4934 u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1080 24),(R Z6226 u82 82),(R u24 Z1080 24),(R u24 Z1080 24)⟩,Z2144,Z3225⟩,⟨⟨(R Z298 u102 102),(R Z5190 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u26 Z1297 26),Z6737,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u49 Z2510 49),Z3467⟩,⟨⟨(R Z588 u44 44),(R (R Z5443 u87 87) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1497,(R (R Z7164 u44 44) u108 108),Z1497,Z1497⟩,(R u49 Z2719 49),Z3794⟩,⟨⟨(R u15 Z768 15),(R (R Z5796 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1850 100),(R (R Z7625 u44 44) u108 108),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z3014 u90 90),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z6430 u44 44) u108 108),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R Z2187 u110 110),(R u127 Z3256 127)⟩,⟨⟨Z386,(R (R (R Z5259 u38 38) u96 96) u102 102),Z386,Z386⟩,⟨Z1364,(R Z6902 u82 82),Z1364,Z1364⟩,(R u113 Z2535 113),Z3575⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5479 u38 38) u87 87) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1534,(R Z7227 u82 82),Z1534,Z1534⟩,(R Z2779 u38 38),Z3866⟩,⟨⟨Z936,(R (R Z5813 u38 38) u102 102),Z936,Z936⟩,⟨(R Z1918 u102 102),(R (R Z7681 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3061 127),(R Z4788 u96 96)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z5079 u38 38) u102 102),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1197 24),Z6534,(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R Z2344 u110 110),(R u63 Z3273 63)⟩,⟨⟨(R u65 Z437 65),(R Z5320 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1398 26),(R Z7051 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u113 Z2572 113),Z3641⟩,⟨⟨Z714,(R (R (R Z5654 u38 38) u96 96) u102 102),Z714,Z714⟩,⟨Z1629,(R (R (R Z7278 u44 44) u82 82) u108 108),Z1629,Z1629⟩,(R u24 Z2877 24),(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R u24 Z977 24),Z5998,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2028,(R (R Z7754 u44 44) u108 108),Z2028,Z2028⟩,Z3119,(R Z4838 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4891 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,(R Z6194 u82 82),Z1048,Z1048⟩,⟨Z2119,(R (R Z7836 u44 44) u108 108),Z2119,Z2119⟩,Z3195⟩,⟨⟨(R Z272 u38 38),(R Z5147 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1282 u90 90),(R (R (R Z6676 u44 44) u108 108) u110 110),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u127 (R u79 Z2446 79) 127),Z3380⟩,⟨⟨Z512,Z5398,Z512,Z512⟩,⟨Z1447,(R (R Z7123 u44 44) u108 108),Z1447,Z1447⟩,(R Z2671 u36 36),Z3745⟩,⟨⟨(R u79 Z752 79),(R Z5737 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,Z7577,Z1783,Z1783⟩,(R u26 Z2980 26),(R (R Z4596 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4957 u38 38) u76 76) u87 87) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1086,Z6302,Z1086,Z1086⟩,Z2154,(R Z3229 u110 110)⟩,⟨⟨(R u79 Z331 79),(R (R Z5199 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1301 26),(R Z6761 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u49 Z2522 49),Z3495⟩,⟨⟨Z618,(R (R Z5458 u87 87) u96 96),Z618,Z618⟩,⟨Z1503,(R (R (R Z7183 u44 44) u82 82) u108 108),Z1503,Z1503⟩,(R u113 Z2733 113),Z3813⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5800 u38 38) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u100 Z1857 100),Z7636,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3018,Z4756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1184 24),Z6442,(R u24 Z1184 24),(R u24 Z1184 24)⟩,Z2229,(R u127 Z3261 127)⟩,⟨⟨Z397,(R Z5266 u96 96),Z397,Z397⟩,⟨Z1371,(R (R Z6977 u44 44) u108 108),Z1371,Z1371⟩,(R u113 Z2540 113),Z3613⟩,⟨⟨Z690,(R (R Z5491 u87 87) u120 120),Z690,Z690⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7238 u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R (R Z2802 u102 102) u120 120),Z3878⟩,⟨⟨Z951,(R Z5847 u120 120),Z951,Z951⟩,⟨Z1923,(R (R Z7707 u44 44) u108 108),Z1923,Z1923⟩,Z3086,(R (R Z4802 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5096 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1201 24),(R (R Z6550 u44 44) u108 108),(R u24 Z1201 24),(R u24 Z1201 24)⟩,Z2351,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z447 65),Z5345,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1405 26),Z7070,(R u26 Z1405 26),(R u26 Z1405 26)⟩,Z2594,Z3665⟩,⟨⟨(R Z721 u110 110),(R (R Z5673 u38 38) u102 102),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2921 49),(R Z4212 u96 96)⟩,⟨⟨Z986,(R Z6034 u82 82),Z986,Z986⟩,⟨Z2039,(R (R Z7777 u44 44) u108 108),Z2039,Z2039⟩,(R Z3123 u108 108),(R Z4852 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20547 ok20547)
