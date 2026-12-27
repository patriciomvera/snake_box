import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32606 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 30239724199943) (lf 11677368366) (lf 30239724199943) (lf 30239724199943)) (node (lf 1477220814650114056) (lf 666607514862911496) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13577380161132188991536) (lf 909818389160312868) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 92368641532036) (lf 1335348) (lf 92368641532036) (lf 92368641532036)) (node (lf 6862972516324592599178) (lf 119860995244116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206032956583854226) (lf 7453367386077380771848) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615731) (lf 7248511012) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496403) (lf 963864884028997656) (lf 15944596496403) (lf 15944596496403)) (node (lf 1089973376620322978) (lf 134153237331980) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605853) (lf 101158828245004) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195139) (lf 108857825738800) (lf 3195139) (lf 3195139))) (node (node (lf 51131384569877) (lf 94569274638376) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 1044940128856637490) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257863) (lf 1098959680723779604) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 1098979471933538360) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3342709) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1080963973643681844) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315480645) (lf 846751500763168776) (lf 7315480645) (lf 7315480645)) (node (lf 16309182643) (lf 108856349163556) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 85771570872336) (lf 1946296333) (lf 1946296333)) (node (lf 59926672416805) (lf 105012487356424) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916741) (lf 9002956938666584981512) (lf 14295916741) (lf 14295916741)) (node (lf 68727329366077) (lf 8560199068592405823526) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116558702747794) (lf 14630469656) (lf 116558702747794) (lf 116558702747794)) (node (lf 64325524332597) (lf 105014769303588) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827035) (lf 846777889042399244) (lf 1827035) (lf 1827035)) (node (lf 3440913) (lf 7231952437086679138354) (lf 3440913) (lf 3440913))) (node (node (lf 270363) (lf 819747495990444072) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 1098986074036666436) (lf 139100906021021) (lf 139100906021021)) (node (lf 16175145191) (lf 6789203541226405904404) (lf 16175145191) (lf 16175145191)) (node (lf 3260743) (lf 9002956967253887303740) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 10939924496) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 1008923970718318644) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893198023) (lf 801715503818473480) (lf 13893198023) (lf 13893198023)) (node (lf 139104664461525) (lf 882806686598234148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706443) (lf 79169669464080) (lf 13892706443) (lf 13892706443)) (node (lf 91277957943850287122137102) (lf 74773166784520) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134423) (lf 909808493555515404) (lf 14430134423) (lf 14430134423)) (node (lf 1056891) (lf 9002902914162754109482) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 8264916049926136627228) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669491) (lf 860288695038050342) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 107759387836428) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 9002920932959310135346) (lf 3473693) (lf 3473693))) (node (node (lf 1237135) (lf 783720896652492844) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 1044950569250971730) (lf 680003) (lf 680003)) (node (lf 1126030764498567338) (lf 7231970434992514236436) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3195219) (lf 1044942872669552708) (lf 3195219) (lf 3195219)))) (node (node (node (lf 40133852209159) (lf 11543273516) (lf 40133852209159) (lf 40133852209159)) (node (lf 1044936279962468488) (lf 119859250413626) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16107962512) (lf 801715507710803976) (lf 16107962512) (lf 16107962512)) (node (lf 16577896633) (lf 107758314094628) (lf 16577896633) (lf 16577896633))) (node (node (lf 87970662170760) (lf 774711497837576216) (lf 87970662170760) (lf 87970662170760)) (node (lf 62125695688721) (lf 107758515421196) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003407855771) (lf 6174310412) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 1044936275599491120) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 119857237147676) (lf 3959660571) (lf 3959660571)) (node (lf 12416630952) (lf 1098983323848310826) (lf 12416630952) (lf 12416630952)) (node (lf 7315693637) (lf 7248510988) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 7748515317645549535288) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 11543314476) (lf 303139) (lf 303139)) (node (lf 43435608825863) (lf 74769206706184) (lf 43435608825863) (lf 43435608825863)) (node (lf 16175194287) (lf 909808494763917332) (lf 16175194287) (lf 16175194287)) (node (lf 3490139) (lf 1098989367538188362) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 102266258800686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 7231790284410349322248) (lf 6107553867) (lf 6107553867)) (node (lf 1990771) (lf 1098969576328445988) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 12483584058) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 123159664394326) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 9002893888271801679880) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599027) (lf 134148204101668) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190542357) (lf 11677319192) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538930286643) (lf 860280997248581652) (lf 33538930286643) (lf 33538930286643)) (node (lf 8389402717) (lf 111055640854540) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 111056849027120) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 7895981175048344272936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504365) (lf 105015709237304) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577781959) (lf 8560054943508725055508) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 7305793462074738245692) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 13825065012) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315480589) (lf 74772964999176) (lf 7315480589) (lf 7315480589)) (node (lf 13724936101522781798484) (lf 7248150564) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 80999653353768227677749252) (lf 756683905725431824) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 105012487553032) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470319253) (lf 1044909887589253128) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852675792889672658288700) (lf 1044926380263669798) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 116553870278680) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 107764957872164) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585337444088922204) (lf 1044936275599491084) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3277077) (lf 828760195219259442) (lf 3277077) (lf 3277077))) (node (node (lf 221199) (lf 113260972589096) (lf 221199) (lf 221199)) (node (lf 138551150198940) (lf 108864469696582) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638241449) (lf 801722103706828820) (lf 15638241449) (lf 15638241449)) (node (lf 3424585) (lf 1044938474891575356) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79187223900077411688054791) (lf 100066497314840) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57728186064937) (lf 1135039055815114804) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165199) (lf 891787497708060680) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 101161244229668) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 116557896908816) (lf 1187857) (lf 1187857)) (node (lf 131403384971407) (lf 74774039224328) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 81371108376588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 1098971775352274986) (lf 1007727) (lf 1007727))) (node (node (lf 18143619751945) (lf 10469408796) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968418983) (lf 1044940128051331110) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 108858899480588) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 1098976173398655026) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627507527822) (lf 11543150636) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 127556167467100) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 9002857866071852417044) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375445) (lf 9003056050843736145988) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40134926016521) (lf 927836092177694764) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747488267) (lf 13825065032) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 7305739390291907379208) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248985321) (lf 909835981346619428) (lf 17248985321) (lf 17248985321))) (node (node (lf 5570453523) (lf 11274616856) (lf 5570453523) (lf 5570453523)) (node (lf 62125695639569) (lf 111063492804620) (lf 62125695639569) (lf 62125695639569)) (node (lf 1126021967331868826) (lf 909818389160312844) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105473) (lf 891816085010481200) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 954848888547246108) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 108864469516336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 134148204101644) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 9002893914660080746552) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 119858310889516) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 828737101985054728) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 9002956945263654748180) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 115455969427538) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 117659421818926) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410416439435) (lf 8559955857719852957704) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 882798990016725028) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (node (lf 59926672416811) (lf 131956025983066) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135158293) (lf 9002902895471056437256) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 91266713255974) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371656237074) (lf 123151745187864) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33538661834789) (lf 891817739512496148) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241820701) (lf 7248150540) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 1098993765584617520) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 783718698971414568) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860077) (lf 945863686705791044) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 846758097833033748) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 8560172059089269456956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 15033172020) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628045) (lf 747672308155727880) (lf 7315628045) (lf 7315628045)) (node (lf 112434676543674628493180980) (lf 882803388063301668) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301739535) (lf 8855193839290336739344) (lf 5301739535) (lf 5301739535)) (node (lf 12617883818) (lf 105012487651336) (lf 12617883818) (lf 12617883818)) (node (lf 134704470204565) (lf 747678904554258444) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245757) (lf 846770192460939306) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838675991) (lf 92369446043676) (lf 5838675991) (lf 5838675991)) (node (lf 1499191) (lf 12818546724) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 103360267517964) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3408153) (lf 7305793456577180106802) (lf 3408153) (lf 3408153))) (node (node (lf 1319063) (lf 123156577386536) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 108858899685446) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 6936804515414115024916) (lf 7315742795) (lf 7315742795)) (node (lf 3490125) (lf 8560181070686570725444) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355786375) (lf 774711505823563816) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 117659958689846) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15101190289) (lf 1044909887320358920) (lf 15101190289) (lf 15101190289)) (node (lf 2023607) (lf 882808885621522468) (lf 2023607) (lf 2023607))) (node (node (lf 26940249612301) (lf 138548129792016) (lf 26940249612301) (lf 26940249612301)) (node (lf 1071961176664260750) (lf 81370235961356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843413) (lf 3221520396) (lf 1843413) (lf 1843413)) (node (lf 2105591) (lf 97863783039024) (lf 2105591) (lf 2105591))) (node (node (lf 10330320810210796666888) (lf 1080949679992504348) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9076653869361651826838) (lf 860285396771553322) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 1044946171204288524) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 7231970454783723536440) (lf 3195173) (lf 3195173))) (node (node (lf 6509830173) (lf 963864884029063212) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182341) (lf 14966161500) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 882786896999645204) (lf 1957999) (lf 1957999)) (node (lf 3490133) (lf 108858899660870) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605869319544422404) (lf 963864889196724268) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218878664843) (lf 15033172040) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361361107) (lf 828737105475076104) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443580601) (lf 1098987168514752548) (lf 16443580601) (lf 16443580601))) (node (node (lf 14161191059) (lf 1134999473395925016) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 12818546700) (lf 1466419) (lf 1466419)) (node (lf 6510321755) (lf 1098969576328445964) (lf 6510321755) (lf 6510321755)) (node (lf 2105597) (lf 1098981670956531760) (lf 2105597) (lf 2105597))) (node (node (lf 14698111123) (lf 8855392004271011168284) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 127556167467056) (lf 138001394393267) (lf 138001394393267)) (node (lf 134155989721284) (lf 846758097832935444) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359023) (lf 9002902921859335503928) (lf 3359023) (lf 3359023))) (node (node (lf 88253503491431971867082756) (lf 1080958476085690412) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035941177349128326) (lf 909801896485683208) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856946281) (lf 1044916484659019796) (lf 62129856946281) (lf 62129856946281)) (node (lf 3514795) (lf 1099005860212703324) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 138550143057966) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053955576127045770) (lf 765686706262540296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 97859890708516) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957195) (lf 79168327057424) (lf 1140957195) (lf 1140957195)) (node (lf 59927477723179) (lf 8265123246295321624660) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135043605) (lf 909801898767892488) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 891803991859052582) (lf 16846119099) (lf 16846119099))) (node (node (lf 117108525670547) (lf 589848) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412517) (lf 105013293449236) (lf 64324987412517) (lf 64324987412517)) (node (lf 778331) (lf 97862709297164) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 127550597431344) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228692) (lf 92363808997416) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723570810909) (lf 1044942878508122180) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807456308923179341512744) (lf 81370034864148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 8560181066288524214332) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 123151745351732) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339946054) (lf 747672312182259720) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104664576213) (lf 1044932977064558628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956871) (lf 95667175669776) (lf 9731956871) (lf 9731956871)) (node (lf 1540269) (lf 891817738707189768) (lf 1540269) (lf 1540269)) (node (lf 12618104422856248672278) (lf 828743699054886924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975676) (lf 801734198334734378) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282159251) (lf 94568469331996) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 7248535588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 891820483057057804) (lf 942181) (lf 942181)) (node (lf 3522841) (lf 891810588928819250) (lf 3522841) (lf 3522841))) (node (node (lf 1269911) (lf 1008898681950765096) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 111057922941002) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 828743701471100948) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 909834884116725828) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 94568939159596) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 954863182198407222) (lf 128105521160329) (lf 128105521160329)) (node (lf 15034073232) (lf 7231925392399170682888) (lf 15034073232) (lf 15034073232)) (node (lf 16577781943) (lf 103361341259812) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035244966473436872712) (lf 783712100156669976) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 26941189365777) (lf 12818186252) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133398278171) (lf 107756703219724) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056439) (lf 891813885987192880) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345582600) (lf 10469572636) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772813337) (lf 909832139498405930) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852597349) (lf 1044950569250865164) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 846777892263657528) (lf 3326245) (lf 3326245))) (node (node (lf 10805813393) (lf 100067101294636) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 1099005865245966440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449731119) (lf 891794096254402580) (lf 7449731119) (lf 7449731119)) (node (lf 3473751) (lf 945866978596896842) (lf 3473751) (lf 3473751)))) (node (node (node (lf 79174032212100) (lf 1135014320024813612) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082649227) (lf 117661569302606) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 846751502910849032) (lf 133605361344659) (lf 133605361344659)) (node (lf 2105529) (lf 1098989367538040868) (lf 2105529) (lf 2105529))) (node (node (lf 14161240211) (lf 11543085080) (lf 14161240211) (lf 14161240211)) (node (lf 102816619585683) (lf 127550328922124) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605909) (lf 909820588183601164) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105569) (lf 107758314094640) (lf 2105569) (lf 2105569))) (node (node (lf 8043618171440365453450) (lf 9298140883638609985564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 891817741525762098) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986798663) (lf 945837291111481364) (lf 7986798663) (lf 7986798663)) (node (lf 3162419) (lf 945857084065988664) (lf 3162419) (lf 3162419))) (node (node (lf 88255274414894044026257412) (lf 8265123224305089069100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 1098953083653816328) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242088) (lf 91262686642212) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3228003))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 954858784151732270) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477237857281687560) (lf 6567707497755597504520) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16175194345) (lf 91265639432228) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 548916) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810658) (lf 123159530176596) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206034056095482002) (lf 7748515291257270468616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 134148203970596) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004465171) (lf 1080958476085461016) (lf 29139004465171) (lf 29139004465171)) (node (lf 1089971177395601554) (lf 134148203995148) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321749) (lf 103358119936012) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 1044943972181000240) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569869) (lf 774711499716657192) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 105015306715186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257831) (lf 6789149498030877360148) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 1044936275868319800) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 12482723892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730061) (lf 882780298319003656) (lf 5033730061) (lf 5033730061)) (node (lf 9224480056519836713138) (lf 111055640854564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020038157) (lf 702640711539064848) (lf 3020038157) (lf 3020038157)) (node (lf 33538393350157) (lf 74773166129160) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443416787) (lf 1044909887320719368) (lf 16443416787) (lf 16443416787)) (node (lf 68727329235005) (lf 9002920926362240368678) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 116558232961156) (lf 15033171992) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339638464533) (lf 12818186276) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827031) (lf 882806686598234124) (lf 1827031) (lf 1827031)) (node (lf 3457297) (lf 7305739413381651562546) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 7896026211044618059816) (lf 270359) (lf 270359)) (node (lf 139100905906333) (lf 909835989198389318) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257833) (lf 6936777493816350752788) (lf 15638257833) (lf 15638257833)) (node (lf 3293511) (lf 1044938474623041596) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 94568939094040) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 1008926169741606964) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040714443) (lf 828737101985349640) (lf 16040714443) (lf 16040714443)) (node (lf 1135041812513980628) (lf 891813885987192868) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222791) (lf 100065222246416) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943849737030778894) (lf 122604674056200) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16577650887) (lf 945837291111350284) (lf 16577650887) (lf 16577650887)) (node (lf 1056887) (lf 93465736871978) (lf 1056887) (lf 1056887))) (node (node (lf 963870385950048390) (lf 9297933718055750565916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107859607) (lf 882810541465698342) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 909835981346619404) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 945853784457363506) (lf 3490077) (lf 3490077))) (node (node (lf 1564823) (lf 95669054717996) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 115461539594322) (lf 1614019) (lf 1614019)) (node (lf 7584194667) (lf 846758099980615700) (lf 7584194667) (lf 7584194667)) (node (lf 3277139) (lf 107759388033092) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271621) (lf 13087637548) (lf 13745036271621) (lf 13745036271621)) (node (lf 1044936279962468488) (lf 123157785346106) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 9002812823478508863496) (lf 1728595) (lf 1728595)) (node (lf 2023657) (lf 1044942872669356068) (lf 2023657) (lf 2023657))) (node (node (lf 1204243) (lf 92362466721816) (lf 1204243) (lf 1204243)) (node (lf 26941055115281) (lf 122608700391436) (lf 26941055115281) (lf 26941055115281)) (node (lf 138003407790235) (lf 127550328438796) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 101162317971504) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 123155772080156) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 105015306240048) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 134148203970572) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 882806688208945208) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 113261241024556) (lf 319523) (lf 319523)) (node (lf 56630687883271) (lf 747672307484426248) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943823) (lf 909808495837659156) (lf 16040943823) (lf 16040943823)) (node (lf 3539291) (lf 1044946171472969802) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 11677532206) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181295691) (lf 7305577260705321746440) (lf 7181295691) (lf 7181295691)) (node (lf 7852679251) (lf 93461709930532) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 589859) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 7453376393276635529224) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599019) (lf 828753594659766310) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801155093) (lf 426008) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 105013292957716) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321693) (lf 115454224236556) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 115454895603760) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280076) (lf 8264916056523206393896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 105015709368376) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781927) (lf 765693307761541140) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 7453367414664683094076) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 14227767348) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628101) (lf 1044909887320260616) (lf 7315628101) (lf 7315628101)) (node (lf 13724936101522781798452) (lf 134148203610148) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1171471) (lf 92368640737296) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 122604673597448) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416773) (lf 9003056017858387312648) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672121417788) (lf 9003056034351061729318) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910035) (lf 1008922871206674456) (lf 1677910035) (lf 1677910035)) (node (lf 64325524299813) (lf 108864469516324) (lf 64325524299813) (lf 64325524299813)) (node (lf 1585320401457348640) (lf 101162317971468) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293461) (lf 9002839868166017318962) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 116559507521576) (lf 188431) (lf 188431)) (node (lf 1135011022429847708) (lf 108858027245638) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16175145129) (lf 8560090972305744085012) (lf 16175145129) (lf 16175145129)) (node (lf 3490121) (lf 9003056046445689634876) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9597689991) (lf 1335320) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 12214403126) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714383) (lf 909801896485978120) (lf 16040714383) (lf 16040714383)) (node (lf 2023667) (lf 1044936275599491108) (lf 2023667) (lf 2023667))) (node (node (lf 26939175854093) (lf 117657408552976) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384938639) (lf 1098983321566609416) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101255893) (lf 1098959680723648524) (lf 15101255893) (lf 15101255893)) (node (lf 974959) (lf 828760191729549360) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 85766739230748) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 105014501408806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 1098987168514752524) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1044932977333436466) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 94562832252972) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 127550328922204) (lf 1613893) (lf 1613893)) (node (lf 7584194605) (lf 7305793440084505690132) (lf 7584194605) (lf 7584194605)) (node (lf 3391829) (lf 1098986069003436100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134926082057) (lf 927848737165393964) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 14227767368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 7748461248061741924360) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105589) (lf 108857825738788) (lf 2105589) (lf 2105589))) (node (node (lf 10134659219) (lf 92363808899096) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 122609103093772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1126021967331803290) (lf 91265639432204) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067569) (lf 103360267518000) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 1134992876326420508) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 111063492804656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 81367081975828) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 891813887463702584) (lf 3244331) (lf 3244331))) (node (node (lf 1400995) (lf 123156845821996) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 846751500762972168) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 1044916484390486036) (lf 16040714415) (lf 16040714415)) (node (lf 3440993) (lf 1098993765584699474) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 119858445107246) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509461643) (lf 666607518889443336) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846332147) (lf 891806189405683748) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 116553870278691) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898341) (lf 131956428636256) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 7748542312855034740744) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 8560118003799113007142) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840614172431630340) (lf 131948911951896) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 909832138022010900) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718556701) (lf 134148203610124) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 127550328897584) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638229) (lf 8855220874082240544808) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 107764958068804) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454243913) (lf 882786895388868628) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178821) (lf 882808888305942588) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 16107044916) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495254456089526340) (lf 6789149491433807593480) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 13724936101521842143284) (lf 891810587452260388) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3154239495) (lf 774698304234946576) (lf 3154239495) (lf 3154239495)) (node (lf 12617883818) (lf 860285394489851912) (lf 12617883818) (lf 12617883818)) (node (lf 1098995421161226388) (lf 765693303332175884) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224719037) (lf 1044928579018031146) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3691175955) (lf 756690504137375772) (lf 3691175955) (lf 3691175955)) (node (lf 31339772796967) (lf 6376095780) (lf 31339772796967) (lf 31339772796967)) (node (lf 2105569) (lf 1044938474622779404) (lf 2105569) (lf 2105569)) (node (lf 3424537) (lf 882803389674061874) (lf 3424537) (lf 3424537))) (node (node (lf 1319055) (lf 131952670539816) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 1098987173548294214) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 7231952420594004721684) (lf 7315742763) (lf 7315742763)) (node (lf 3359055) (lf 891820485607211076) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 123157516910646) (lf 101716168335497) (lf 101716168335497)) (node (lf 16174932113) (lf 74774038839304) (lf 16174932113) (lf 16174932113)) (node (lf 16577880279) (lf 891816085010481188) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 954842291477479440) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1071961176664227982) (lf 12818087948) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034138836) (lf 97859890610188) (lf 15034138836) (lf 15034138836)) (node (lf 2105583) (lf 1098976173398310960) (lf 2105583) (lf 2105583))) (node (node (lf 10330428900450345598996) (lf 1134992876326256668) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653868811560468630) (lf 860288695306485802) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 111057922768908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 7305757431078695960632) (lf 3227941) (lf 3227941))) (node (node (lf 2214797329) (lf 1008900880973856812) (lf 2214797329) (lf 2214797329)) (node (lf 125358554259650) (lf 134148203995228) (lf 125358554259650) (lf 125358554259650)) (node (lf 7584211047) (lf 8560172037099036901396) (lf 7584211047) (lf 7584211047)) (node (lf 3539285) (lf 1098987168514932806) (lf 3539285) (lf 3539285)))) (node (node (node (lf 92918464454791) (lf 963877534184423468) (lf 92918464454791) (lf 92918464454791)) (node (lf 129204361732267) (lf 16107044936) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410819158163) (lf 9002839845076273135624) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007225) (lf 111056849027108) (lf 2007225) (lf 2007225))) (node (node (lf 12013723795) (lf 783720896249823256) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 6376095756) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057755) (lf 93461709930508) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 891820483057057840) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627467) (lf 9298113862040845713436) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 12818677808) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892455) (lf 882786895388770324) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 909828287046959160) (lf 3178801) (lf 3178801))) (node (node (lf 88255274414894044227608610) (lf 1135001672419442732) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575395639430) (lf 74772964802568) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695729) (lf 9003056024455457079316) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539297) (lf 134148204101724) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 12214255668) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 74770012209160) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 101158828245028) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946263563) (lf 9663873040) (lf 1946263563) (lf 1946263563)) (node (lf 59926403964941) (lf 9298140914424935563348) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544200348022960848916) (lf 9002920909869565952008) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298289549712696230074) (lf 9002902911963730853926) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 117108525670533) (lf 13825064984) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987412501) (lf 81371108990996) (lf 64324987412501) (lf 64324987412501)) (node (lf 778327) (lf 1044932977064558604) (lf 778327) (lf 778327)) (node (lf 3293453) (lf 1099005860212703280) (lf 3293453) (lf 3293453))) (node (node (lf 103364831715482) (lf 954855485616848936) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723570745373) (lf 107764958199876) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282128667113555558440) (lf 1044916484390125588) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 9002902924058358759484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 1008919572671742004) (lf 31339370061861) (lf 31339370061861)) (node (lf 12322920488879339945998) (lf 9002758780282980319240) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549861) (lf 97863783039012) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745239183) (lf 783705504831881232) (lf 11745239183) (lf 11745239183)) (node (lf 1433647) (lf 909832137216704520) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 846758097832804364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754468946108) (lf 846770195682263082) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14429642899) (lf 774704902646890524) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 134153237332004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 909834881834975244) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 8560181060790966075442) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 1134999473396187176) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 122609103372362) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 8560117993903508357140) (lf 16846250187) (lf 16846250187)) (node (lf 3490127) (lf 945863680062013508) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 107213926858796) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513416) (lf 12482838586) (lf 101166412513416) (lf 101166412513416)) (node (lf 16107815056) (lf 7305712368694143107080) (lf 16107815056) (lf 16107815056)) (node (lf 16577650871) (lf 1098981670956531748) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035244966473436856328) (lf 10469212184) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 62125695688749) (lf 105015306240012) (lf 62125695688749) (lf 62125695688749)) (node (lf 104576584825608357357961242) (lf 108856349065228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 909828284765110320) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 113260167282716) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 105014769713194) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 115455969345548) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 9002857885863061717048) (lf 3162407) (lf 3162407))) (node (node (lf 15100813469) (lf 7896026213243641315372) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 134153237332076) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 8560181044298291658772) (lf 16175194347) (lf 16175194347)) (node (lf 3539287) (lf 945866979670638666) (lf 3539287) (lf 3539287)))) (node (node (node (lf 756683911430455428) (lf 11678277678) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 123159127523406) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056162730178) (lf 8560136001704948105224) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1908921) (lf 115454895603748) (lf 1908921) (lf 1908921))) (node (node (lf 14161436819) (lf 94562832187416) (lf 14161436819) (lf 14161436819)) (node (lf 133603213631667) (lf 12818677772) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398294557) (lf 93465736462348) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952545) (lf 1044942872669356080) (lf 17248952545) (lf 17248952545))) (node (node (lf 1286173) (lf 8855446047466539712540) (lf 1286173) (lf 1286173)) (node (lf 138001260044443) (lf 909832140035276850) (lf 138001260044443) (lf 138001260044443)) (node (lf 6912794663) (lf 81370034765844) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 9002956965054864048184) (lf 3277107) (lf 3277107))) (node (node (lf 1368103) (lf 9298140892434703007788) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 666607514057605128) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577312605488510992432) (lf 828753594659684388) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3260771))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 1008901980485484590) (lf 56628003266567) (lf 56628003266567)) (node (lf 1477237857281671176) (lf 6789068426640514777096) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 17248952553) (lf 1044926379994693668) (lf 17248952553) (lf 17248952553))) (node (node (lf 2885787659) (lf 116553870114851) (lf 2885787659) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 131955623329876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 882780299929878536) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 127550597431332) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496389) (lf 1135001672419213336) (lf 15944596496389) (lf 15944596496389)) (node (lf 1089973376418857106) (lf 105013292859412) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057749) (lf 107756703318028) (lf 68725987057749) (lf 68725987057749)) (node (lf 3260675) (lf 108858899480624) (lf 3260675) (lf 3260675))) (node (node (lf 85835946946058649289785356) (lf 7600833269868454576168) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 1098983324385181746) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 8560036929110215540756) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 9003056044246666379320) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 954865381221548084) (lf 1384489) (lf 1384489)) (node (lf 7315628107) (lf 891787497707962376) (lf 7315628107) (lf 7315628107)) (node (lf 2007157) (lf 6174408740) (lf 2007157) (lf 2007157))) (node (node (lf 1946263557) (lf 6346436645261274316816) (lf 1946263557) (lf 1946263557)) (node (lf 59927477755949) (lf 860268901815189512) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295916693) (lf 74774039199752) (lf 14295916693) (lf 14295916693)) (node (lf 68726792364093) (lf 1044926379995136038) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 954848892909928580) (lf 16107044888) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 64325255864357) (lf 105015306240036) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827023) (lf 945857082320945164) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 828760194145517618) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 102265856147496) (lf 270351) (lf 270351)) (node (lf 103916332482716) (lf 945864786217418822) (lf 103916332482716) (lf 103916332482716)) (node (lf 16175145189) (lf 7231925398996240449556) (lf 16175145189) (lf 16175145189)) (node (lf 3342663) (lf 103361341521980) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 107213926793240) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 1080987063388209204) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197967) (lf 846751500763267080) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 909828284765110308) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 102264245534736) (lf 13892968591) (lf 13892968591)) (node (lf 96218744414351) (lf 1044940126038065160) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430036119) (lf 81370034634764) (lf 14430036119) (lf 14430036119)) (node (lf 1056879) (lf 1044928579286925354) (lf 1056879) (lf 1056879))) (node (node (lf 13745439023113) (lf 783712100559470620) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 945860936248999974) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 108857825738764) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1044932977064902706) (lf 3522845) (lf 3522845))) (node (node (lf 1564815) (lf 9297942734051098345516) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 115455969452114) (lf 1630403) (lf 1630403)) (node (lf 8389501035) (lf 8560136008302017871892) (lf 8389501035) (lf 8389501035)) (node (lf 3293523) (lf 1098986069003305028) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541666230281) (lf 94568939323436) (lf 22541666230281) (lf 22541666230281)) (node (lf 127555698237576) (lf 131953878499386) (lf 127555698237576) (lf 127555698237576)) (node (lf 50033618231379) (lf 6936804508817045258248) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577798329) (lf 107759387836452) (lf 16577798329) (lf 16577798329))) (node (node (lf 3422724115) (lf 819747494782369816) (lf 3422724115) (lf 3422724115)) (node (lf 62125695672361) (lf 108864469516300) (lf 62125695672361) (lf 62125695672361)) (node (lf 1126021967331868874) (lf 7248052236) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1958079) (lf 1098979471933243440) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 131951865233436) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 105015708942384) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 127550597431308) (lf 7852564549) (lf 7852564549)) (node (lf 3424553) (lf 8560172056890246201400) (lf 3424553) (lf 3424553))) (node (node (lf 352291) (lf 116559775957036) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 765686706262343688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 9002920916466635718676) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 1098989367538319434) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 113261375242286) (lf 96218610196615) (lf 96218610196615)) (node (lf 7181393995) (lf 7453151213295266594824) (lf 7181393995) (lf 7181393995)) (node (lf 7852679219) (lf 828755793682972708) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 1335368) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 138552827412566) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135158341) (lf 891787499184635912) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 846767993437683750) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 4832264216) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579221) (lf 860285395295158292) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057693) (lf 6174408716) (lf 68725987057693) (lf 68725987057693)) (node (lf 3350935) (lf 1044950569250865200) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 783718697629237288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 891820491177246788) (lf 68723570860085) (lf 68723570860085)) (node (lf 15503777959) (lf 801722100888240148) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 7748515319844572790844) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 14362001460) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241689613) (lf 74774038741000) (lf 6241689613) (lf 6241689613)) (node (lf 13724936101522781667380) (lf 828760191729549348) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1140973575) (lf 756683907067609104) (lf 1140973575) (lf 1140973575)) (node (lf 59926403915789) (lf 860278797419986952) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295802005) (lf 1098953083654602760) (lf 14295802005) (lf 14295802005)) (node (lf 114852565098911132447113276) (lf 1098969576329019430) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910023) (lf 1135039055815114776) (lf 1677910023) (lf 1677910023)) (node (lf 64325524299797) (lf 111063492804644) (lf 64325524299797) (lf 64325524299797)) (node (lf 12987084341976450695200) (lf 1098979471933243404) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326229) (lf 846774592655032370) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 117659019165736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 138551150084252) (lf 1044943978019749958) (lf 138551150084252) (lf 138551150084252)) (node (lf 1080992019110461608) (lf 801722104780570644) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3539273) (lf 1098981670956924988) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10134560903) (lf 878296495806578716) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 113261912113206) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 945830694041813000) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023655) (lf 101162317971492) (lf 2023655) (lf 2023655))) (node (node (lf 26939175854089) (lf 123154966773776) (lf 26939175854089) (lf 26939175854089)) (node (lf 855780147877691534) (lf 1099000913752653832) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761493) (lf 91262015537164) (lf 1761493) (lf 1761493)) (node (lf 115457138689183988937637950) (lf 846774590507466800) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31338296188937) (lf 981870486713958428) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653869361651925158) (lf 1098983323579875366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 945866977925742604) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 9003056040948131495986) (lf 3522847) (lf 3522847))) (node (node (lf 2214830105) (lf 927836086473228332) (lf 2214830105) (lf 2214830105)) (node (lf 5704851525) (lf 12818677852) (lf 5704851525) (lf 5704851525)) (node (lf 8389500973) (lf 7453367392674450538516) (lf 8389500973) (lf 8389500973)) (node (lf 3424597) (lf 909835982554611782) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79790579942186610048679940) (lf 954857689941966892) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 14362001480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 828737104401334280) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248985273) (lf 1044943972181000228) (lf 17248985273) (lf 17248985273))) (node (node (lf 10403094675) (lf 954855485616750616) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795094032) (lf 115461539381260) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956382669815962) (lf 1044926379994693644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 1044938474622779440) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 8043735265026314502172) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 115461539381296) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241477) (lf 801722100888141844) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 8560181064089500958776) (lf 3309867) (lf 3309867))) (node (node (lf 1466531) (lf 131952938975276) (lf 1466531) (lf 1466531)) (node (lf 1035945575865442498) (lf 882780298318807048) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8855513644349823500462) (lf 81371108966420) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473761) (lf 9003056058540317540434) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 123156980039726) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 9002677715489687502856) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 1044928579017981988) (lf 16443662547) (lf 16443662547))) (node (node (lf 909820593553129611) (lf 131952334995528) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 24741897609229) (lf 138553498501216) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 909801897694150664) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 7231970444888118886438) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980840616371454885892) (lf 12214255640) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299827) (lf 81370236551188) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369885) (lf 828760191729549324) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 7248511024) (lf 3293449) (lf 3293449))) (node (node (lf 846764701413228692) (lf 819747494782468136) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 33538661785629) (lf 107758515617860) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129453998121) (lf 891794094777827348) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 9002893916859104002108) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 16912449588) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495254456089477132) (lf 747672311108517896) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16980549875) (lf 909824986230177828) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301985295) (lf 94567664025616) (lf 5301985295) (lf 5301985295)) (node (lf 1417386) (lf 860288693024784392) (lf 1417386) (lf 1417386)) (node (lf 1761367) (lf 81367081844748) (lf 1761367) (lf 1761367)) (node (lf 140754468946164) (lf 93465736511530) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5838659591) (lf 7822176177757792567324) (lf 5838659591) (lf 5838659591)) (node (lf 65424767508531) (lf 127556167467044) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843361) (lf 103361341259788) (lf 1843361) (lf 1843361)) (node (lf 3473689) (lf 8560172053591711318066) (lf 3473689) (lf 3473689))) (node (node (lf 1564833) (lf 138549740404776) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 111057050501194) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 7305739396888977145876) (lf 7181262891) (lf 7181262891)) (node (lf 3408207) (lf 9002902928456405270596) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 783720904101576748) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 131953610063926) (lf 128105521160359) (lf 128105521160359)) (node (lf 16175079569) (lf 1098953083654111240) (lf 16175079569) (lf 16175079569)) (node (lf 16577880247) (lf 103360267517988) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244958226898321416) (lf 756690501989793816) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8781505959233624260750) (lf 6375637004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 101158828146700) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 846777889042399280) (lf 2105567) (lf 2105567))) (node (node (lf 10330428896601853558792) (lf 100066027552796) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 882810541734133802) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 1098989367538040844) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 846777891189915704) (lf 3260709) (lf 3260709))) (node (node (lf 6509830169) (lf 1080958476085526572) (lf 6509830169) (lf 6509830169)) (node (lf 116561454579844) (lf 127556167499880) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584211023) (lf 882786898073387028) (lf 7584211023) (lf 7584211023)) (node (lf 3359063) (lf 1044943972449714246) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92918464454789) (lf 981891932693938220) (lf 92918464454789) (lf 92918464454789)) (node (lf 102815948431499) (lf 16912449608) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361377491) (lf 7231970428395444469768) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105577) (lf 1044946171204288548) (lf 2105577) (lf 2105577))) (node (node (lf 14161207443) (lf 94561490010136) (lf 14161207443) (lf 14161207443)) (node (lf 63225878470707) (lf 14966030348) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555816989) (lf 882798990016725004) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050849) (lf 909834881834975280) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111115) (lf 8265123215508996046876) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 134153237332016) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274567) (lf 891794094777729044) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 9002920936257845018680) (lf 3211569) (lf 3211569))) (node (node (lf 88255274378863047984037892) (lf 9298086849239174463532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 1044909887320064008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186161) (lf 1098959680724369428) (lf 70926084186161) (lf 70926084186161)) (node (lf 3162467) (lf 1099005860212736104) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335443) (lf 3277173) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447522) (lf 954863182198259764) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8634058124478159274122) (lf 801715503818375176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 103358119936036) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957189) (lf 954842291477086224) (lf 1140957189) (lf 1140957189)) (node (lf 33538393350181) (lf 8855446081551400173658) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308438262509879316) (lf 945830694713180168) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 7748542329347709157414) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 14227767320) (lf 85771907383428) (lf 85771907383428)) (node (lf 33538930286629) (lf 1098983322371915796) (lf 33538930286629) (lf 33538930286629)) (node (lf 778319) (lf 97863783038988) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 134148204101680) (lf 3375377) (lf 3375377))) (node (node (lf 103364630364308) (lf 1008898681950601256) (lf 103364630364308) (lf 103364630364308)) (node (lf 103916399599773) (lf 107759388057668) (lf 103916399599773) (lf 103916399599773)) (node (lf 13282160193960348811304) (lf 81371108605972) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3162439) (lf 909830484996472892) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 756694357259911184) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 1008922871206674484) (lf 26940786647049) (lf 26940786647049)) (node (lf 12322920488879339913230) (lf 765686710691774472) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549845) (lf 1098976173398310948) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892722831) (lf 8855220860888101011472) (lf 13892722831) (lf 13892722831)) (node (lf 26941189349415) (lf 945830694914506760) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134471) (lf 882786895388639244) (lf 14430134471) (lf 14430134471)) (node (lf 139105000128700) (lf 882798992701292586) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12282159239) (lf 7822194192156302082076) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 105014500917286) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 107758314094604) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 9002902918560800620594) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 9298086847040151207976) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 115455097012306) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 828743702544842772) (lf 16846250155) (lf 16846250155)) (node (lf 3539279) (lf 8560235113882099269700) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122313) (lf 11543085091) (lf 1122313) (lf 1122313)) (node (lf 127555698237606) (lf 116560715481146) (lf 127555698237606) (lf 127555698237606)) (node (lf 131956429406352) (lf 801715506637062152) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577896681) (lf 891820483057057828) (lf 16577896681) (lf 16577896681))) (node (node (lf 9731956873) (lf 85766739034136) (lf 9731956873) (lf 9731956873)) (node (lf 26941189333009) (lf 105015977410572) (lf 26941189333009) (lf 26941189333009)) (node (lf 104576584825608357357895706) (lf 111055640756236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 945857082320945200) (lf 2056383) (lf 2056383))) (node (node (lf 1946378259) (lf 116558702215196) (lf 1946378259) (lf 1946378259)) (node (lf 31339638497305) (lf 1044940128319766570) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047258149) (lf 1098993765584617484) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 7305793459875714990136) (lf 3211559) (lf 3211559))) (node (node (lf 15100813457) (lf 9297978762848117375020) (lf 15100813457) (lf 15100813457)) (node (lf 47834058006599) (lf 134148204101727) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194343) (lf 891794097328144404) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 1044946171204436042) (lf 3359067) (lf 3359067)))) (node (node (node (lf 92368171745412) (lf 100066497314868) (lf 92368171745412) (lf 92368171745412)) (node (lf 129204361715851) (lf 138552290541646) (lf 129204361715851) (lf 129204361715851)) (node (lf 8043744303020015894674) (lf 846751503984590856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153056760913526968) (lf 1098993765584617508) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 7748434236364146507923) (lf 927836086473162776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 7248535564) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 1098971775351734284) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 107759387836464) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 6420241649148895789096) (lf 33537050976269) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 945860937054306354) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040927463) (lf 1044916484390027284) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 1044936275599786040) (lf 3359031) (lf 3359031))) (node (node (lf 30239724216359) (lf 8855446056262632734764) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 6124985639985762959368) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132323242032) (lf 846767993437601828) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3309923))))) (node (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 100067235512366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 6936642379230459625480) (lf 1663051) (lf 1663051)) (node (lf 140753663541480) (lf 91266713174052) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033271307) (lf 12215148598) (lf 5033271307) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 138552693194836) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 882780301003620360) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 1099005860212703268) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004497941) (lf 95661001654296) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061901273685835922) (lf 860278798225293332) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555767837) (lf 108856349163532) (lf 53332555767837) (lf 53332555767837)) (node (lf 3285391) (lf 1098987168514752560) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 7822194198753371848744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 882810542673657912) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 765693303735009300) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 1098979471933669432) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 589876) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241738765) (lf 909801896485879816) (lf 6241738765) (lf 6241738765)) (node (lf 68727329169461) (lf 127550328537124) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3020136461) (lf 6420223621556246741008) (lf 3020136461) (lf 3020136461)) (node (lf 59926672416781) (lf 1004384089891045384) (lf 59926672416781) (lf 59926672416781)) (node (lf 117112149942421) (lf 1098953083654471688) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672658419804) (lf 91266713616422) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 116558702747780) (lf 16912449560) (lf 116558702747780) (lf 116558702747780)) (node (lf 64325255864341) (lf 105015708942372) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843297) (lf 101161244229644) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 8560118010396182773810) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 11274879016) (lf 221207) (lf 221207)) (node (lf 138551150198956) (lf 945864779774967878) (lf 138551150198956) (lf 138551150198956)) (node (lf 132506789388457) (lf 7305712375291212873748) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375433) (lf 1098981670956793916) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4765048839) (lf 10939170840) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061833) (lf 1135030259721961524) (lf 31339370061833) (lf 31339370061833)) (node (lf 16040714439) (lf 882780298319101960) (lf 16040714439) (lf 16040714439)) (node (lf 7986896951) (lf 945857082320945188) (lf 7986896951) (lf 7986896951))) (node (node (lf 7600842263877932630150) (lf 9664266256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 105012488142856) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 1044916484389896204) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007735) (lf 9003056036550084984874) (lf 1007735) (lf 1007735))) (node (node (lf 31337759301641) (lf 95667980976156) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617327796375) (lf 105014501277734) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 1044943972181000204) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 97863783383090) (lf 3359007) (lf 3359007))) (node (node (lf 1826959) (lf 819749693805723692) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 1098993770618060882) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 846758101054357524) (lf 8389533805) (lf 8389533805)) (node (lf 3342675) (lf 1044942872938086468) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40133852274697) (lf 107213927022636) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 7231952413996934955016) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023609) (lf 1098986069003108388) (lf 2023609) (lf 2023609))) (node (node (lf 5570207763) (lf 837761893560287256) (lf 5570207763) (lf 5570207763)) (node (lf 62125695672337) (lf 108858027065356) (lf 62125695672337) (lf 62125695672337)) (node (lf 999919527894007962) (lf 134148203511820) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445859000902036996286) (lf 882808885621522480) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 138548935098396) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665770) (lf 107764957872176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564517) (lf 1099005860212703244) (lf 7852564517) (lf 7852564517)) (node (lf 3457321) (lf 882806689282687032) (lf 3457321) (lf 3457321))) (node (node (lf 417827) (lf 117659287601196) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 74770012012552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 945837291782946836) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 1044950569250947154) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 116559910174766) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107521035) (lf 666607517815701512) (lf 6107521035) (lf 6107521035)) (node (lf 7718199347) (lf 846770192460890148) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 16107462768) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131661) (lf 123159932829786) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 891787500258377736) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 1044926379994775590) (lf 16980598971) (lf 16980598971))) (node (node (lf 83417800140907063963435012) (lf 119852807651352) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325255864371) (lf 882810540257738772) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369941) (lf 127550328537100) (lf 8389369941) (lf 8389369941)) (node (lf 3408135) (lf 115455969345584) (lf 3408135) (lf 3408135))) (node (node (lf 85837127663781805736230924) (lf 95668786282536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064438813) (lf 909834889686761540) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870068535266164902) (lf 828743699055116308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 882808887232200764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 14630469684) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315431437) (lf 1098953083654012936) (lf 7315431437) (lf 7315431437)) (node (lf 13724904574675183108148) (lf 846774590507466788) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3154255887) (lf 7822176171160722800656) (lf 3154255887) (lf 3154255887)) (node (lf 59927477723149) (lf 860280996443275272) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416725) (lf 81366276538380) (lf 16443416725) (lf 16443416725)) (node (lf 114852675792886373586534460) (lf 801734195516145706) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3691192343) (lf 756690502795198492) (lf 3691192343) (lf 3691192343)) (node (lf 64324987297813) (lf 115461539381284) (lf 64324987297813) (lf 64324987297813)) (node (lf 12987084341976450695200) (lf 882808885621522444) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375385) (lf 9002857882564526833714) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 119858042454056) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 108864469827654) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 9002812830075578630164) (lf 1925227) (lf 1925227)) (node (lf 3391821) (lf 891820484533469252) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 116560447045686) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16175079631) (lf 74772965097480) (lf 16175079631) (lf 16175079631)) (node (lf 2023639) (lf 1098979471933243428) (lf 2023639) (lf 2023639))) (node (node (lf 26939175837705) (lf 131951059927056) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664260774) (lf 105013292728332) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843415) (lf 93461307228172) (lf 1843415) (lf 1843415)) (node (lf 2105595) (lf 882803388063301680) (lf 2105595) (lf 2105595))) (node (node (lf 84626873552489231146975240) (lf 1008892084880834588) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9076653869361651925142) (lf 105014769352746) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 111056849027084) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1098976173398786098) (lf 3178789) (lf 3178789))) (node (node (lf 2214830097) (lf 954857684640104492) (lf 2214830097) (lf 2214830097)) (node (lf 97926681115941660810297348) (lf 7248535644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016824881924623630630956) (lf 7748515297854340235284) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473749) (lf 1044943972181180486) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605864921497911300) (lf 954870334929666092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 14630469704) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953392339) (lf 8560117987306438590472) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007273) (lf 108858899480612) (lf 2007273) (lf 2007273))) (node (node (lf 12013707411) (lf 1008898681950502936) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914660876304) (lf 115455096930316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332555817045) (lf 91266713174028) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969249) (lf 103361341259824) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 8265096193911231774748) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 12818546736) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443547845) (lf 828743699055018004) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 891813888537444408) (lf 3326251) (lf 3326251))) (node (node (lf 29140078370853) (lf 138550008840236) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583311200390) (lf 891787497707765768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 1098959680724238356) (lf 1974385) (lf 1974385)) (node (lf 3490145) (lf 127550597431388) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 131953073193006) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 747672307484622856) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 93465736462372) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 774698303697911824) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964965) (lf 138554572243056) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 8560199052099731406856) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 8560172046994641551398) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371656237060) (lf 12482723864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 1044940126843371540) (lf 29140480991253) (lf 29140480991253)) (node (lf 794719) (lf 846774590507466764) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 134148203970608) (lf 3326217) (lf 3326217))) (node (node (lf 87971467575444) (lf 11274715176) (lf 87971467575444) (lf 87971467575444)) (node (lf 68723570810925) (lf 122608700588100) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282160193960349040680) (lf 945837291111579668) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260741) (lf 891816086486958140) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 116553870278708) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 8560036922513145774088) (lf 1695823) (lf 1695823)) (node (lf 16443662549) (lf 97862709297188) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956875) (lf 774698305577123856) (lf 9731956875) (lf 9731956875)) (node (lf 12617883818) (lf 882810539452432392) (lf 12617883818) (lf 12617883818)) (node (lf 12617996332616565440534) (lf 801722100888010764) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153060609606975676) (lf 1098971775351783466) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5838921751) (lf 774704901304713244) (lf 5838921751) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 12818677796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 843877) (lf 1098981670956531724) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 9002893911361545863218) (lf 3490073) (lf 3490073))) (node (node (lf 1826977) (lf 954855485617012776) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 111063493083210) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 7748461254658811691028) (lf 16040943819) (lf 16040943819)) (node (lf 3440975) (lf 909834883042984004) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 878297596391964716) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 138550679928886) (lf 128104447402121) (lf 128104447402121)) (node (lf 16107962574) (lf 6789203534629336137736) (lf 16107962574) (lf 16107962574)) (node (lf 16577781975) (lf 1044938474622779428) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244966473436872716) (lf 774704900767711256) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 26941189365801) (lf 105014769303564) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133398278219) (lf 103358119837708) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 882806686598234160) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598984) (lf 102265050841116) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772813353) (lf 891817740988891178) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315726437) (lf 115454895603724) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 8560136028093227171896) (lf 3309861) (lf 3309861))) (node (node (lf 6509830161) (lf 1135001672419278892) (lf 6509830161) (lf 6509830161)) (node (lf 125357547602052) (lf 127550597431391) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584210991) (lf 9002893894868871446548) (lf 7584210991) (lf 7584210991)) (node (lf 3424599) (lf 9003056051943247773766) (lf 3424599) (lf 3424599)))) (node (node (node (lf 756683911430455428) (lf 1135001675037114412) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167038635) (lf 116562057658446) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605092909203) (lf 7305757404690416893960) (lf 133605092909203) (lf 133605092909203)) (node (lf 17248886969) (lf 111057922768932) (lf 17248886969) (lf 17248886969))) (node (node (lf 12013756563) (lf 819749693805658136) (lf 12013756563) (lf 12013756563)) (node (lf 92487031301390908245950482) (lf 127556167467020) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241869909) (lf 891806189405683724) (lf 6241869909) (lf 6241869909)) (node (lf 2105585) (lf 945863679390810160) (lf 2105585) (lf 2105585))) (node (node (lf 14698373275) (lf 8855419025868775440412) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 882810542271004722) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 909808493555646484) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 945857082992246840) (lf 3244337) (lf 3244337))) (node (node (lf 88255274414891845003001860) (lf 9298122878036193493036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 74774038544392) (lf 57729259987013) (lf 57729259987013)) (node (lf 70926084153393) (lf 765703198936973348) (lf 70926084153393) (lf 70926084153393)) (lf 3195235)))) (node (node (node (node (lf 1597587) (lf 3309941) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1008906378532012084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738821) (lf 828737101985251336) (lf 6241738821) (lf 6241738821)) (node (lf 16846315699) (lf 107756703318052) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 702640710196887568) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 9298240000213807661152) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509764628) (lf 945830695786921992) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329366109) (lf 909818390368567334) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 954848892909928580) (lf 14362001432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538930286613) (lf 105014500835364) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843423) (lf 1098976173398310924) (lf 1843423) (lf 1843423)) (node (lf 3408145) (lf 6936804531906789441586) (lf 3408145) (lf 3408145))) (node (node (lf 103364831715476) (lf 100066832859176) (lf 103364831715476) (lf 103364831715476)) (node (lf 139100906021037) (lf 122608700719172) (lf 139100906021037) (lf 139100906021037)) (node (lf 13282160193960214593576) (lf 1098959680723877908) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211591) (lf 909830486070214716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 107762072748165) (lf 774708755769425936) (lf 107762072748165) (lf 107762072748165)) (node (lf 57727649128485) (lf 1080980466318344244) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644899552838074382) (lf 9002776794681489833992) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443547861) (lf 846777889042399268) (lf 16443547861) (lf 16443547861))) (node (node (lf 11745222795) (lf 9664102416) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 105012488011784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577650899) (lf 891794094777597964) (lf 16577650899) (lf 16577650899)) (node (lf 140754468896956) (lf 891806191956049962) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14429642887) (lf 8043555121041219354652) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957911) (lf 860285396503117862) (lf 101717107957911) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 1044942872669356044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 909824987438334002) (lf 3440925) (lf 3440925))) (node (node (lf 1826971) (lf 9298122875837170237480) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 1044950575089516626) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 9002839851673342902292) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 9002956971651933814852) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541666164743) (lf 11544059948) (lf 22541666164743) (lf 22541666164743)) (node (lf 127554691580040) (lf 117660227125306) (lf 127554691580040) (lf 127554691580040)) (node (lf 131956429406352) (lf 8560090965708674318344) (lf 131956429406352) (lf 131956429406352)) (node (lf 2023669) (lf 945863679390810148) (lf 2023669) (lf 2023669))) (node (node (lf 10805715081) (lf 1008892084880637976) (lf 10805715081) (lf 10805715081)) (node (lf 62125695688745) (lf 107764957872140) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003407855819) (lf 115454224138252) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 101161244229680) (lf 2023663) (lf 2023663))) (node (node (lf 1946378251) (lf 117658213859356) (lf 1946378251) (lf 1946378251)) (node (lf 12416639145) (lf 105014769844266) (lf 12416639145) (lf 12416639145)) (node (lf 7852630117) (lf 127550328897548) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 7453367412465659838520) (lf 3227943) (lf 3227943))) (node (node (lf 123156108116112) (lf 102266124582956) (lf 123156108116112) (lf 123156108116112)) (node (lf 56630151028807) (lf 666607512983797768) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194319) (lf 9002902902068126203924) (lf 16175194319) (lf 16175194319)) (node (lf 3391835) (lf 111057922916426) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92368641532038) (lf 426019) (lf 92368641532038) (lf 92368641532038)) (node (lf 129205167022219) (lf 117661971955796) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929188018558074372242) (lf 9002857859474782650376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 127550328897572) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 954857684640038936) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 14966161420) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869853) (lf 97859890708492) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 1098986069003108400) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 774711498374479912) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 105015306584114) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577798375) (lf 81371108507668) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 101162318266424) (lf 3408183) (lf 3408183))) (node (node (lf 56627600613383) (lf 9298167914032467279916) (lf 56627600613383) (lf 56627600613383)) (node (lf 1477237857281687620) (lf 6272559592575707807752) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 13577380161132323209264) (lf 882796790993436708) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p32606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc1a7430783da0c1a180c1ed06010c160f68304851307ac14443f5878a0fd21f8c3c507e10fb61e283ec87df0f141f74419878e106220dc3c7083512061e4848089db148427644e98a4213a2273c52109cd13ae29084eaa00b0f1c80250cb8792432a85ac1eb2169067e0f6819ea0930edc824502f83d240ba3e1c03d0f8543f60a990fb8fd61cce412873285a3086c110858705a101de16680c3017601da87cc035079d1d9641287648f0320943c050f780a6072287ac5e10c0d43ce0b58194a1e318bc1e78799103d43be2c585830cf943b606180bf00410f3e1dd83cea1d73664775817d1a1943a617182e5119d439e48c8a4b06b6269a23fc3c908fd43961dc80bb2065438e0b081889f7712447dd50e182ea02dc0e4474583a21fcc0c487910e89437e0b2868708ca136a1bfc68f06fd430e8618e5f1ae6122c73045318a2e14c21ecc03b07b143762ee85db0aa5436e28b81d10a0e14b27f5ca85151611945484fc59bde3f142478feaa1b31b4436c86b4a14b0eec01a8113214a0f3a23fc62108fd435e37986b69f4337247d0848f1f2911fe07d847ea1ab0f1c2df855287030ed41c0476f8f1e1dba869d0c9219943460098076a19f1b4c35d50cd809e0882865c5210a4611ea864c58b0b0e1b9a17bc1e705ed0abe15282af19a1431e1e480f108fd43163478380a187430c6bc84871af5430e24a848f1cf541be379906ea1830f2423f4807900e1c563f28714a17f0f142c083f0a17b07a42c1821ca17702bc16050b98a7e082438687fe87070ed41c150b7876a1a3c1c150b58b7e024c14342d387720b4a38cc0850b6602a438c826ca167156c2cd50b1859e42b62f485e50aa509b60f2808504d934ee69d90ad1a7a10846b050ad9a7642b420f8d40a15f0ff42ad83cea15b109469dcd531a9e10ac69d47198ed21c62855c3b50c26185c1c250a9884e108c7e150a783ca022413647998fca1e62395c7e50e5542963cd872d8f1e1cb2851cc9d194e1234642500f885610b45fb47718ee2125c2458ca08ee332742488ca68ed7152c2a6869a8e4716348074647821a0622099c1d70dde145c2eb83b3015e0d8c3f387ed106e205c3a38771106a1c8c40a90a30582035c06c85fd0bfe099c2bb8043010a00942d9855704da1db43b587e510461c243fc875f000a14fc10481330c8e06b4366815b0cfe0e0a851c5d707660b8405782bea1431bac34185c709fa1aac2fe882d105e204284fc5170dde14ba84ec7690e9d426e84086f10dcd19de33286770dcd1de64138778a133172c2e389fea12f0b7c45c5095a12a159c2b18fcaa12b39942af8e66a12703ec241433987620ce2848c7130f29423e1e28055018a0fd2846c33d201d422e0b68169082d422641b8770a10f145c2978187210b1fa4841c82f0e79420634586890aa541fe2db85ec843f07a410f500f83d2403a00cc5bb0832105400c86910aa541f634686baa0f7058c26e50798bae0b7c2ff50778d2211c4274507587461af23f7c7f10fdd41ce343816506d141c61da869720df176c373506d8a420ed434c86e687af00f41eb506b8c7a1ae20cfc62101f60c0a0cec19d035e067a834c55d03ed419e0fa906580de418e3a8871390521c4a830c32b055607e282fc8010b35417634786e6a0b71bcc35a50598d1a1ad282bc24503e941562a3854107e1414e34f84970c6141460f0802f055a07e2827c3730391202e411880aa09b0cac825c6a10c61412632d8141069d411e2f7845a8037006c00483d6a08b187c34c8304a08712440738114a083159c19781f8a07f07440d6852d0e8e20dc3f3503d822a40ee3aa8729901a1ca281cc65d0cd21b9a81bc4af024140d60d981b105a61b7c1a850338bc20b4a093c68d09d10486093800b0241020604082a1053e2fda040cbe1054e30b203fc081000e01fa818c6630cea1b9a815c3c7205540be2c182550686015c110502da04a0472815c5bf01261062812c0ed01d60722803c56d1d091e8e1dc82d08d7f14942f5844c8d7b1af436786be8ec707b4803470d8e1a1d8a3cec7e50f451bfe37f879c8f870f0c8124769904e1da2383c7070f85200e2ba83e48e071c0c401477b8e0e1dea3cfc7030f3d40a61e184ad07a91d76414875ca04b15bc8125027878615b41eb502589620f62166c3b90599408e256902187860f6280fccd90ada338a3adc8270eb540761e183d6a037208c3b5501981b6405e3f69015902e1c8a09fc13b027e0082809c13d02720082808c68d02da13a2807c05b044140363c388371055402e0398075004133ce67d8cf3055a3ad267dc2a1053e0a3467d4e0b99a238a414d8e0aa0133a2471582a719cd298615682a11a2513be8048a61071227a427789ea94c3298c2778a60a01327941c48a5ca00f03bc30b8302a00b05a40b6841a9ee740147b9842f1ebd401621484231ecd400e0d981bb0335400624984871ef53ffe7ff8d35085a3e927ffc42f085634c20fac1e103e93fee0f4854d05f6088a795cf2b1ff63ffc72d830b1e5d3cae795832106120c7471e4ffd9ffa0c8418e8e2a9fff0c3c1928e2e9ff73fec795cf2b062a0cac7164f2b9c9e0c447954ffd9c360cac7724ffb9c7e3c7c18c8f5a9ff3014c02b81c89fef3fdc7fc8025005232ba7fccff717f600bc5ef4ff7804e00b40198be085330a6415282ab1c15) (ReplayFast.packedGroup 6 0xbcc19c87850d9946ce24184b2a1771bb485d51b1818a0b4a8d7c649067146b6009811ca2b345643db452f8a1a14ba8d5c2710f4546a61d787870e160da409482f1069d469e381874ca347082c16782cd0dbe468a8d2c20b05a6468e0e08350a34307f41ab8e8aa33f09bc86fc0c521bd44e6384876c8207040c89c519d86b2454a8cdd0250245466601c906f0041465e858852ca32b00ec1ea517383a204248b990daa32705b40cd519181de048a8c4c2752311457e8af843a830f04240c3518f8fbe1fa28c6c0b101ad462e8a283cea3130be401051878fde14b20b3c16702d2402a3bdc12d02560bdc3bd870486d705841b5518582ce05a4010436b87260daa8c1c12f02ad460630a90c6a2ff0f6c226517d83f60d428bdc7df0f6945e68a680d8a2ef05ac85b51758a6245ce87d8158a2e312bc091516f81e21294091516d9a1a341420f8d08a2d7194c37351698812459e2ec843a8c37186c37342bf8bb20afa8b2c59b22c71c0c3a8516180a201e277ad161085a109c77a51619df2108c784515fa20e035a8aec7eb0f52100a89ac3932269205e3f687ff202a1f9c84482e9015e175c83c881704720362099c2e102650dae342836aa2b715bc81051598fae12ea8abc06701b1455635588330fde14a28a9c1d700ce454629890fb02ad453e16682d30bca0a1a8a6c7330e41452e0b091498316451e84187e90a5545163ac879aa287019c06d9141a02e14c289fc6870812137289ed01306a144ee05a843ca27305740c4513787ba192409b84baa26b058428681d10fd2420c050818aa233175488c51338a8a0c0a898c0bb225f09bc3d1512d82ca1a1c1b5512b82ca1372894c2890569449e027821ea24b1bb428485cd2175448e2c1821ea22344440a8512182da13aa88fc58d07e51f8e0bb83a48d8b443c2fe460182a21ce43f145fb8c021b142fd511d81761e8a88dc0bb21c14466058843aa22f062c842852ca22b1a3427551138baa0f7421e5111a1061cc2887d1090a6144361ee8402a217119426d51098fde2062883c7b30e3943c605d826f21c317843d150df8bd61e8a160c5d90581434e2b683d28e8340543a050bb8a5a1aac858c7fd0fd142be80b80d8a15308e471347478f321d1a84bc76f0e91421e0988152a0f73b8c76b842f1a0140660eb80a3203214b2837c04b009a0722835d019220141a62b290f08a7f1fec29f480d8d062032829c0b101b14136376850d0a59410605f82cca07f1784167478d8f1a1fca81ac0fb0c420c12099c3b5026520ee28b903e85a307a41684839877242c241bc1e921a520d60e890868e330a6c38c482f8abe414a416c567209920a629090e0904f146486f4825885242a2411c02b215d2076345906e855f0aac1574817876642ea40ac2e9212d203628c907a900706d481a47f1877a200a3f2c03320811f860f0906880330f1c00c47918de241aa0f8c1e103e10afe1d982be84d7079413543e7877a0f9a19dc3b1067508260f18208840f078c10342c187660b0219bc3b1066d0d9e1d7836685870ecc16141f783c207da0f9c1e103e507e60f081f888d70f0423543e5877a0f921f4c3bd07d1119e1e0846688d30f0423444dd8a32137221dc51d08751cf63c8873c8f1b1e443c647858f221e1239cc7910e711c963c88724835b1fc40d647d18fe21f423a1c7f10e851ec63f887b08f771fc43dd47ab8fe21f823c7c7f10f551cde3f88736800b1e3c00247598f1e1d6238bc78f0e2d1c263f287088e371f9438d47c58fca1f123ffc81710291ee640b87b88ecf205c3b347cd904a1f323ebc8250fad1ea641287a88ffb20bc41647df905e1f7a3e5c82f0f951ebe41787ae8f1320bc3c447f7906e1fda385c8370e151f7641b87dc8fab20dc3ea47b3906e1eca3c3c8370f0d1df641b877c8ff7203440e477790461dda3bac8290ee91d2e413874a8dfb209c37e47bf904e1efa366c83b0d991fe641c86cc8fef20d4366453f8ff614fa3fac7f90a7d1d363fb853e8e971fd429f47498ffe14fa3a3c7fd0a7d06b63a581ac8e7b1d340d6470f8e9206b2385c747035901263878048800b1c2c00247098e120012382c70500091c0638080048dfb1bf4002452f83a2145c29787e9105e1cf40b08189105a1a1435487e7220b20dc3c3831b06d141860f0855f20c10da61d7836886d70ebc1b544db8a32136a25cc51b097112de28d84b68977146c25d443f8a3a10fa21cc51d087110f628e843c88db0f04236452d8a2e14b2294c5170a5114ae28b852a86ff0ed41bf43d987860f62093c521024d433e36d90cea19b07a486650d583d64352862c3b52189440e2b68e64a11b1634846510183ae427a853c5b5214d422e1e3908aa127188484950518ac6414287fc05120a941160f69044a0e70ebc83943d787860f5a83bc52120ed40ce1dc9032a04715b48115029807a40a2167c3b9059d0b561dc82d4889b1494226428183d60a02142c1eb05090a0e0f5828289cb148427243d587860f521e9c3c307a510761e3841c882f0f1c20b4415878e10521a6c3b706990d461db835086a70edc1a9447b879211ea1c2c3b507090df61da837c844307a4110421d83d20872111c1e904450a1e0f5828685ff07b417f430383da0c0a241c3c9090511f61e4847c843707a410d43f3878a0fca264c52309910d2e1db834a869f)) (q (ReplayFast.packedGroup 6 0x16cc3a58b051662206c18d882e961b07941fd8575077a00a45868b8517b612842d98297178e07d430791fa961b07942ba83bd16fa2c3418c87e10e9e2dfe37f874b0fe216d42d9843708322eda586cb7d03ca2e0c25685b3161a2dfc3a5832f103620ba5bec60d0c1612845be4ac595962b1c55c8ac515522abc55985b3077a15d40f082970c1a0c643a5874f03e549362d9874aa4971bf43a781f6a493152c20c50478a9a0c1a0f8caad07a607c480e4bad81ce182c2354b578e0e1e82596c0cf053e419a57bc28116a12a961418b5083e3121492083b5076e0ee400380090016008c01e803b0436088c112854b0a9a15cc2c18289060e2bdc0f88bad16ae2c445958b790aba0a54072831703ea1d5c395811502fe2ea20f8c3b507720a240f88b17154a2c14584855d07f6011414a81f50e9e1d5c3a886ff0e2a1c0c1f2806f0b3210dc589c0c9208d07c61da83b7060e0ee4144848516262aa45578ab3052a039418b81f10eae1cac08a817f157d2c4e1da83b7060e0ee4144924308362c4c213808716622cb41fd8bc8965b078402283bd076a0edc1838b2d0dfe1bf41f380e701ca12d42418b7ca48f1d3c3ab86fd0e56026c08a4af7876a0ee41448af7159e2b9456d8aa115a6491c1fd8317008a10643f084370e9e1bfc3f84b7b88da2d663e28756965b1c443a7806f014648340fa83170aba2e02589cb1317462d6455d8b2d16f60ef40f28295010a011418b80e5248a4832923caf7159e2b9456d8ae915422b4c56b83bd03ce0c5c072804501121f84922c7090ead490e36e81bd094213a2920c3b7077248f62c6805b04452d2e019832302962d2a913c54b0022088a910c4412055487e25e902380a20fca5a6c56f07a52d2602287088c571d543fd862a968f183401981f9168b1d543fd8b43892218ba5a0c3b5076e2cfe07d8621060d2cf62b6922a901700f481145cf9016173a58fc61706012ab65568b1e960f005c0914aada4422cfc90f92270cf6489c9108b3f168208945a4855d167a2d0c01b87e10eae1d543cc87fb168e0ff45568673169a18343178499090a12345838b45007248d25a3c3cf0ce62d342498b46967b2d0412f923d090a00ec59e901c9697044c81d87e0967b2d0459e8b490aba488459f82250ade2d345a5860d054248b40f9523f8ff618ba91ed23d232a2ab291ecb490aba488459f8b41044a00a43f087550ff60f4c2b78b4d16961834315869f168d48ee1fd8575008a0f9a91cc033022640ec0fb50b387ee15d48595237897a48ce2c083f2a44f489c3379232a46b03c4091523384ba2d02918c56f09560f62913c6d70dc22d3433e9231160e489c011803720462d0a913cb4d0dae1b8433e9231160e2d049108b3f0c1a159c11281f70eaa1fec31784852466489c01c8b43024612340788b44a467096c5a05231968216a49108b3f0c1a159c112803303ee1d543fd862f090a12641e98b42a4432d0411283b5076e0c040cf91b70c2e2d145838b4d09220cbc019856703ee1d543fd9220a45f07e4916c62f243b1fec3aa4b41963e48741db8b41143548ae01d901ca45318343175221876a0edc18086090c2e18bc5a64b41876e0d8491092251681489e2b683d8a44b265c1ad890aa4471b5c1db86e106c219f290ed21d243e2cfa910d21d167e2c7c90fc30b06322d043398b4ca43b0ed41db8301236e185c5838b4d065e2c7a90dc3b707724866027821aa42f289c1c68a5aa28b45140fa52158a9a0fc423b521383d607a4167447788ee1322908c6f70b56181a30dc61f0c35483e34286aaa357008487691aaa41b00cc0f8520b8f460b4c139820f0aa5459e05a9166a4131b4436f8606a40f00a41208567064a418e038906303ed48160bb869909d1480e05b80b90041480604d815f03150da60b0868506d147fe0eb8530a3fb192409b833aa3f71d643a44f039e060fe477d51f99e3232a411e8e84a133090471349fd93fa4264725823d1dc1426612582451c3527f66218c6f047e307a4a1c943213227f28fbd1f7055a0a9c71351f79a1e0a8467151f5a3ea34041508cd4a3eb0ab41538e1aa3e734ac14f8e4c93f73a1478c829f1ac9250e84c85cd153d24fe49f89fb09ea250a49fc4f30a1a24fa8f8c5c90d5d47be0a084c8a3db1a0c85d51eb83aa055a4edc12f0262276a7dbcd3b104a3edc2178fdea3d303e407a81c8a3cf142428584f112f1479601d807c920724142e38902925b17342e5892ca3c70a9c74051e18a12142c2818972a3bf0024008807ca2a307548a851dd876a05ac0e451db82d60e0a8c1c06723050b5610582d49d63387468182951d6146be09b91aea2ef064c812504da36e3caa3c1c3a122ed0ce6343912a81af413480b80d6835b04dc32481ad0f060ce28ecc0c3042a0b4a8ebc1d72283450406c5179839e041c033917902b11c3e0b083af039e475c0c280cb019e1c3c399814ea3af1cfc39d87330e1603340a751c1a38205c417f51d5808608228e9c45b236317ac8d851d1a1be116a8e7c06702ad47060cf91c1060147362de8286a397041c0e68188a393074482651c78d061aaa39bc7370f0547163c48730a3870c6462a51c18c3e13a28dfc03900f146f609c834aa3771ee43f651b985e641ca8dac50503aa46d2366c1370d9946de07782fea36b14b43c2d0b10d511b3628d83af0c92) (ReplayFast.packedGroup 6 0x47c05483b70772160c1118013000e45c45d0411f81522c8408f866f1741047e1db83b9217a095c2c18223002601041129241023e17c43378b1c8be300dc2b4832303ee1d5c39587150be22a8408980e501ce1c6c5728ab29543052c550471b876a0edc5a083070c2e2f1a2f8c56906461c6c1e685f08e3719bc565411f8cde2cea054cb21076e0ee42c18223008242f41128257248202a408f85650e362cac5548b0507f200ac0a584990e8e42441e7471b864a1c6c550814b16220fe4513471b8aca00dc19281f70eae1c545728aa0823f2ca455b8b67161e159c1928029029607dc3ab871500da033c56f40a996420edc1dc8583044642f41128257165e2ca45c98567156e00a419281f70eaa1fec3ab871b16ce004c0038adf053e033c59a8b37015205ec28a811f0c6212943058b90966f02140438b5516c22e3a59ac013000e2c92597c3b70772160c11180130082001c85e822504ae49045928565154200ac59783cf158e1e6c3ac8b35064a07da59acb23019e2b4a597c3f9175210ac5d74ac780560f3c848806e95432b1c5504b25890a048a572c07100da0fe45b480cf15c92c861db83b9217a09545c383b7077242f412a8b8908562e2a589c4a3218116d62da9097214d2bde04d86fc958f10bc5634abf876a0edc1dc8aaf8506489c1404aa58e2a1d1a1f3c1f107ce2a942ae855b16512a965cc856916690f9e0f883e71559208e02782228f2b0b84507474da44a26523a3c04500e117c6019814b0482418a2e0c085248912a630a80f1095243022b9c0070026048a1f3c3e70ae62dfc2e085f1166a0c645c045f196322dfc92083b707720c6401b8b7917060fdc2f8821b044a2d440fa82a116c51706594831916ed15ce9208573171a2e645948b9b0aea170455b83fb048a00a459281f68b8349045c68575243608945b382a10be62afa2b9c3e7248215cc5a3874d0b822cdc01b8747158e486c1128aa48e8f00dc1fb82450f2a0f3c2498bcc8b831d34589860d076a0edc1dc8b4f044a091410d821d24361704008854b0b660a24557457387ce1d341dd92410e8e2cac5bc8baf03c200dc5a08b59174a0894305848d03ee1d3c3ab87550f321fec41186310ae617143a5474787ee2bdc5a08b59044a1d1c59b8bc3006e1234562d18b03ed1d1e5ac822516820fdc2ba83bb076a0edc1dc8b4f165e182c2468ac50446152c2a68307002e03bc1448b05164200d40f285b30e8e0f3a562c3f707760ed41db83b900820044009804f060e2aa42a8882305121e4c59081e515892d661da83b70772086c10e8013208d2d3e01b8aa5957207da1f3c3e7169e2d645524b258ea21c0c2cc85f316cd2bde92083b707722ddc5bc8b25170600dc2f8821b044a2d443f04aa5a4820ed41db83b916a62d745bf8b25170600dc57b854b0be2086c1128b5103ea0a2c14b8aa496a308942ba87510e0616642f98b628be32bdc2a58037076a0ee4008804f05122acc5a882450be20a5c0fa4af7806e0ed41db83b9043a088c1128011009e2acc2f881f505160a5c57b4b7f876a0edc1dc8b7d86020bfc2a68b6b8026088a5a9c3b5076e2d4a5aec3b5076e2d725acc3b5076e2d645aecba1163e2dda5acd241076a0edc1fb8b5396f22c7c5d94b4f876a0edc5ec8b1f17010f9e1f38b990e9b2f542158bc887cf0f9c59885730e9a2adc5cd921b04a608945b38b87054217cc1858abf83e62aee3a887030b2d1d3692080370e9a2b1c5d7921b04a608945c5830b0fc22ae63a8870321651d363a6822524362ae23a6c74d157310ac55f474d806e15cc1db83b9009e088c2a58b4f03ea1d4438185970be610ac5b745c1884200dc1dd857303ce0ed43a687490f3e1d6455c82250fc207d4185828b052e170485a8b5304a62aba55cd241076e0ee410d821d24360104008854b15722aec20c83f7086e1fc22b9d241076e0ee42b985750446013c55c45c18dba0ed437283b707720a2c5a7854b0b82088c0088280969f0ed41dc828b05420a5c1418b4e87cf0f9c1228b3087cf49045ac83e7171a2d1e5d7924108562ea21f3c3e716632ca458ccb13166d2c5e2a58222962710ac59845f1805610bc21085f087cf15d41fd804524821b940e2802907ce2e6c58b8b470eae1d445aa87150e062d840378599089a2c4a58bc1f5055a2b7a3cac57507f61e521f3c57507f60ef41f388230f2b2c5c3ca43e780520fec5ae83e7085e10842f881f5052e2b5a2f8c57507f601143a787570ea21bfc38a87030fe201c4037859903a602c42f985f122bd0f9e242857507f601145b586ff07ce12d45e68495090e2c648c08bc296d715d41fd905e96bb15d45ae8b61176e108c57d4b61876a0ee45afc5bf01260a225aec42f08422d740498ae896bb0ed41dc8289050216fc14581f50ea22dac3818b5b8be616625accba117b610bc5804b478aea0a5c8b281f4962f1c0c2cd4b0d96b211aa584c02906321f82562c575077a2dfa0f8caad248207c42aa856d0ade0ee41db8541043a0894111804f076a150c00882890a8a004c1838ac50082001c1ea8b0d16122ebc9218ba9083610945d14b0d966a2f645ea8b5d17021284256829706322efc5a38b1696130ed41dc8289161a2c845b08b5116be12b40148b7d06322c245ad87e1170b48744174b0d8aea0ef40f28b0d16762cdc5928b7d095a))) (q (q (ReplayFast.packedGroup 6 0x8e42cc8e4d165a381a2ccc60b01ce15142a185550a821c348998305047209342cc85c28e1b0cb4582817d103e1cac82145c38b861db43e2846b08da12d426a83f308362c922e1cb2f067a27f22ccc3fb008a10a42cc841b0832135421b846d16ae1fc22ccce45067a3802002c5410aaa2ca430580e70a8a150c1e08005065a0c9c18183050e1a1e943e3880908d611b425a84d507e6106c592857507f601141f28599112610243a485c31ced2c9673784291cd11c361b183310ede1c345928b2f067a393471f8b2b06da3832597c3631c0e2cac6fe836d1bed2cae2d9829b04d9221623584b507e639aa002c0e70782221440f88210e560012442c55500c3182c3174005a086044c51b8061110a026c0024b298c162ade1978b2a8b83182c1e085c1156e2ca4595c245245a07da594c3c10c162adc5958b29044a093411c8cd5199a2cb619e82209657182c07387c708d612d41f98cdb07f628da594c3c10c162adc073872d0e1a044c0a58cd506060cc419e8ccd164b15dc8ea4ab7865e0cb41938303060a339466b8cd506620cf41b68ccd199e078c2bb8239008616cc85c45c18b820c6c1978cd28b831704125824519a1170630580e7146e0fec2e0846b08da12d426a83f30836350c26b8d448b831f1c3df875910361f843188ce50d3e3382234c0e70a8a15542a080230016001c2348ce717f209142e08d1f0c1e0c5c0fb874f0ea21efc381846b096a0fcc6a5875d8aea0fec2cd45c181ce339c1228b4b1a5a35a42e0830306be266a2e0c24506520c0c1828d3706620cf41b68cf119fa15dc0218297041209a40fa446981ce15142aa802300160f042348e89195a07841228b4b1f0e2adc7a785c106520c0c1828fad06620cf41b68ead1d9215dc021808504121d7438045c19d12078465685c103ed2ade12280e700460c5c0fb87570e5604540bf8ff288d315142aa8023001611a46178ab701ce30bc590d0510eae1cac08a817f194d2ade15683170652318c63f8a1d060a30ec1b1836d045a2adc61f4a1d86460c0c19e8c7288d315142a185550a8211a42188e8288d3039c011800b0012001c1e081e1055a09140fa8b4b0e9e1d5c3df87150b820c5c1948a1d0086011459283f3096a11a426a841b08522c82592cf711e7a2b5c74d4b219eea3d047518ad7867a0c0a50ec7bf0eb61bfc011800b0012001c1e086fd010a021c50e8303060a0cc456b83fb16420fcc25a846b08d214ec26a820908363a8c19e8f7496433b041b68f9a95af02640374a1d8012001c7a0841b0832135421b8469096a0fcc79e8a0387f61fc22e0c7570e56044c51b8061248d017e2a285550046002c1e08a1d01ce017c7fa8e871ace32ac1568ad703c2008c005831706520c8c5018f4d1f563e1419e83051d560db411580431d8e17040fa4ad781ce008c82887570e5604540bf8ff080bf150c2aa854100460024003805f1d0a32a46b281e1065e2b5c56ec7c70e5a1d6482180a70fc92b5e30580e700460024003846b08da12d426a83f308363f547f18045010e2b7202fc60b01ce150c2aa854115ae407c5fa832f00be2b74590846d09aa106c2078d5096430cbc580c1e10f8e1efc3ac881b0fca1734318405f81ce01146a383f3096a11ac3e3872d0eb2044c02f81f695bb0cbc0f0860b01ce0f0437e8adb903618ba56bcacf086239fa567c60b03c20ab41978a25a45a1f9250ecdf11be635f46088cc7144a0ab418c832b064a28746d58dc51b760c1419e836306da36146c4822b156f16cc0fa909d04d9289630590510eaa1fec318869f1bd5287618c83031b55280e18b83031e991c6e048809307050eee32d91ee85eb150c2a0844107e20aae008841884d31d743a8408396622adc041848515be00dc2b4826915b62b3c56e82ab062e03940fc87570e5604540c08af084d32cc456f8569006e020c2428ab715b62b3c072831704d22c0417a903b077509a618b8569006e2bec13481f9052e108438d43bb876a07e4145863d074d0bd624283b5022a05ec31e83a88107020c56f42018ace18340fb82f70ef21d3a041cb31159e2c8455b8adb04022b5c07283170ad200dc1dd80a9076a0edc1dc8a1d144a280c17a81fd03ee1d3c3ac80828403039418b8b2101520ed41db83b9143a28941008a029643125457842698c1a48b2100c2690ad200dc1dd81e303fa08049254b1d81d2183c236420388422bea041c0a903c60ed41dc820304021d2437e85af01060a22155c2ab15f52c6689c90a695a7135c23648e58296239255bcab715a52bb637e8726956f0bc455b85690ace2d7255bcab715be2b945678b4115da00dc58c80a9044e2b6258cc32f161e07da588c01705fd2c3e3058b44960b1244305904a95cb0ed41db91b6956f0ed41db8b1f16012ace2a88300955b0ab40fa4aa180de201c2cc479985b2285a38dcad716c22ba22f8c5750b310f9e02791be83e30b84484411f8c2a4302054caad076e0ee40f883e7217a095c59080a9023e17c438d803700562aa238dcb19076e0ee42c18223008242f41128257248215a438d830b16fe2d4c5598b6307f22cb456d471b8ad20edc1dc90bd044a07dc3ab8799076e0ee42c182230026001c85e82570e3645c4565471b876e0ee42c182230026001c920871b17660fe459283ce8e370edc1dc85830446004c00391708be3) (ReplayFast.packedGroup 6 0xaa414a8c07103e2ffa024c7710fe200ec01e86770092039c6068427181d02ce1138c0080931fc43b886770aa216bc3058485007600f4011800b000e0f040248bfb181a07842b3808707c61d3c05987c106560c941828303180e30141b1836d067a2ffc5fe829504da07d42da876d03fe1c221f1c54b0b5e0f043df874b0dfa11ac25a83e3105902ce8288c1280931fc43b88677007602cc3b887f100920c6c30584850ace1f1491690508f8b1dc42b387f100920c6c0f3860b090a224c512404980921fd42b3832f0c161214410862e80931fd401d80490f8a1d643f28893853e00ec62947f5807619dc05947c583c230b2024c677007601240f080b3840a309a024c55f0b5e182c1e0804901661d2a024c0490046157c38685510076002c3a78135183230742e08c20840b109c6144135855a1f92059c0230cee152c30584850076001c1e087bf08d612d41f980b30dfa0f8c6128c8b065e224c64640b3810e309c197809b14050126011855f0e1a16bc30584850782079414d80b300921d2a059c29b03ca1d3c3f280b2809302140f2876904da012413540b380761f12024c3c10f7e1bf4236846b026a02cc10283e320e61e2402446778fea12142b380070016008c01e803b0cee182c2df922d20a207e450ec29518791fd601d8c2d0f8b10c461446778cee1f063e0831906362fea3e0cc03065e307233bc5bf0aa2152c30583c1060a0c0c1b183b50cee2fec6168c1901ce0c9c0f280851656307c3b6833d0f8a1c2460b846b008e12d41f98c248cef16fc2dd85b70b5e07841978567064a2a9c6098bff180a2cac19e901b17fa1fd42bb867718211dc63f8848500be00ec01e8023001600240038c15185e2b3456580e7159e326c65682ad0ac61dc463f8a1d0e9e41440fa87c1062e0c8c1128cab18c631cc55b8adb0b6e16ec33b4adb95962b3420c841b0bbe411433b4a1d8076008c01e8c1501ce30bc3f88485195a158c3b88c7f159e326c00580090ed21efc56d831718c62b7420d84d508da182450e4add8aa216fc1828c3f06c62caa56dc03b004600f460a80e7185e1fc42428b2119592b3e01d8427194d2ade2d6854d0afa0c141b88676943b0c141b1836d165630fa3b8c2a90ee1280e81e90509127124430580e702fe135c821846d110b1efc393482d87e6302a40fc36d050d1fc602f83d28f8315740fc81f5062e0c8c112822d18c631cc61d833d143a1e7e2a682208ee30ca40be903d03f11dbe14287298a96087a388c32f03c2124430580e702fe410c39387290f7e1d5423687e509aa135c14a8c99187a170e2df841a87a3458c0fa405f807600f4011800b00120f2c231856f07a215b4002805f0ee20186004800b0046017c245849100c2358a2d8c3a305710186004800b0046017c245849100c23a0a074c24b1c550186004800b0046017c030849109163fca030c0090016008c02f848b09223fc41228555055a07d43a786ff0922122c2a18061083210dc1f282f51fa501862148fe080bf017c6f984891bd5017e02f8c150912303a02fc5450a86155402f80e900c216c46c08de5048a0ab420c81f5086e1d3c37f83e50882377a2d8c5430aaa16c42448d7a8b6316c42448de08b63106412282ad03ea1d3c37f843707ca12242208dd88b33193c26940619bea35fc6f1806108321d3c21b86ff07ca11046ee40e9885203a46fa446986620c0a074c4891bd9018612285c3161236b202fcccb09123312002c5430aaa1504011800b0012001c1e0805f000a01840748cc9195e332c0f0860b08d21d3c37f87bf0b3233042d8874b0aea32fc1f984b508ce135c66245998836106426a843708ce0f9425a83f3197d11a612285450aaa418458481f5197632dc14b85c1196503a62a285430aaa15041e085991bea35fc30581e1048a03a46ee83fb008a11a4388874f00de028c0fa44698aea1bfc3a583e5081610dc20c8de281d3091430583f3096a03a46d685c30ede1d3c6f187bf08d2106a074c2450c1603a45868b088edf109c6f645c383ea0aa414a8dc71b1617061b683048b33150c2aa85410b3210c46bd4599848a0ab40fa874f0dfe16642148de50832110421b83e51bbd16662cc8429086237822ccc60b048a0ab40fa874f0f7e1bfc20d841909aa10dc2368467000612d41f98a0308623762234c4d508cd01862a285430782304c5fd8c1517be182c03090510e9e1d543b487bf0ff620b4603846918062c7426a841b08523032234c30506c60db45958bfe80c307842a2855506320cac1928c03180e30141818305067a0d8c1b68bfd17fe15dc2d99097165500162a285430aaa008c0058009000e039c234860b000a01846168be10e1a30842cc87c70f7e1dbc40d85c106363074182836306da2cac60c45c1985a182c4178c288b3311b426a841b0852309a030c60b01ce01842cc846d09aa106c5f884d717e5166619787bf15b5018619781e115ba2b3c30580e708da135420d8c9909ae3292002c60b0a8a150c2aa85410b82001455b860b01ce15542a083c10b32170c0f3831b00c21cac3e2904302fe2214022809b0e11170e2a185c30f821e7c2148e350832110421b8e3307cb15d41fd804507c9170e23684d5083610a471a4061903e01822ccc60b1c760c6c2cc881f0c5d1666395904302fe3a02002c5550a822ca40028225049a)) (q (ReplayFast.packedGroup 6 0x26264c28989130544261ad8980a1ff0dcc047914e80ef01f403b801120de432e1b9828693130f744c450b9930201ac4f0509d87f639ba84bd0971ec942660838938a12f10bc69449d78b8e275a849c107212343f42984f8597023e12835c3dd0975418e4c082df13853aae221902b1d553ab675690618382038282fc3fb07fa3eca403c80700dd41762f5845ca0af270c17088b49d4747a424143659392189c4f242a59d460a941b2504b84160d4249ec10b1279411e221902a854b0a942b5856f1cc610bc6714ead8a8615043728ec101c22e3405d85ec854b1b6c36986b7054a3ab2822c4291ce90a9615289ed054a3e12756cead1cad410602890bea07b0b8c4d94ead8ada3ab280dc8b505d22602808c9ed1f0b171c4f743659d46396480883651c1a39347c28e88a02315ac7424ffb87f239ba7e9c0bb05993cf63f687ff0bf13a8e7518f3c949317345244f3d9c1a3cf27d5ca01072e286279ecf3d0b223934124898104ca37f47378f9f0ade39941fb89e09f3f16447cec6d30dbe19f27c5c2c70bd93e1619089c89e9b27247a0c9df071a27ba79ec3651d4738347514ec9885e108466e4ead9ca210bc66b4ea38be627b21b2ce0d06c91c6e7518f9286cb150c764856f1cca0d9438d8f3c86cb15bc73283651d5a3cf673b842319c90d9672c85450a86280c70b8b3506ca38ea764c5450a863a24764871b19ca2bb673b84271d01045657681149deb004403c4ec99cb2272418a832d1c762b346bf4ec79932108c5fb4ec1835e06ec0704ead8a86150422190b51d5717b482084189d4734d42118f9e8e371b6c221871b08313a6e0ec81949cd704c48a84e6980a20fc2706ce0d054a0a8c6724e0d99ae0a9c72c4dfd888e43fa6c5c5430a82362a1b2c36513bd37de05d8de583b203826efc0e505ed362e163821f1b1300441424a03858e0a0a3fac02f140508163fa82049b0b484c8d54d4ba15a482a0d6c51b0359350e0ea917499fb074c8a146298abe18a2100c31904011c362af870c8167155c05944f389e647b24fdd1f713f533c637591f0997f1bb48da483f83a6460a297c38d0a5d20de90d8836907b20fc41e4b4f8aba2d3a556c02f15592d4e0198b5295a7122c5694b5d8ab62d722d7c3b50b5d04d60f08134996702d48b44c9b82ca44fa135c29b04d52efe09e8bbe962700a458944778ca611da1b4c39306d1322e0ed91928fcb07843f248518a42404241fc2dd05b2214241ec83d05ae20fa61fc1ed03d630ee1d383ad02d60e122d9c9fd04760924615426b810a16cc1354125a04a0492606c039024515fe2be857f0dcd301e1ce826f0e21300e29691bb087911be2378bff82da13a25fec03b00f12fe61918327185d2f7e035835b23d52f6e36f86db0c4643725ecc05907dd2f560dc81b1032d2f26009813b24292f1e2c283f0978701540e44bbf84220d425d9c247049a426221fc0b50bb210fa5d7c123032d2ea617389e0974b124c24c8dea974703945ac4ba18aee081a5cccb9906320c5c6ef4b999b4e0cbc79e4b9397263d341978daa97270c6418b8df29723186c1824b8d8a4a02f40e443c583d20f142c6908097172e2c21584211f392e2e7c784251f152e265c48b8b1456041c48e4b8b821a04244854b8991b62524085895c970f178c2a94b838b921bac2fe4b818da61b6c35a4b7989e24402594c405080215d45944b7783a206225b4c1d103150bde30682f696bb0fdc87c4ad381ce2b4a5adc7bf08d52d66019903d03ed2d5e1b6834e96a70c8c0fb4b518f3a1d5a5a2d03b168912c62588122960b00ec5824b4f848a07da5a5d21d03ed2d1e31e83ac968b00cc0894b3b84a64332562c03715892cde38b87a4966b0cf41804b318c5e20164028596965f075c8354b2d83ca155c9264b29a34e165a3fac4a30fe918a634f8628964b005c0924b2181de047258ec02f0aba0a7c11f81f49627157482b4b0d8162475a584c039160b094c56ec04f00f92b6e88485fc959f185c566c0ef06091b5637186d50a3e149430384568e0b1c1c3824acb826207543768ab7a1fa14b2555c5230a4a1d2a1ecc4a107b12aa630b8304954f150c8104a2586da0e9a449c03d105b12b409142bf816a0afa40fc52d0bff44242ff48058ff620123fac61521951f161e490928ee30cbc0fb474b80a20fba396c6ed0d5d1c4634c817707051c2677a916c8cef07a412e45b580b6447a2d7c6f320b909b629a80df08bd08168f48b128167092c5ad4049807600f400580090fe21dc402480b317f62aac554826d0f820c9c60f85af060a08146138419088619e430d45af9852118c902841b084e309a1f1c33d1ff60c0a136c03b007a2fec073860b090a008c0048205184e106c26a846d0f8e1cb4136420580760812136d04302fe30a2059c0230ee21fc4059803b001209b41568ca5055a1c42136c567090a0cbc0f0860b144907fe0238206816709b43b885670092182c3f88485007600f4011800901661f041f1829f180102ce13687710ace012430587f1090a00ec01e8023001207fc0598c05064a0f8e1f181f88167002401e803b009207fc13687710ace182c3f884850046002c00380b303ea0f8e3a787bf08da135420d8c0d09ae303a059c22507c62cb405943e38a9a0c0c19e80b381662ff2136c03d0076039c609803b007a10c460741ff8516) (q (ReplayFast.packedGroup 6 0x89c36d89a9081213ac4d7440393da260403b823d047e229c83185eb017640f436d86d308061bac822c9ef1e9718ec35a4403a0c617ac22b8dfd13c617442018f4b099e447a201c9e10806101488f83cd0996279281ed1b501c13d2e3d387a90f66204c21c85f9085210846a3856d1a7130567a583171be11f0633d91828347464c61e8ebd07f23afa0d0c7c1182a0c5c631418d831a06840c74159806607d20aac159034605520c4c1a70311406e1508cfb053e406c1b68d690632347280fc4d10241406e2a28543054233ec14f82871ad2005c18c83051a392d5e14e82a1053e34d2501c50d239242140c748a7a07a406c4f6452f8dda14ba1fac3f101860b32152d1fb00b617ac5e3426d8a86150436f804f058e280c5ab822280ef229c1fa826d00ee0a9480f80730b5217dc2a185410da61b7c12e82c714064854111836d20920fcc764856f0cf9407e03b8e71a2d21e6270bc6e50dc62e041d683a7032e09e48c54ccf85ce2322458c16f2015229e1fa826d00ee0a9436f903d211e02ec2fb88a71b1622c411780df208a01f4004914f06da0d345d0c8e9133e0d644cb479d849208bc70243f584da01dc2a0879d04b609942c8856d010217dc8c982c722ea48541fc83f5227d2bb669682a71f0d1e7681e8ead03ba1e72453d1f51c991e768f6908e8f331e6417382db11711d86123822f182d1d7e7428c2d07fa39922fbcccf1c2d09b633d826c87eb0a9c80f426d80ee0a941fa88a704a622c44fd826d070e150c2a086db1bfa45d42fb8a731d9215bc17685ed08a2110c5499195094224945c084e503aa2a5c54885cd09e50bb602380c9044a0aec5d0875f0eee0bb22fbc07707ea229c12988b11bfa45d402389fb0aee09b4112805d06aa0b6c2fb8ba10ec21e7457685430a8217b4484843708a20fa47358a1495db01dc4fd85f319ca482c2f5902b15d938ce7388d75063638ca136c3f5114e0a9403b8dfd04a6150c9138ec900763bd403c826d050a482c3cc426d8dca1b8c2f58c9104da41ba913ca7305ce231a912d21d1cc93b268ba89fb07ee3b2490ec2a719b124ce4cc88eb020e24ca8baccdb21d30a9c73748a780ee0fd445380dd01be0a9484786730ae200ec5829174914f01dc8b488a69163381c1538ccc914f22c417382db05ca229a81ed03d21d20b9c455521594e60b6c50543f58cf60fd2847d08f05b60b944c74ffb94e60b944d343f580ee0fd47fd825f0a82464c5399165054e27ec04083fb19b53fee16d825f0a82464c7fd921d14153fee12f82c724150fd61fa8ffb00ed47ee02d821e9ff73fec4d98a73124a01ac8f8cc17046630aa7fdc5411b1647c21fac0771ff60a948fd82e505b615044d3898f242a07741fa921d8b96459290ac2db05ca47b44c751fb9b16482a7fdcffb00ed47c68f88a729ff73fec8b48798a3e3464c70ad1f122ca0a4470a83fb1c253fee17382db0a8615048fd91690bda22ec22385cb1ff547ee2a091faa41727ec2f98e179c2e0a3c67251fb85ca0b6c17388ab1172231c12f9193058e45942f982911c2947c661682911831333e1538291199d43fe3e08c2e992306ec87f82cc93271f5483548bd992232ac1fb8c889163264c45882d71179264e16c82e31325469e02c84c507e546761b783048f331e644675181825e46721fad18107e9423e4d982d7142d40f681e90e911610fd62f586e50dc60fd48478011234d47be2878deca30317ac37286e3098a2f1c00880c3230137ce6e98ba51be547b62f58456a36b077422b5007a05e072238cc04f009a0d4a2fac1d50a6101de4f682a500ee46d438c85a9139223e483185eb00ba15b42b590071c9a393c72090410bea390c88f84cd099e27ac4f284991a8546d615280770e3216a403b89e1139223e48038c1f226701ac4c0500786ba26027cfce41200e307a764ce851cde0fdc7324719a36a44cc4f08f9f04ba47b42f98ce30192097436986df0cfa18ec2b783a7075a398c1b1817b1d9200c438c82c71c293e7e1328dfd1d0a39bc1fb8e650ade3e7a8f6d057139223e410591d586b227628dad133235726044e4835d11f1440e09791509ff7440c7fd8c2ca34f01648c0d14f209e0b328bac07d208b1b94371801120de46047e940778cf60a948b680c90a8615048ba8077044a094c8d58e851c0a37f47368ce3008e15ec8d385ed088641128d3c2bb234e081a8d5c2a522ea45b403b85430a8217cc67291ab0bda110c57651ab9bfa39bc1298e07008e089406482bb1742469e3af877705d5462e812919880ef418c4f085eb00ee17cc6fe80df1cda447c8c18b051fa62c1437286e30dbe0d848f28141077641bc1a98373206901de2a186e50dc63a146fe80df1cde0fdc732803b160a01da8bac54122ea17cc615918b04be464c73689e107f2398c2b78f84a327111c02d83f0a31745d42f98c2b217342e447c51838ce615c28c0c373229d45d68ba9183088e46028c1c25f0a8615042f6820d178e46068b289e0a2eb3a14616824b0a82418c4c185eb22ca0ff41f683f11cca13348b8c00707a945b682b91698bd6116a8b2ce85213a30b277ac0091de9457e61783f91ce144fe89f8e64a2870114563513f84b630b41fc8e6f088e016c85f4ec98a8615042f684431d91401e1fc8e429f3f15c47cf9006a26739342f98e4aa23f278c4f083dd13cd) (ReplayFast.packedGroup 6 0x464c8b2829f1fa91c7e45a836580da425c2f0836505b2242438f8a008bef33ec2fb47398a1e0f3421a471f8bc2028c2ef8a0d0162074c36d86d30ba21c7c50c8a0b00ce034c38e87b30876101c2048a13224213ac3f186ba8e3f178405185df141a02c40e984d11416283c033810b0c4e143c1e680d3093e1f2c38f4365a12e23e44e481d30db61b4c4f0806709a241144f283cd02160d94287849f0fa6133c39c89e70262054289fc641170143fe0ea86ed0a621fac3e6810b0a0a189c6a183f9093d42c6084818ca12f415c036508586da0a0a831c6852351415e2ef84589933041c64c493b814224ea80dc0170026031a7c1d0fd0a55280e08381d30732280c0678e329ee7074c08380a119313dbe03685e11cbb39747b788b505ae22e27b7c8ab1cbb397417182dd138539764c082d9131d22b645d82d7115938ce0838399239214343f587e90e66420c0a881a716ed385e285818f872a041c0539147031d37f611e8d7c99330e645014a3fa32e1cb24b8cb9317320fec0d04951947e25c44a84a3f820e042451f4971821625c249ecc99127a24da64cc1070212273a3a2c7450a59268e09889a2975f082c12e4b37849608f459b4b9397262cde64c8baf1d0d01be59b806e8343068487f4baf86360cbc71c4b8d825e37f23edd1590879151e2a485470a8a1b9437186df099247a4805882909011f660ec8b8c877f07541df47b9825e0f7432484bb0fb21f6c3dc8739222606940ab4713802e05a45d7470180de1c4c38044e589d613940b890c09b170f745cc4d1d8dde14c2677c6ef0a5132665c98d7c97332e647194775879a14440848dd08ee707344ac44038f32415c4f642eda11e418c4f64269872a25920d1c3fd07f6397203bc107031901b60d1891900ee01b414f82a10a8209a417685eb1cd2100c14e8d350346447c2b7901b1215100e2d4840285db068c036826d924a0b6c484426980ee100c0368f6f04d107fe64881c88347150413685eb00ee100c6c5806d05420a7c0ff81a3248239a4129825919de35941768d4887c3011440385f084db100c0d1826904b2150c0ff807700da0a7c150829d242a34d467d828306da347489f856f1ad20c64519426980ee01b414f82a108061504134825f242a464c7ea42698a8615042f6807700da0a7c150856d242a2fdc6a08447229d068e0ff807700da0a7c14682a1080609a40d18d8b0a8615042f68451152509a60ff807700da0a7c14682a1080609b40d1c1a307c209720d1c5410bd6068c73482bb044a15542b5856d04ae33bc6958d69231609a20d1c26504b615b416381a314e509b629386d31b1601dc036829f05420a7420185410dbe48543b980730b5209741118d3519f609b40a084d30c7e19f23b9c54104ca096c2b68bf71a82464c8a741a38a82068a0ffc54900ee01b414f82a1053a100c1128d8b0a8e15542a082db0ee632642d487750bd602ec7b782531cd23f4c6778d651a6a35242bb80df192207fc3ad88010b36447c2b78e169edf16a41f0825e9ebf40940a14cf186ee072264cc77306aa01b403b84030b520d7c64c8cf09d5b350c8a8812f0262286c528810b099a293a678c1d50dde0b6c5038a01025e14c46fe87eb00ba1ccc3c0825f02a607ec18b8336993317ac29384568ee701b416d8077053a362c20185430a821b4c36f85a90cfa0974312863f0c760f842f6877305b6286437581d5193242c42984c99941e28642828cf08eeb150c2a085ed0ee7114450a43e1858e33ea1dfc6ef1e7a14c2036c06d13d9081e07b81c880db278403684031932094c12c83551b160174112807706be23e44ec812f1bfa27ac1df80c90aaa150415d85eb05d639a44f187730eea1d6c3a881f5005e081c2f983e09bfb1bbc8a84c9993c2100c2d486df0da619f42b7806d193237f475690971f053ab62f98f6f07ee3d9a64cc4030b521b7c369867d0c7618fc312807704ba362c2a1854111f227241ac89d9041617b422888f913d627244f289ef0dde075429883230a0a1fac3e68c97879a127a630cc611ebe48b47b34c6198c23dcc6954c61885e34ea1dfcd8b0a86150422885ec80db27b44f08d8b248201b49238403044a01dc0f08d8b0a8a150c2aa85410bda111c22185a906be097c1118ead192e001c020801303b217cc181811d210a3f5464c8c1318c207d41df808701ca491264bcca9192e10a45fa406d9b1601b4920c5eb017640f2036c40300da16a412f406d9b16150c2a080770aaa100c112802903ea1d5c38a92470192151436d8ead1d8207641af8223000e01040088013023a01b41428303070a277c1d2893913922764083838b05e6368a763cfe3084e3fba640cec717da321c2148c809d8f49047635247880616a41325241884210ac64a522d884a3d8a905c17702de12028dac35f044546760148b1307f60114832518b806e00bc6a042699a920c940ff826903ed460e0a083508f4f1ecc3d3516989420f528a7c3f91a91081e67682071a8d0f8667782071a910f7e0098078840f0f841ef8206a27f37f488fcd651a820fdc6a45085805200bc5fb4fd59aca2fdc1fd8d489ce332a47e383f91fa9173e2e787529b1739c46c55017a02e034a0ffc57b03fd362e8b689ec9aa703dc8ce440380ee100c1508cfb053e2d5c8478d8b192233bc14f82a119f6423c2f5902b1aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x262a044c1b1035e151c1aa86ef21b61fa484187e70f6642243f587330a0e04240ea800f00be1b9436d86e30da6174436f83591386217c431885d10c227641a7835103f6432432389df05f6154c2f185b913c642dc05a913b22ce0e1c1618b77031a040c04490a7034e1db40a880251691191e0b0838b0c8d21664f5893913ca04244f789c90dde436c3f487fd0a0e0e6431383ad02421cb46e485f30cde37122a3c6ef21b61fac3e685070212003c2f782ed109a017c37286db0dc61b4c36f91730a8e062402e812f02620e1c4ec89e706be41248c18ec12192464c1dd8463079212742dc8625070621645ffc39313bd2ade0ea810b0a0a2ada5efd0fb0a592e1e2528dec966f14340c4490583d207b41a648ff8db61b4c35b48758bc62f1a0c4c1cd0a5a1fac3f48733210606240a948598da61b6c35b89ee909b17bc8b645b38bce2e1a007c00f0bc227b2092c507021214ac00fd0fb02a1003e59b84d1166e017c00785e50bd217ac36d86d3099e23f43c088fb11fe0fb448083dd07a60f3400f86350d69007e5ff8904801f2cdc5ef81dd093602ec2f285e90bd6017c37286db0da6133c1f689e1186e33ec09286b50c6a081442c86490b66154c428810b07ba003c00f8875024613dc6ec412587a617a42f584cf07da077424d80bb196617942f485eb0c9216cc2a983dd001e21340928109079a372a67dc4cf10e642b4659c635170130de02f8b37099e27841e989e70bd617a41f689ef0bd6278c4f283dd079a2ffe2e38fb2824b1b94371812497bf17ac2f0845a90b70e6449c447188e22ffa42cc85b10b2154a59bc5eb0bc2115a594c12f03aa0d6484948d784160d7c8c1486f84160d7c131486d89da27a2435c9d910d30d644e4484590be218c2a943c983da0f2431085529087082c4014781908621142a9464990d221ac2a945b390da21bc2a945a7966e0682178c3cd080104de32481370db61b7c3eb878105e1151e0ea810921fa436a26dc68702ca136a25cce6d07f2398a24dc1eb03d23f4a1b2c93d11ea23fc08688d685e312e48d7846305e2188a123c5b3048e27f2151ca0b05b2231a036c6ed0a1214a202fc06d00be0a8c49342d781160a1202fc05f00db1b6c3698f4a80bf0a8c1b2806d0bbe178416b85a708aa2ca453e8a9514ea02d451a805f0da6174436f863f0a8d017e53a81d5150e140c1e6810b0a561fac3e6849f093618942b8805f07a92ca603685e11431151e33e835f099a295c2a38a8c85af27bc50c82d7136929e664d917b196524d60858934941b04bc5ef4945821604244a247db83aa04bc7c147d1a1062dda340c0b5026e1f6a151c06d06ca11541514547825e1f6a237c12f133d0d9e34283668547151c03685df0bc20a8c49186ed1212246448d890b0b9a14241cb85290ba21f9c3f487b30ffa44ec20583dd123a133448f42a388de01b430185470bbe178436985d10dbe0a8c50a8a7114f628c42e680b5072e283436087d10a1e0f3408586270d021ab2506ca310da6174436f87390fa32a0c31f84cd0cfa2a241af81310fb6294a39cc50f079a042c313840b0d03127c3e888328817143c31386ae8547089403685df0bde15542e886ed03aa28342e685090a5a1fac3f387e90f521ecc3d78a79145221fc4418a2722ce44ec20583dd145a133451583cd0e720a8c14f91250d0241145944a798dda0754284852d0fd21ff43f387b30fd61f5c2e686db0da6174436f8397224a13cc357920f0d8e1894313867d06aa0d7c61b8cfb2276293453b812f099a12ec53c4cfb99f63ab261bca6914de296c8b38177080e13aa506c1d50dda178450585310fd61f5c50085cd0dda177c2f086d30dbe0e5c3e98a0d0c4a189c33e8a0f06be13345039137142101de053807688df151c03685e108de23a416b890888df01b42a385df0bc21b6c4be8c3705ae28540ea86ed0b9a01ac34e8fab14021f4c279835d1c66189c5098985128e283c098846f142130de61b89b099f70fec4fd4c3783aa1bb42e8898f1352265c05a85cd0a120e5c60187d307ba189c4d68c17899a26aa3edc3dd0c921f6a4bec9a705ae282a2a3c06d06ca11541b2806d0bbe1784301897d11f2150436986df182e19f431f8cfb04ba0994269804f01ba037c2a381410445305e1aa835f13c227ac37681d50a621f9c3d987eb0fae17444f189c31392276405a9137087a279c87f84cd13c925f647c806d0bc22784301898113d601ac2a086d30dbe25f433e863f0b66134c8939183182e0d744e44c178dda3ab24c5c285011603824bec06d0bc227842ef835506c225f44f5806d0bc21bb40ea85310fd61ea403583551a8603fc2a086730f820f2c4c58405224e08fc1198e091c0e1a7c701498b80d61bb40ea85310fd61ea4202823f0466305c19e81a1139126260978984930f08fc1138c36930b1bb48a8497d8ba225f44c28e05016a26242668986931325f44c2898b131202d437681d518053816284898a930f262c4bf89870dda075487f8c0299f7464c734825e8fa714240ea8a3e8e3f092c118823d1c090d9667d836511a244fc463806d1ede169c38f85df0a821f4c1509045010239a48ca8ec8a08b01b42d3854100ba097c8c989fb07f645d267dc3650e3e231c2e687d380da3dbc38f85e10a861f4c0408ef50fc70a142fb47d380ba01b42d3854104be) (ReplayFast.packedGroup 6 0x3ab637286e301e6081a736cdeb1cfe0c5c7a2409584ea0252458c173116138561a7825306a53826047899a866f04bc19b4e05884637526c1c5c709e533ee2e390ba99673a2464bcd7f063638ea61ec617060530de18c8dac88f311e43114b49873a2b32059c57501652cde022802920cd2c6602b885c92ef142c2788976959707440ea88da956f1b94371902c933716e41444993801244a24c8c6ef0311262e2c283ec91bf06c483048bb952e25941c98a64915b09d41d44879856a0ae41ce828890ef248c0e6896290eb07ac15a4873856e0e0414448718afa161c12f485d8dca1b6c37186d310b921b62db841890d73f3c1fc8fc08edb02f422b41ff8dca1b8c16382c903fd0dbe37286e30eda0b5c82742e381ee0dbc17f405580aa0fc216cc2e305b222b2433c5b90509219670a828d05423b1475f83fb1879218e07080bb05d9218604781c890bb4324111485985423aea42bc8df021a244242ac5f7001d20ee1cd8a34906b144466247b78a0e3e0a171c8bb05c626423c0c50b222d1db62dc82828e6f01340a1472d9d920a7c88f464985420a7c6b4440185420a7c66441478212266a09bd1f523e502262858834801f100426889eb00be02240a384010b5617742ef85db001e1b4c2e886df0e5a19f426686370c7a20ec3c086490f6e215409b81d50dda1db2396c5d1001e02242ef814708020d7c266872c8803022439b840108aa134c26789ea88031cdc00780890bbe174447c89e513d6278426789e71386278c45a81d300ce100239bc05f0112051c47c85db0bbe177442b852709a621644f2886b0e6d216636f8bbf209205045e383c90991215e47c835506be279439bc1d513b22724097810b0e6d211609789d88e6f140c7c1414781121cdc0a3845513d5051e0a388f9011217742ed805f0da61b7c42b88450c6e180c33e48578112177c1aa89e1099a279c098898100d645448f586c30e5e264c4f1485590ce21942a9414791f2149c04485dd0bb6003c02f86df10aa051c42b910913b1215e00780890bba08744f0805f0bb621142ef89e50ba21b7c4e1898100d627644e4872d03fa042c5e48d83181a30ca0a3c1af0792134c0a3918290ab27944f0835503aa260403589c90216140c0aa90fb0a5521363768ab6907721cc43890dc8f6f215c42a90dc8e6f003c72e44b78e6e47f2200c3dd026244ec3db87330f521f5c0a88401091e12da3e8c58523251db61ee876d0a611e0e2be85ac824b141c08481d300ce14ac09287e9034e1f42396c72d13c11db68dd913a8e5b270c4f189e70d0227622f3c1e904b511d623a86228a8f15342a885ec8a2f278c20489e8811302244f641af869e0d3409e821e82cb1bb40838b36828f47ec1dd413790ee21e42a9408991f20224268800f109a02244f085ef05da017c4f2813707a60f345c084cf08a219cc33789e713c609941ee874b1f6617cc7d8413793ca278402f89ef07a6171c1e6850f1f85022636d86d3011204dc31e86b4826f022409b835513de27ac0ea86ef0a621f9c3d9805f0da6174436f885f10c6051c2f385e30aa618dc2e3867d0b220efa0a3c00f1386051c4f0413780be17bc00789ef011227ac0ea82ed0dde14c43f586d30ba21b7c42f886302ca179c2f185530c6e171c1df85910cfa0d7c26689d9026e279a0b2c00f13c2270c04489eb03aa1bbc29887e70f66051e4f180b5222613344f340899392003c4f289eb03aa17bc17680890dde14c43f387eb0f9a1ccc28b805f0ba2042c0d7854706aa0d644e1885f10c62764281814702a2017413285910afa0efc4f0872d0742277c0b285e30aa618d47c2416593860ecc36d89e320fe02d4890870b02ca27a2396c6db0da61adc3128c96828f0d5436f89eb03aa022437785310fce42243f587a90ba206ac0948131028e0d3c1a889e703f60b0c4f082670f0640d41dd83db05e1151e00789e5021627ac0ea85ef05da1bbc29887eb0e66017c0a9812f13b20d7c4f083d30a060f347b141af801e279408589eb03aa022437785310fd21ff43f587cd0e661f9c42681d90db627bc2828627093a217c43184630a8e0d541ac89d90eda054402e872d070e3d340d791da8e5b14142e3872c8edb27bc0ea85170dbe06ac0d3887513be3d048314547801e279408589eb13de14140ea85ef05da1bbc29887eb0f9a189c24e84630dbe2adc565812f13ce27641dd835f177e057e2238bc6811327ac04489c902be18f45c0415f801e24e408381d50dde21342e886df13de0eb428683990a5a06243f587e70fd20d541ac87332112420c4e189d916ee06a40b1816113d2277c388876d04ce06c48be82c28113003c49c89eb03aa1bbc42685d10dbe2794084850721b61fac3f387e90e6642243d990830a8e0d5442c89c902420d6432380891386217443089d910762ddc0c681030352069c0af815100ba009407081c1017a0d444f181fb2276459c1618045163120ee00781d50a0e1bbc86d87e9210604242a383551392191c4ef835913b2218c42f89c30fce1ecc3f587cd00be1b6c1848321093a118c43a883b13c6179c2f185530c6a0bec6d7483b87661bbc05a91671076101c0ad816310d921d600785ef05da1b7c5df805f0dca1b6c37186d3025204c41a7835113ce0bec86483bb10ea154a3b6c1d50db62ddc0d3815b02a20e0c02e81af8b72)) (q (ReplayFast.packedGroup 6 0x4a0e26690d28423004c10882fea5031e9437f875910022c4c2e585f09ff318d431d85b29c630edc32886e68c8b191436f833b03f60b4a2e1c0930b85309622980bb2066016e02d8c249a3316942d0855298573fe41114c239c620cbc18c8da4926f40a40cb489f926e22cc053889e926f028405189369277028c49d44b999c20c6468c41a39846068c25c48a99152019c47148c1921a01944604c258b1a0fc2611cc2b18460fdc612489980d601a444c527f86ea4732718cd73063638c293ec5e1206649f4167522f8c360c02803c567245d3c268039032817f004405f82212065187678a8f090852343230cc61d0c321b9a93ec0bf050d49ee2c182208c23184c30886e6a4f30f4c2b690f4a4ef073c1cd809f03151e1634783848d4f1a0c27c86a68a531bb428286270d0a1e1429442c1816a0b02325c64d0c96154a887c5d50bf941e68879078a39f074c8e752758dde47fa208c411089949ce34692718de21ad2937ccaf0636334a932c4c700b20fca747d26513651e563ca88c89c17382c7478243046e37e2936c3ed131649ae2c486e6a4d3485c53a4f4d9e9a231a830d0611ee1499e1fc8efe9f573eac45f5265931e0b8445544a990a21a3425486b4a4c716d416985eb13153fb624384931fd9484e909802121da013c1694e93844e08ec7495227801a005403d410f806607dc81d810e9753185423d49f1a44e22dc5d489f0999f27946678a84a4c32784513839714e9497e51982e7117d01562a680549d4b3a9477c8f1709323662705cee11c16386a92ec03d07a9496e2dd8414a4b31b6c3678606822f16942d09080822315a424780e72471000608b80010221495e2c085ac954301142f98557049615d41fd8aa0903f1bbc0e8881ea4ab05fc0c18d90a4a724c44da8393134947ee16391fca35f1bbc3768a96953f2a7454f850112f53bce77989b0a30716542fd470d805a1c32654c5f719513e2e2dc8f8aa27715a48d750db83a6436a46bc65111ad2f262ec913a8ca7194c5e44b4f80522d3a556c563155911c634884708cb7196c8c144778b1a47ea09dc13b08ed1dee097877aa297452c68e4e8f9d1e08a471342a58b0e0a92705c22d1d15007e0ea801e99e7002c009807c9953382c6548cf3052a3442708c57d0ada16b267accf5055a0a6c7084cf599ea0a5c66c52518b6e1052927c00d002a01f2926c051178d492e4d38a7305be282a8fec04f23252a6627f850b153142a68fe90a91b0147f624684991af13a367468eec9d4b3a946cf84931b253a9624b84951dfd3a3670e822d1d192b6e3778adb19dd380e05d80e0986b30d4701824504563a92889c587043941960988a5098a31bbc889471f8e3e314279ec6ef1e7a14b27c5c5871f153aa62ae83fb008a4192654ce0b052e33ca3dbc1d102121eda60ccc53048a38a25f2cbe505360ab460c4c3998723aa4742822b195130e68fe8c2d045a30e28fec24523f93e0e0ea8f82a48f3b8476b83fd18854916035815697df2fbc1fb8bf49faf0ff41fc8fd69943124c2438ca0986b30d4614822d19454906671822b19d92f8e5f1822d17e947c667182391999380e73f82391c0539ee73d8d7b09223a0a4c3c1eb05651c7e38f898723e148b673a82391c0147f670382391d0936de6d98dbf091a36da618c241186147ce2b38f1ca3d715747fa51af8ac2156c74251a98aba158c2b48fc6a327161c10f4f7ba32612642478f7aa3273da42488f60a153123c73e4c51a15231448c98c1aa15346a48548df8a35309141158e8ea32f31441218c1aa32709141168c308c63182c3184e5f9cbe35cc2488e66a317142c8a4c1d122913c0e16f89089de72a4c16f8a1498933bcc6288c4907ee311a779cf0307f60ff47794be597ca0a5c5f04a1d97ee2874616517d858e219a832c02920ca07da833c1ed20cd45ee66c83f919b5418e3109062a2eb00cc604516d8ac607da8b2c561212945660e886c49d6b3b5c76c83f918853ace77e8f0507f2314a149c2931d610a667138eb3052e3c62149c2991d6a0a4c714514b8dde17fa565c1d122951b1637786c490ef2b2c43b46e38dca1b8c8a7d1e908f91b162e586c49bcf379c2468dd092a325444924b7782c613d45bb5137869a050a88fc3f91a8d445e37786c4a2272b6c2954187839a061a3c7c26f02d60e741c1478d84de0e7c159478b8f1e1e2a1b5d1c90f1a0daa7dcc3a320f93ede63980cf1a5938262db8443082934ee37286e30b720a24704808b03911e060eb8780904b34ec7db8825086210b47dc478181421e02104d0350775011e0238208881f103c9224835814220d2884c8a10726231287fc5c7241d3ec67d888c2a1fb0e2c1c68966a1f7145454a4a9b8a2a13fc2888a9aa1ef09941a1825e90e3097c4388b188f2b1e5454250db839a228284bca1914020e345044f1f9b623c7c18b8e3e8587099c16150938ffa1a9a833cead00412c6637286e3163243dc111449d8216189c24e5017a02e14b23a0c74101a5418e07d8480a0c331cc1fc8f689f633ec452a504f85c2251a822ca9705c228627d8c2e1140d3eae51982e114013d367a68a729f0b171c50c48cb9f0a232a7b7cf6f11993e1650882e115153dbe7b78a9283e324940f8889a9edf0b8450a4f4d85c2282a272c54509c93d2e1d482b89d930fdc5cc4ec587ee36ca75dc38b14b5) (ReplayFast.packedGroup 6 0x3fca5aac5c718a12aae37d90f48e974a743d1408381060144555874a862b371c72c832f1f590c4e189832b06210c4e1898d81062a35b2189c313065a38f2555c05100fa00ec4c6cb2d1049137e37384df087d1d2e8d88bc705a602ec03f4083810601fa21fc6190901108e1ce90f2812b05cc04a42f189e2142c281896c81074104041925716aa0af62b68824846710bc2118bb6810708cc15e904105da19e415a805100fa00e48f28daf0106108c1484233846641041ed82f10e9623a42678c231de50af611982bd20820f6c47482f10e9610fc2678ef2887f07544d98d1d131e26a43f387b3087d0bc6119904111d20bb49258cf300a201f423b805d07b6114477981d5131a26cc68e87eb0f520bc460b498d99da037406f8aab00a20fcc2a582b913260ad41da837306da2f424c1c6f10cfa18f426942bd999a08cc4c18ccd19ba11dc6748ae900a201f401c8cc10ce619e46aa8daf065e33e415e898c9307260c02891e51c0219e46d74e01852210bc5db4dafa3be33b4028815f15561b9c2de8ac505720a12676c5890c9e408a562c5bd06ea0a224c1d041056a0bb2119c47704663334700479d93061e745624ccd80a211041f8854b23be1062119c477199a33b4211823299db01448f24ccd999a089c6d74ccd99da08fc666504180a2057c22986f72082181a83cc4df0965308e0ea89b3131e26a468e91bb17912dee6118b7a8bb31bb40ea85d898070d644cf45d9816a176460143cf8ad20f3a51fc627147d3d0e7a18a329e9323a4174889a9e8722fc17489969e7f0ea41584a3f8a0a28fa678c34719e13ce68d8886d20560b3a732ca55124a0d645194e63a35244ec73285571cc53cce31a863b0aa50f3e01b9145079d3b4e8d8902a9d730ba44d54a678732299a74bc6db059d3a4e2de838095872b0c0f84e75941e0b7c5424dff941e0b7446442339cea37fc1198e629ceb08fc1138e969c03380411f82271d41380673a82331c0124ee2a8893a9b5f08cc6714815902a285c16e88ce99eb02f405b8418958b260c6fd82331c95260e11f8e9291c315a456248b781760b4a3f8c7f107a90abe8ae8d1c855316543779078853b0e1c154829d1c190aa61578e2905523442452c00f0c0d225e45b88e1114a01ac44b48e180d2019c47048b7930622dc03288fa98bb3b4c18b8d9e96f733d4733493b84e620e2394c93b116d071e20d8af70e51009601281c6965b110402d4af78b86437c20b47f5811a111420b42f5844242f402987a2800b10bc00284311e6500162188005205236a2030c2f508824074003800924920fc2002c43108520184004800515ee4072002c00508621fd42558f488feb10c403084291e7e024c75c83bd000a1fd462e856d1c6e3d1409a85750e9e2cb43058b7a8feb10c40028485008a38dc3fa8b7a80c30014250806108623d0a030cdaf00c201140028485086212ac7a487f51c6d01862188f3900c2150c80e8007086210a42a583f108823cfa797c44107e136be0308543086231769158c5c80c310c4030800516f712847a14061800a121423180e70956018257bcf3f05ea3ce23fac0e7078200b40f0832f026a1fd457b874e80c310a42188f3f1c6e3d247a1841b0c1604d426a8b7a800b001400583d4800b01849478daf01fe10bc218805d25023cbc2c883d3169a0f540028f4280c34a3c6d7805d01fe10c47978f43250216441e98b4d00c20f52797d0c1097a3cbc940d0d31e893cbe79783fb1e713cbe2ab90c1096a38dc79c8245250248ea552caa50ead36be218919518b9368e18c832b065e368a188c311062e0ca479743119b920c446d752a784160b4a952c1610726062a104c20920914a8e2a185510c854676122919ca54326d417488d0a2d705f485dc94921fa255a36ac6d50c21148e291916a9d4b142485d430788a640aa0d2c61b060d036e24281211d49035606a81a501b5463e296849f0f961fa226ec52d231e137294fc31b1c5543fe37590fea30f15042a686429ef71bbc8c348618502022c4304e8b845208ac6214c3198623a2a2ffc2e10bae1bbc2ff92749b6f3dec6db51378a96154418281ae9ebf418c1dd4f378b4616a42a94ebd9ebe072267acc231e6e0c5c6eb45618ac2156c2b28ff497a344dc0e44b9b87721bec2f086e6840f0edc09c8207171f19441a74195a30a06525b3d0dd0c0d2b7e67a8ebd1cca0a546a0429195be0ad41484b558882410256fcb9b07720ed45af8ade85232e6c1da8291216a2b7e56f8b8e85232e6c5b38b5517a20a441dc89c2a4ab005c004811c95bf10a456f4bd181520af45aa46818bb21a025cbd255196a060468141e583ca021437e4af58966134a561c3591f61071e0678aa0836f06dc56181c7172e2cf436a41c795ea10bc5e841b780ba071c28f81b70a4a038422c4b4b8ace2d2c3184a3f8dda28fa8b1c0e70922182c236475d8aba091458991630eb94a7623b80c500b54a6e0b681db0331209e27c8826a53318fc31b8552a52f0ee42f486e6a52b07640cd41758b020fb20b8c17502e128f60838a3ca52705dc34c8380a5231604811528f8a8a0f4a0b8c171004145b63ac916c8d2b1a4434a8552a51b00f4810528b8122106a592c0091649458601d9160a51312b458a5287865e2d3a17bc0e506660bda942c5190a36182c2334885910a410a5a9c24316a5))) (q (q (ReplayFast.packedGroup 6 0x40b60db902ca04b06dc81246e7836e1b9a0e4c1b703912ece1aa8bb3048e465a751c1b70c323a8a953c1b700b20fc22e0c6170b814a0602782572245489e2a685450b5946b63a887030be1415600b82869d9f07c408587948a43001c8d641b78a4206da762c02904822d2a757c2b9056a09dc1d44bbb86b2294a5cfc9a706ba246257fc03902392bae2c185ac95c700bc803452582623b12290c5250a422b8c20a8aea95c72b8c575caeb15fe109c5dd4aeb886210945754ae38a861484292841700363abc5cf843115c53abe215842d15fd326e1ea83d3000e415264bc6ed22a501b664d87dd0fce01b261bcc97065e30da620c25d00fd20f6073848f08d5098625090d2802b005444040d7813e035a00ac015244e09840f58ca910ea225c41e8c40802b00540f485ab250136862188efc90830cbc6d04015802a2102444ccd119fe0c6468940159112098400a800d00f23104953884b03da00742a481eb001a3abc75bccd11c4a10c47144eaf80ce3abc75b8c5d024612146898295079e12b477f4eaf80ce0c641978eaf1b1a048c2428cff052a0f3c80e8ecea54f01944254c4183da31028d0cee51c360c6476542619082468413092a6a34309840f681e910a63a2c33888172342221a8e1c67304b9098600a81e9001a19cc3378260a3431f540f491a09883306c8e18c40a557134409152a99b3e363418c8d6aa4ef420c93b52a78faa0b744295281a502097a94fd01d10492f0e2b5864280b301645e1438182ee1a64902847f07014a76284909ea533426c0cb528fa27a065a937c0930b7e0a12717ce5b063638ba26ec16303a21372236c0e708d949ae5008a271452286c3408a2ca42729ec50a8a530d022a22901c94712aa256c340895ea3333e7430351898dd6171c8e350398412016c32d4b558a122d52799c3a30339129e01e80f1094e048a2cfc58303d215ac33490390c2216f42a9459d8b06095c2d645378b3e14dc2ce45858b0a49aa1e1c3c31e65305e1e18c1692770f0c49d4f3787863cda8c2c3c325311a561e1869496cf0f0c5b34171878605c20cac3c3032945561e19212a27b0f0c8c241178786045a325c3c30c9544ae1e1913c9ff30f0c7fc4d1987863462833c3c320cd43b61e1918891630f0c45841678786059a2d9c3c30b652f6e1e18bda9b0b0f0c6c250dd8786480a6a5c3c31a9542b61e190aca1370f0c8cc50818786437241cc3c3107141ae1e1909aa07f0f0c84050138786404a09fc3c3027d402e1e1900a80430f0c01045538786154a324c6492011405e9378ce6a00b0f0c81c85bd25313ac616382b510a9350614f82a11a813aa694f8e189d1707a438f8225249d38f6019887d8c1a405a424c1270751211e423884906ba21f2423c35b06ae211a0dfc1bd037d191e0e88646901b13f4406439b8736214a189c38706251b5605486d49c67089c74542a983aa0aa20ffc1ff06dd30fe61f828c96a715745a94b9b89562d3228fc51f173520f641e87d49c1f0f0c15d87d521d91d160e887448fa70744719477b8dda1f4a0f3c1e70ef50dbe2dc836e82cb0e640b24c99839a3262102c615040906b61d881ac9533144454c4df9848a3aa258cc5871631261e5f28df91c3608d460d428f851e21d442f437d8dda4552146ce0f06fa0a32444c7d510820b84447484f833a066c80288250f861af21bec37d130e217c1c4888086fb07b40f5837d06fe2222130c07904c10e6e3ea82df111d0e4637a907c86fb0df41468e0e86fb2244707828b03da07ac1cd839106fa213a71dc1ed03d20d7c40b4e0f930e217a5f1c6ed0a612f866bf830d1c751e163c283a48f0305843c0439190be22441c8888890f738f45f18be090b31a1427e840922551f5643d86cb893607a48d881eb207e116a147c1eb19510a360f586cb051a335c1478e0e851b0a3442c46cb83d63ac2360c10700ca055235cc68d0d711abe0ed81968d5b1abc36086ac887b0f743d987d5087a1b2c8355281801a005403c52419da63f4a907c58304ae43328f8c4bd0b6946ee32f866b0dcd46a6326858e80f700ec03d515d9fd2355c2148fd8a1d70f0c34986971a31405e18c9006972f2e5c8754393872628d2747c1d10a16028480b4815902a3a3a75cca851d7223227a4cf49124945168a28c7507f63e428a2c3f907ee31ea89dc3c30c6e18fc6a54f5d87f63d72764cb7b1d922e4a871c6f721e931be37b860698d331a41fb8c6e9edb0fe41fe8f6c8c8f141c3234c318dee16ac87a4be59d1630c250ecbe514392e2e32883508e372e2c38d4c8d990a32341fb8ca296ef041c5bb50918de6181a762c1d5212101de1ca80769b6b3b146da50a781764a9a849c39321c541a684987e89ef73dec40c504188ae11847d7c0bd08993eb62eb8c50901b102440641bf837e1b9a40bc65106990df60b5837c8e8306340e787408267205c0994e0b8ed2429a563c31920d115ee2b28ac6808f15ec0234da38f3a382a188cda3062138f68f88245248138de7418e37061e392225cc4b91ac538062ea9116994f358c65380cf1e2d36be13782b099f30e4c9074b2f81422cba0ccc1b903620662676cfc1190a0f1e1fd8fae87870f0c1e3882499d3031435f4ccd955240d407b812698471bc45c08606982f15042a685a116cd2f46328834d21de06ba5e3d25d032d2ede6f68f470636) (ReplayFast.packedGroup 6 0x4c2a992c28b26470eb45ab5321a056209298fd09d07f63f541508cdaa13b0a7c15389fb213a020298ec6f11c610b964cb82e514654c6e1628352a633178415d87d507721bdc32586e69d4b07547525311a1920882741d31119b134e669c8d3f07f62fb2730ce831cc2125c7334e83892a12647415317892a373a98acdcf09323f125ddca311776248a8aac6930aa5195e00391548a47148c32b8552a5cf4b9c09b53138aa20a1a988ccdb07ee338a51fc1d5147d0f860d08b9307c22e6213dcc3104f54c3e1ba92f6a61b075444d406d8a1201b2984c6190965471e1e18f9c9e531a5c2a944758d2a11d2576caed238e0c6c79482a71a294c1e2e18824a607186492fd197218138167028de2a44b32f466484211981471e65c82a71b79376e6ed8495092e3da26edcf6309323e02605c4931b711d7e2c283f08cb319646e98c1107f2376a32cc65907fa0fdc605465998120fec6e546558cb219542a942e782e213aa13dc27b0ebe097409b820b05cd20b62dd86e68ebf09ec3af825323a51d7e13d83b916ae0a2c12f8265041617dc758925f13e21d7c33c867325ee19241ba927f245e002400b882d080230dc19782a7202d140e28187da84f74894983807300ea02ec15d87d5077217dc981825d041e082c16380df04f6059c0e48bd5204a048c2668ebc84f717dc15d87d507722d5c14583ad074a1bc4347827b0dce0f0c86c500da25a40348e3401f803e17d2981c28b04a622dc02f922aa44b4c1c03980bb05761f541dc930f26120974105922503b2059c0e49303002e024c0a184c5099e4c32981d22503b24c1c15d87d502ce02ec1dc8b57201645dc0cb5225a60e4c3c984825d058e083c5ab828b244a09e41d2522585761f541dc927f237615c41d69303074935066a09224a6134c1c987807301760aec3ea83b916ae0a2c129835f192222dc36f86db00be17a42f290ad262207640e49309002e09e40a183a705fe0f0c2608622a6130aec3ea828b04a622dc02f90ad0db61b7c05d807300ea0ee48059067232e4c22988c2bb0faa0a2c12988b70bca17a45ab930b07594c3e15d87d516ae0a2c7e9911d041e082c59d86db00be42b47ce86170c6a30ea90ec3171e511d7e4fd808107fa350490e875ea61b1afc22b530784be3ac4983530b87862e02984c6730c454c1e13280bb07722d5c1458de5075a0e9434792f68803100465782a71afd4c16330866d0dcd4c0e13d92d4a603390472583f71c854bfe5bd81a107fa2e4a97ec01702854bee8bb819303223e6297cc37303914bde33386790dcd4bd61da9030a5e728cc16d8a00a5e3289c525835912314bbe9088402a5db17cc53952eb85b6281a8a2c1b91162218282fc6d70dca181a738ce71191f417c64383f7191d228e05380a3114531de8a28c771f114ba67ce9210a5cf484417352e58ca219f2461c6f30c0e017c84086351f390b9e73292e305ce230c1ac88bea5c7226c1738924a5c3088489e9013039145560099154a5bf13342da52dd8db21b3c33e52db8b7a46ea96cc3fb07c13e660a181c898ef3e641fe8c769eb73d6c1978db0a5af08fc11e8c7aa5ab192c83552d38a82088a706c33d24792d5e5ab8e0c9cb70c9c72d52d1a192088a967d0310c0d3aa607780208d4b1a7c3528ef098bb3174754520da41a33942ab8ce2a41b15742b18d64920307640b5819691fb1bc447dd03f0d6923de19183271c55107634a841c91e723dc47988fb11fa1a044804a619c56298478e4b45968a4832966ce231c4a109c668500986460c9c80451e399c2478c71252cb827e1322964c09103914b1e0b884e8a40706f40da819696b72d6c39351f581e6050a819d20312b13afe16e8a0099ef0ad41b982b898bb0cbc62e49f5826e27d24fbcf7702fe34923b8c56700661dc24fad1f51dc527ce9028b5e852f40cc70882d2852b186c181417382e60a5c6a482951d7d0a5e14b82ad19ed10762dd841c89c313840df49dd86f60a1a4e2c9f713e627d44e2868113b94b1634a84eaa5870ed487586e6a57f0ae415a83a906ea4afa960c3290656367a95fc6e70d6a0ed41d452bd8b5e0eb2766ccd51c9205fc6b74e6f9c360c7c6b54e13863a0c2c766417399b639bc14d8e1282df05cc0b78020a5670d7c8d14e2f83b24772188c3111c5e35c2655d2b3047a08fc65552bb80ae014c0e452b981f6188456b483d8c1620f295bc02d02fe410a87cc4a1232937a62b290f89bbf0c6c6ef474b854a1d2c23b4de7807240b26e7cde7256e37a42498dcea56f121c2448dd69bcf379c6f752b5811e0722959ce2b1e36091462a52b18832105c2dd84e8a55f0b1c4cd52ad839244f481652999e323bf41fe83f718a6493478241b79a1e34141fe83f717ce49346834059836e01622cfc1b70b3d16160db8584a52f06dc94c5005836e40128ddc1b7237548be0db922e89bf06dc26f443f836e10fa678c1b719e13af60db8ebca33706dc8cd4861836e21820d2c1b7034949b60db9296840f06dc103514f836e453a5c8c1b717213c260db8f088c3306dc30c4611836e18428f4c1b724d930ae0db8c2a9c6306dc718457f836e15fa2d7c1b70b5d186e0db861aa2ef06dc8bb51dd836e47728cbc1b723d1426e0db909aa0df06dc837481d836e2072864c1b7219120de0db8836a0d706dc8355071836e41c2818c1b72061)) (q (ReplayFast.packedGroup 6 0xa2c654921121ea17744338011236a16ac9088ca903d611542dc828b0dee43d484288670012126c008801701be07fc2fb835f075a050c2668123140d17de90885dd0dee16ac87a92e910461cb224dc5dd24b20f0c82d4401a1f6258a150c56323e50a7e32a834e84db19ec5c7413782c21d12040c08f2195006e09b83b90102006c00a826d16ae0a2c45385e10b4a168437b866320d6223a09bc28b0102006c72e408184da19ec09b826d0b460a8400d828b25c627c424d845f099e0fb414f825701022afc0a5880b08010a7e00d82a123a60a7a24dc26d0cc60a7c00d85eb234a4b9a14fc2a100361e62140c6112611017e544825a8037006c24d826d053e0a2c140805f077217dc5ab91df24fe40c224dc29f01760a0400d826d05163fec02f82d30b0616b42b6898d157d0a7e140801b211d0a0637b826d050243942c185e12236006c5ab828b053e43348ef927f1c610a7e1408c250516006c13686f70b4a1784872849b01760ee45ab8de5120e1994328927b010204dc00390e7203a0a7a140c26d0c0617dc00d826d16ae0a2c172894523be4bd4140494596ae0a2c172826d036a40c202fc05f0f05241e2d092c320d60eaa46cc94511b204344834d418aca15a48b28e88971b0e143498f28957f0a7c0404aaf97322dec0d0914317322dec1fc81a09513160c615491f9292256c6c5895e911f0a9c1d342db9236248448f82db122d1e2e5478a7b1512298c16dd10d0f1644b200dc26d00360b6c12b8b3d2482209216dc28b04da0a8400d80bb07720b6c5ab8de5207a17ac44741118296044200dc26d051617dc937801b14ab2cf4412401b96ae0a2c2fb82e5054209b40da80810b52485433d903104b61f44433801b053d25f6163825a911f16a433185a320d640c41d586978d261a5c79b42a7876a1b9c151d07122a90a862d5826c853f35041fc829f1a820fe48bd82a11a9109ee97c886084db0a2c151826d23be09ec2fb82850a86020c4be922b054d1f8e29091be84db1f8c13682a304f60a2c2fb888f2421208e12e90491045223e77a88668fc7223c3f1867304da09ec5ab828b0bee0b9482d488f8fc6199c339835f04da1bdc151807304f62d5c14583a7075a07642fb9071076a07ac172828506da0b5c373801723ba017c99147e384da0a2c33b88c3051609b433b827b054601cc37b825d10ca197c5ab83a7075a22c483881d90bee11540fd80a905ca0b5c97590c923ba0504396d18509a509fe48a891f12121a0448d426d851609ec201827b111e1f8c39682db04da0a8c03a805d16ae0a2c06f80dd026e09742fb8abf228a072409492f314aa194410981412026134c4c191af074e007c13f91852011295613692b125e5281e0b381968e5b1cb4447c28b04f617dc93784d105464654412472d84f60d7c151828b16ae0d54136805d0e5a17dc1728a930ce619e452a91030d6a46ba16dc7d505b6223a432d0ef0cfa194411147e395260b6c50a472d8546017413d82db142a2e3450342e58b7a362216cc8b1027e0722151caaf0e5a09ec37b86070bb60a8c16c82e510ca1f8c0af42e58e5a09ec16c828b10ce0b94008815e85472abc37b86070bb61cb400a8c1704f60a2c12f91b50fa20044151828510c946d612f91b504c91f8e14580110fc54c8e0a192fd89822f6a95ec01125f915862b08b7aa333407412f800725a1447e82485b49b130dd414148558c324302396c72d11be2abc0ec827b16ae0a2c2fb836f18dd1cb6557827b16ae0a2c6c4911f00be176c42a82850012004480e815f0e5a25f2874c6f7233106d60da81c501c136265ab828b074a2abc1458b57223e176c13d85f71b1243a288fc6070de60eb2874caaf04f62d5c145825f04ca0d7c111885d0b164af254fd1e7153d086e95d821a955f2abc13d908f06be0992557c27b0f3248548478b570516097c13281fb247a02a4432911f21d22abc347836d25e61bc4864822300221484433930512e143a613d87990516423c12f9215247a219488f9322853f0a7c874532783b2065a992c54320394c7e346930ba4b62092975d0c918554ac6732835925d54876958882496d72dac181509d957e06cc84e511f957e3b046f281d9213b0b5c2a58c2a84f709ec2fb410f8aba043a7eac6d906e20d3a69cc05304412fbe2a590cc8caf004432b4aed9c9e38b418d8d6e93f746c41f8472da13a179669c8bef07fa447a02cc4cf00b20fba153c72d054e0a84741427ba1c609ea172c9fb263e020213dc27b0516229c05d83b916ae17940ec8de5243a3f5413d828b114e02ec2f28de50106076415d87d507722d5c163804f23ca2bb40dc834702723fec8ef927f213627ec6a091bb07ee0b92576d1dd15d93f56145827b114e02ec2f281d91bca0ee45ab8fd5243b3244920906f23ca20927eac27b0516229c05d85e51bca020c1dc8b57058e013c86691e50a9627ec6a08ffb23be2b741fb927f050e00e48dd836d05cb2e6417246bf9c9a48746de45e584f60a2c45380bb16ae4c9435f86f123be49fc2f282c71c6220da2f2c2bb0faa0b4c2f485e495db42d441246bfa64a09ec14588a701760aec3ea83b916ae237c378930b1ff640f48d887230d7e427404990b50b7e3f5493f836d0b964c4486482e506c2399429083c315d94c2e37883b90ca20e941b6837506a60b1c37345e58bca) (q (ReplayFast.packedGroup 6 0x3182502c1b72412114c13f82b520561bdc33e8b9b104910068f38400910f1bdc33e4871951a249a13fc67b110e09fa1f0ca7112e228c213fc45504fd0b662148e7284ff21c416c845306c209fc0db85ef019228141d485ab0ce6484487883a9044a0ad412f902b06da016c42e80070a420f84266898987aa20921f0cff7104a40742aa83e112e226221f0c3e1147128160db82d906c207641ce8df71d5a484216cc36104b2114c0db82b52056037406f905f10ea094c872827f0ce648442ed8a05039228ec16c8a1e947727144cd92bd099a13048ca857117b5194e17f86530601287e9098a70940b22c47a049899476287c50286811481221e37988870c0d09fe13f836111234844443c67317010e4e1c98a2290e30ae40db42d980ea0ed404a82d8901b2034514484ba1fa299a406ca35101a28ba141ce8d18f109fe1b085ab0dee43d4141845306c20d54908827f099a212c0ec8121171247846cc8deb1bda303c66280250bb237641fe8c9b1ba109fe2298a7d04fe49ac0b2884b03b240ca425cec110e10df6284837c85070d5402e8283109622444c4888685070d541b080df01ba114c03a807300ba1bdc0db921120be0ad43398283099a46543e08b67157e194c13a82ff25fa34ea2ecca750a1224645058a690bb229d27a0c08f05113ca67e293151f76373a756c1b711be34ec15a4e8d9f4639543ae8f96887f465c21f4e8b847a39fa61fcac505692b5e37690690a590a0e53e827f0dda2614881906483fb16ac33b86f320be482460b92e9103a0f0a0dbc1fd050630fc87181b70b563a2a0dbcad703f602a40f486f7036e3a2c229845500b6484460b92e90bb646142698c5d209205041dd903920c605dc1328c7581be03740e44c5d90ba013c1324ad783fa0a0c56b8c3f8b56260256bc1b704ba3a2a291c5230dcd06de0db8c311d1506de0db8e8b04aa094c229805b03f602a40f482830dee0d7c4f09259182e484445292d10bb63124003801307aa36248cc8545095a2b5c4b889c8956f1bdc60b49db81fe31720dbc67b036e097c745485b90b627ba0dbc0df036e0d7c74549c59d5a0bfa0dbd0e505061bdc74686db0bb617740db885f11e70f0c35a41b785060d5402e8e8b08aa037422981b7232a133447989db138906de141800f13c201d494c81b70ce630fc55b83ad139210bc6c98ee7065a3bfa61fc6db187e1b9403a807300ba0d5489e8c749d1b484474549c5938a23cc4c289ea9d1707f414189809bf72f9470d8c1f046237ea719c1a30cb20ca463b4c338bc2444a5f2cbe51c6608f411d8c32964f045c818422796ca089c5934bb386e20c02483c091082d1b0e95d821e867714244f741fd867616842d281fd0ca21bdc22986031c62006448381e9054e1b0c88d85bd050e002494f46c383fa0cec30189070dee08942d086510b4a07a415383b72246004c3614907920e07f419d86510cf6237c1a849fd851e43aa483c1fd0dee0cec3018e310b421694328822523be493c15389072502473488d490783fa0cec37b82250b4219442d28603249e0a9c67983b721ca1b0e33d8b91035d0cee0fe86510dee0edc361881d0c0e49642ee833b20b51b0e0fe86f7044a0a0c2f780c908a61b0c87a8607114a49642ed85dd187e2ecc38f89fd00b6087c19e8343141a001c05c8d8907aa38bc256890706262722717c3ad1c5e0e9a506cc4913c11b0e0fe86f70506037c06e90e3114a1bdc11286c323fa181a361c22523be1bdc303925910ce368c3618e8d13de27241cc8f4123b624e2361c3ad074e30ec19f91dc86773a2c1e141fd88aa089414188f913b227844f5835b025e362c50691510e5e1b0c3be833b03f607f487289c298f7045c33790d698cb04c40ab843d0e5d090e63282431cae090463d4243848609346104c659eae38fc1228c649dd312642488f8c8f0b1e141d64ea183f6087474ac0a92191362e89988f8920324041d34d89a30a2d326a4d08b104931d60e4812918e9340e122822b1d4131d663a89eb0dda27ba63ac9eb22a223e2622cf9118ea08e474a4c2782e2139a4ddc79912910e3e1c7894893730edc8098021039203dc1a949a1a57a0722475c1712515213647589bb134226644dc89b7025e2132546c9b506b6295a53eca7514fa295c5468681143109fe13f891895772aec3f04c25a0de3e625b9cbb313f92d5e01a8cae95b317848fe4abfa0ce00848cb8bda92cf0ed40e44655a46219f22fbd22d184d0dbe1db85530caa186c0d7428399520a0c37b85f7051643d430388670012004403e836e850732a455f86f70c0638c42fb828b03d616f4875828324fa0a1c10a800900fa259c14e4abf99522b6455f836e893715bc80e436f83d61bdc145829d11be43d430385db06de076424d83ac957f17dc37b81eb182e0a2c14e8b73157e2d5a5b9d27f017e0b925abc60320610a16992828495b32afc14e86f703d6305c2fb828b219a439417291df10ce4b3a55fc01b15b22dcc1568b22940f0ff462949079c3a3bb46228245120d263670e8eed048a31124b3c3a51bee0a0a4a2cd91065e3bc2483ce1d1dda3114774855d00524b62447cc1b1c420fe470f48239c4e38841fb8e1e8f330e541cb89668527006c14945f78bee0a7600d829d1c3a340c1568eee8e5b29a453a8a7114b601b453746658c9e050a2fbc6f70b56) (ReplayFast.packedGroup 6 0x2bda297c52f11a90b7e16f89969e4f3e648c24dbb801e0bb488e902b18c136d66da8dba8f8b0cfc81a87c502ee31d2702cdbb1c960c5c793452f91c6239c29788f098070d746014dcda44a3814214842f1b992ae658e823f15713f1610b91a89cf30ad47e282b89c6b35dc73c831b1c691c6600d823f079d1c368ef870c882b20b420a470d8e1a33cc4498da08e1b368459e803b15ba1c346d1923111ee265a386cda1232a128433383611b424794026922b0ade1514679924f00762b7459e807f01be03745ed83b70e3206dc83783051aa624548ee870d172e27844f6859512611d2e358864289c30edc0a0865b209231d45548a4106ee1d2c1dd42d185a23f4a21fc4e1087d38865208c74836f037c06e83b70ca206dc63a8d53060a0ddc15b49679b2a388478340f781ee03cc4b3830091ef23dc70d8d8f065e3b92773c82d083536867738d051b423be2773cee7085610b46884ee79e2a10bc686491599520db414e435786ba0d5c48a4df39c3a0f3c77342df94660b7c5004c5d8de219f25d2cdf3174a3172833c6170c8528de191830d1c3125a64948a37020e25a2756ce1b1b1e0c5c765482d8b6e20b261fc28b1d5921b64368c3ea07b003c88e82eca0731a3c3214155820e05522ddc5b70b764bda819cac5057123de47b8d6b064a367a710c32f1c4140661968e2aa013003c32b82ec97bf05540ea8bde9cd339a47134b9f973e289a7fdc04f23f638c49884fc584de0ea24a2c9451c393efe31d906a9f7729f41824f998b7a16e49824f9794fa2aa27c8c35d123939a66cd832f1e35276e4ed92a8997b10c42128d08993700dc65e49dd8b7a27725d2cdf3174a12547f84c91888249247344c3f80321b9a5f7cc9b12c909ee1398c3e8103037406f8c7504f602045f78c909f1b437c85a8ce89e7f3cfc4c04f578a96150c2d64f53a3be2b7451c4f3f93b20d6c47c4f0d94e629d45388a4b12321bac8814e758dce22dc5624b579cea26aa018c03116ad32f6017803319793c2622b85c32362266c2264eed82d63d0276dc4d123293b16028815e8e1b3c6c6cd8eed1e32343c3868f0c9d5b49bc6544e959356293c1ad891c9347454488189a2890715342414e8da15a0b4a6a5cf531eae0fdc7a84cf1a3b2361264dc93105be251a62ecfc9092e3f02168d21b009e486405d82d0987f085c2a94c179a023b6c2138ede981f002c8684bdb80da01fa5dbc6f7258529862d592e88c9319245304bb3864a3b1226ec4f509b92e0e365913a832b0a340ca46c580361b1214cc01b0531275e2e589d690b7006c80c47998f32216a55fc2c5213924ee27e9188923f006c8ac48a580362292479c543127520e600d8b8285df1b2c6a542eb8d9620e2118c01b05d508be00d82ee845308bc11842278452089a423c61f1765207e0fd8e94901b162c373478b80da40f2396c3b719e11766285881e8a530e34294400f8036003a275c329065636fa22aceff1c3e0cbc6c943e1918e0b74505406d88aa01b213fcf2b132d06de38c89b880db06dc13f865100da0edc40e86f707c2496430385dd10ea23ca229c16123950f862d285a1036e01b413f8651076e180c43a906a84db248c518835d136104f61ae892680db01b413f8abf0dee211c229925921ea181c2ee826d027a237c8f291df05b721b4412426d8ca206bc1a9805b23fa464c003801100a63794290886d01923b0433984eb253e1f041ea84cd07c221dc8f3852b0fce1f741368971101a247a136cff7144e176430e8b9303422a845db406d84fe09b40a086f708a62f6409c81c1036206e42d085a50c0638c400c85910ca22afc42383b7036e21d446f82a70d2a017459e91df21360ad415c8267158a0e1c8728f090b3e3184396878b00da2e6416d835d135a0f744d4406d945228d4517806d144509b613f8abf04d92f3696b8c210496395a1a5c34f120a404a14fc29f03d20d2a593c2b919ee0ea2578c919020e256255fc6f7157e181c2ed81b721ea496457882b914fa3ab457d81d9002e0ea45549270957f09fc32886f703da0edc55f4af18dee09fc3288847076e06dc57890f50c0e176c8ef8afb856a29f41444af18dee07b455fcc17036e180c2d286e70c36154c2de82b4951b122c98b8fbe94fb0ad41b682b894cf33cc158837917212906310920b2069211e13f835f108d28e6482912a908f09fc0db88750c0a01cc03a85ab0dee484460b92e90bb6461426981b710ea412415a845321da40e2302c5ab04c90c1e5af8f3e84ff0c1c37b85ab21ea09fc18385ab2422181462e82628c0b0c1c13f85ab0cee1bdc60b807304460972183c3070c0a211c42946058c0a290433786f314712906379827f21ea181c2ed85dd2226471c6d188529473045c35a4a05873e0a22183c307140a180c0da81b70c0a21d45934307860e281630286f3036e181c2ee85db04fe21d48e3423581ee0722117c0a9046a08bc558423181522d941188ab48c0b06dc5028a3910ea18142298603036a3b042d28a67223643941388a4124f634640038619203a4872533c1b70572281451c8603036a18140db88750cc64b0c81883a91bca02dc61f4a41836e09cc88d4229815208a41178b2294770a4451d842b085a2bea51dcbcd085e2bc251cc453140a2cf40db8a1fa6420ad2183cb3d060d089e11380a8860f09fc0db82b5060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ea1abc35712160d6c50d45d98bae176232ed123002644da308c6690cba41ac3088bc28e9b175c88b474b861e386239bcf5b1c7d1c361928e1c8dab06dc18246579ffa3b522ceca7507322562189c651215a0c4a297ccc7062e346a294d0a91cbd13b611681f289c32a644b7447f88fe0a1a189cfc520d50c4618983108737041c16f437b82e213b2168c65113710ac603682ed001e22da124c69509d108ee1db81b7237908d680c8d6a840f23a47818924836f03cc11a408391c2386a040c1e906864ab203ec08100fa33cc449407d97b61c34040803900fe037406f808323be33cc56e807d15fe048c026900909a247747ab8457236244a2041c07f010200e43868bdb0106114403e8a1f2011020e0408039036e01fc06f80dd010200e43868bdb19e62b7403e8aff009a47740418b8b095e488c7ce8c750cae064482682de81071c340418081007201f4026807f01ba037c6798aff23ba2f6c8048add23be0d841db8c75032205b478482b0836f33cc091408181023b6c0db4205964e0ea41da906e836f02048ca8081246201fc5ed91e50e1a013401d8add167a01740db8da3099a2e2c7ce92dd132e22dc9388ef311d246bc12441b7810206dc2a2922a836f2f6c8f2870d2012013467991df249e01fc01d8add036e0d82040c07f040e11448ef8bdb040a3d5c20c922719e6020438682d106c219bc26790c104750b4603f820708a2477c5ed82051eae1064913808101be037438683b7099e497c33d866f047708ec4d582879e52373c24b8a8c84770a1c6db823b21850a1e5158f9118c10816103807f08a21c345ed820506c2287c00d8f3f1b75081614382070a6601fc67991df08a2037c06e83b70ca2133c10282d11552481420a882485a319cc5c781b924390a1e103853300fe33cc386808317b60a1c1b082d125ba3e741838837116e0a5483489a685a30a1c1b082070a661c343ce90ef21990a1e5ed870d00fe081c8ef853325ca0a1c2288a1e850f0edc06e800f05da277445b834318e9081e040807f0e1a020c5ed84d319e6081c33d866f244e0a1c18182d116ae0b7c92583cd16f50b465ed82070e1a020c03f808109a619ec143920f0afd0a1e1cd9048840f020467984d300fe1c340418bdb06f619cc270820716ae0b7c92592191b4623a4601810b1b69081e040807f06f619cc2698cf309c219ac8ef924f0e1a020c168828704de09cc1038da3116e17a48e389970a5e167474a89b110e2300c29488e68b3b36d44d5810b11d114be5cf884c840f081c15c428785a20ee4335800f0c2222dc8dd90cd0b7a150481c828686f70204269870d17b60dec9258bdb0e1a0b7c0408b5700fe020c764839b06c248640cf8da302ee36da1cdc3b7028238841dd437b810233cc2cc807f0e1a020c5ed805d0a5e0d8433e8f9d0dd21bc445b90cd0a9a0c0c1bd839b1d922e7c786439b81060174513839b132a2674471874d22050e6e5d2823f073514be1dc80810b32134c03f80df01ba1c340418bdb02820eec63a8a41209219e48f6843e873739846ba83f71ae50dee5158ec914d5081e0fd90cd0b0e1b5486688370a821d2a040c4d1010105de60188e8810301fc06e870d17b60e6c0bb80810c7e18dc103920f0cd219743c191df1d1a0bb439b83b5056a39d415c4207810218f40bb87c50e1a2f6c02e820724323bcc16f879d235e23a426682499806268a103c08102ee33cc61e863d0c6e18fc5ed870d00fe1f141cd80df01ba020c1dc82d11d1a42b4866854b099a46ec612837b0d361cb410382490752381478f9253217608fc7664249973e300c124852f11dd0206040870d02ee01fc5ed859d099a0bb467991df01be037439b83b519ee309239bcf57225116760bb8081241e2f6c2bfd1b108ad0206679817717b61c34041808105da492c0e382de860f1b8436b867c838f3b2453e82fe810305dc3e28cf3099a1cdc7ce92dd00fe037c06e83b905a222dc6128ffb219a1bc42a68303010244c40e382b8840f289c69482490e99071e1d4816d23650206386801b01023cac4e4417797b61c3403f87c50736037c06e83b7040e05dc31f8637038e19a42ce85ad0f06205c746857f15521dec17641c782ee18f403f8bdb0e1a1f1432880dd00ba071c77982df235e0c1c3ce835111d204a45ea801f020e2fba183cbdb0e1a0bb43288f53076e47f4893854b060e46ea3bdc37114cd0c1e4c982b906ea0ad20e3c70d0c6e18fc1db8bdb07363a3485682170f464b6c8c2417797b61c3404187c523be0edc22b81770cea3d5c0e3881723622bec17641c795ee4a020bbcbdb0e1a1f1422b84cd0ca201744c1867d0dd205dc3ce8351236223a44cb81291de6454400f831f064e26cc4da85c70ef505de5ed870d00fe1f1422b80dd01063e74226865123be13344c18f53000e071c396817705da492c16f830714fa3b220bbc07f0ca21f145ed870d1ea6001c8ef845701ba020c7ce844d038e1cb406f84cd13061e8c0bb91311e9509261d48249047635f472b916b1d0534a61d49301132e352c6da823f22d634a2396c16d264d05de7c6872d02ee4a4c99383ac8f8b477c33d84cd0cf219cc03f870d17b61f141b049dd801e4bdc4ee87a28f8b115c1db808320e246c492582df1d921f142595071876e020c19e8af7249641a676482de95ef437c6748ffb20f2) (ReplayFast.packedGroup 6 0x472769cf6906323c8275fd0ab07513a2e7458ca29d530f0c325926c901b207c11140899d1e06a4044476b843a444c3b5880c93430a247a0808b13413a362848515129d396e75f899699e7048c91a8cf2936f3c2c2468f1692f708fc1258bfa8ebb1d74770497992f226da38ac0e709162d62278c97712f501c64b184f112c1000e38a800300e1035e00d80d69c7f413427544ed8aba13b22f4c5e91f892afe3658e8c86f316fc1bc4ab783762afa2a7c54f156d23ce36588f283db07b47544895802a01b444a41338dde04ca6e4c1e925c12cc62ac8b3098f70a3463d4d3d9a42060c0c08cb897b72f6c69e4db1a27a066a1c4c3950712255a16ad04b03820b526b8c11b02320082690cdb11eaa05fc690426984d227b2679c0eb0991273e8008f68928313fc4a0493d99e61b9a47ac00f059e100a281c8f5139e274c4e3893d0a050e3e511838f13911ae637a86b89a07006c4e44a219da649ba462c2e111891cde5008a21146113ae2758dc90e6e396c6b8473786420c7c6c044eb8e6e13ac727832d1add148e3688522965f142c59746698cd238fa2fbcd030bed3726191831d064a3722494c9292145367e05089469b1f35146af8ce10eba2fca681cd031b3e0c7c7784d0386420c9c6c845f79daa3b941968d8e845706dc17f4049807617dc1158d0300913c0e6e18e55065e3e9a4a6c4f10a16253277cc32f18353bce6868e2515c63c5a775c4d107a53b36163912288e70d7c12f82c710b901ee027807a81fb005c07e84730835354e6a981969d3b09bc1c94e95a5422a5a741cf0b1b32124478b4e759cea3c4a282c505231d39d66278e250eba3c02730c4d108c1397e0c9819120dd34ee69d844c897f00e495543df80160f7a21fc4c1097e10fa3a0c0a10e8137066e0832f1f29395e1da82fe9c1f09c4707462b9ba60c5c79a41f38c1a0c6431581f29c433c1c9338c549c33015491e4db7865e1962655c3f718b531fe7ca8f9b07f231fa617d04511a10fd66db819c80ab437c02a43efa4c6030c06283ee80ab015402d854107e92df67698b5e938b1c7c19e85a681d332ac74380e9185d0b2e5be922f059627122d3c5a713b537160bf81831b89383e70782cc9853092c11f8c289bf7015423b4ddba06a12ca6ebc1dd1c05373e77b8eff09123be26dfd1b1116e116a174c9a705d2231a6ddd0df0b8633a26dbc12301da066a6dac02b006a2fea557c1eb041e0b1c96a4a218e9a28ca4bac25f06be48f226fc0f109bd138619e8b7c85e30bc44ba84e08fb7244c3ed8a2094bb28ac52e838b12b915862b08aae9177033c67342e985d229ca175c8bb24a64a84174910880ab437c02d82eb00aa0b326d9c22306be087a6d1c1fb015130ae12f835f1855352e70787a29a5f38947898245189d212e5838123202603bc1a943938726212c85d4393872642ea649cc930dcd34ae194832b1bad2c1e0048b069927207c2f6422b992608ac74e4d29a0260d4a650c3010621320e30c90c692f33fb47de84891f9113de287851109ee25e24b5c50f0a2225aa4dbcff11f8212347f349299942320c2448c8889c30bc427048d3925226dc03288d292eb13dc28889749a47028406a45238db21b7c370852281ef03dc1814d1b9caa35c40bf8cd686f3024c1bc8288990f403c643843117d922f645e8fd71f6a0fec7e44cf38b7a0de482a81a499db270c5e489e298d3234428688a081af075c06b4c679df2313c1fc8f00967f2cfc34c906298c740fc35b4c4d8036278260ec08b2569302e0778b9097cb16241ab422991de2f941148263099e2e7c22788250556301673885e5086210bc67643ed876a481420a42ab87da0fbc2a582aa9483133c1f748a394823db4634472991461ca25f2c66311de180c2d58357076e205c5c5813904fd137e25f84de97b7033c6424bd9803623e2114c22917871bdc5d2c06d1743415c303475f89a61d7c2644b7b890a43046db4b278d6246ea57bc06d002a176c2ee91c687d70fac2694ab580ce075c85785f48e1b0de4386422984520edc40b8b8b0ca204e4301827f8dee01b400a8bb7172108a62d5806d04fe0d5c114427f8c0616ac331835704fe19bc2d285a100da0054818906b108e37ec45589a7132e23a40338c7318ae26c44da831b0dda350a13fc5ab06ae19bc37b806d002a198c3018bb7245e37ec13f422984520ee45b28ab507c223844554add9de23bbc34f8eea8537006c14d4ad7899a0a048d94a99885e321214dcd9d1b0e0a6c65a4a8d9bb636cc6058dbe94cf142456b4a419eca3d7463348ef91de27764ee842d085e3dfa4eecd2b0856349a4dcc68f0749268e49c80a1116926567ff8d2f1f2610c47c74987932e26941c689b4920f48141d448ef9ece3d8c2188d2291cf205c1ab43e187c2269a470c06711d121c6639832f180911ee30c847a909b17846784837906e0c941878c1c906f318c1858c2e8feb3c8472083191ed11f1613b85528f3b001c1f947838ada4a321abc3571741173e2e781f48ef71fd4483841700223af23b0cbe700923132386c5bd0d35162602d85888cd30f3c7a8463383d618ca22cc06d08b1195e7fe86570e1a3bc2319d0050c2110fe21f81c88c5b261c6fd8be50ec1162632d83ed17b216241a842f58b060bd2041c0831dad17ee0d790bc8a7318cc29c862c8af701142bd435b9ef6)) (q (ReplayFast.packedGroup 6 0x1a44bf4c5585262e5c49c4bdf93d6029c4b14b999d822dae0b3807c96c3067c90291c0967f058c8854b35801e4bba332c1fb015207a47df44599c62199222bc45908ad2ba62049118958719448d24ab78dda325c0d591d68d2704c4922443d8162414c21e871c8c670f746ca4479803601741aa806d11f225b48d789c912ea2f7a209c4a502410bf6268845685a3003400e812285230bfc1808017262508ce8128ee11d79080e482834d0c2e154a018cc9b0061006603e80750b5240746d0807d04ae01b400c8457236208cc61f8203056a110c039847901be037403a825905220edc71d881705a2104c79b86750c350a465ec89d906b2340a119c20300da006422b859100ba0ad43848ca9001e25b45ec89e11f5e07541ed82af13d9080e17e829116c208cc1018ae885fb01f403a807304ae168c2d4806d0032115c4128581208e0bf223cc07d04b223ba17ec1eb1f5e18cc04985bf21aa2df42e180210c961a4c17e84788ad3159c2b48f689543193c96548ad856a22b415c4a55801e0eb42fb829d1391006600c84512056295200cc07d04ae3f4c2d485a308a22cf4412806d003241fc51d9030953b01b445545818b023cba522cac31f5527e602580c692ef33445f382451a1d148e2e6852290c3237c07080bb10c124f677f8c5507fa3c6a403ccf309a5084633d82108ef712b4090421186be084440381d9127a27e43b684cf08a2322c0ec877b104924f64fc8807042207641af86790cce1db426784d10ae64bec4ca8824900f08444bb893d20521af4403493d92ee0eb41d286f1127925de15c82110a42048492a82b512ee2b1423992f68e6f01b439b837786ee28c2503ca071df927fe3cc8e8a93f340a410849b9a05220924bac9cd020e2f62108c67b042125b600d89ea927b1a3c35a492d88a24c82400c4fd153625b23edcdc11ca10b962a0854516d507fe17281ff0dcd148e2e58a9686ef0754485433f867e0ddc0e445039b6e22f223ac06d12590a0e70588008423084412f82b91d820a0c0ee845101c2380c95d80b706be1be455b92eb09a2133c784921d167e148a141c211053a097c15c8ec11d360d7c1aa806d0cce19e41418e190fa216d449e84cd0622140a1bac9f90a0227fa141c6bd0f321af41418a430676250c18a421191be097c1ba833d108e08443ed80bb08e91f6e12f8375067a211c10888df1d8219e497581b308eb49c4717421184be0ad458c8a7d0752084459a86f108e6186a1bacec104be11d43ed80bb1bca0e943c28375058e4bda3edc35f08ea3b0412f89750fb607740708ab7264e1e123edcff70fb6276c46f806d139232a461f82e5156e38bc37892d1002245f467a47db8192006c3ed8d028ac32e4c2f98c3688eb11d42688475163215844bbc2b5017609bc1d486f120b2133469f878a8ac30d7c15a8ec1044a0d544ba85608fb706845c98b99233a2a846594561851601b42b08457090a0e1c03680c9094221242e18c631f5e25c45c0894d146a363c4dc85c70852001452287db1fc238f47394561890a03242b08a27034617947388659117a38f400244f189e225dc54e447596320ad412f84751e523a4c6eb826f075201b479586f100c21fc41f7864f0dce47c434682f122b93cae22b8dbb0d1a4bda794d17108e53a4e4ba835f163211d4760825f1d26077495d8f089d270ad4987806d16be33d67d7845696333b0499344758ae20ad412f81e906be11d4107827304de0b1c96a83a888eb15c415a83871d8207a41aa923d19ea1b7c58c85870b7207742a984d308ea318c5c4865899eb0ad4987923d056a0ea45af8faf263e4bda5ffcb5f104925062858940939b006c49c4389871227341c746a58982497a351c6a30d4a3c72350cf150d423c5a386c61b0e1a1b9a380cbff13dd0ef61de80450e01318e0368a2714e22bc448c8a6f12b229cc27a8990932b20b467a48078f3226522cdc8070b3520ee1b6822a85af0b5c74988608b0b16141f944e39076289a0dfc28d0ae2318a048c4430122138c0df4f09a1a60f4c969825e9cdb3c242f98e6c9d7701b481e4e8d9ebe412202fc05f04c930de61b8f4f1d120c5c6fa4d419a8242521bfc79906220dfc1c749b9994a3a047e88df91fdd1a0635a89b90d79138e271841a8a470a4c188868086ef023c1bb93130da9132629184c89a7f0fbc6dd483b9d7625623ccc7991075290e7468a42907720ec4e445d9936224c44c785d913652b7e50e8adf07f205ca4e8c8a303460c9445e49cd93be0e2c49c49c7938e34fc6b2842b1abd271e4e38fc7085a3fba4e3c431085e3f023b6c06d0ed90e261c4838e8d03272c4e689d1138e1a044e04e8b98ee2782424d20510913a1e14c8a1d07f605ca742cf7d18da0fec7b54c2998523a2a523c5571d0a157c74345578aba15642ab8e889487254c2858a46928325044fc494d929a290a786cf0d1abd3c7e2a2901c9e1b3fbc2148fdc9cff39fc7f883191e892ace53e8ab315f51db63b680e090c701b44314a43929e13fc5214a9d89fe2a72784ce811bda0c5c7a340718a4e142c03848cd9e12074c4664f0b854e302a72dce5b117d3c2672b89229df3082c8d849bb98023be462a483b907626ea783c00f08060ee437341cb8396065c43b4ca1874e328272bc1d726190a5672b82949de3006c4f244878926121c7884ee18322) (ReplayFast.packedGroup 6 0x33240c18dec82fb1dcc0c0817d1ac11dce69a817f1f4900d60168027006a2fb23afcee91f411cee50c89b505ba234210dccc71b3637ac00d8dc51271069e1a1821a830f069c3f49083030d1b1e0ea914a8d833b5432b8e1d1c260c8c5678d908cbb0d7c42392f68c630f642a0921e8a770fa4218861100c23f3a1f4c23d19c507e62b187c70f7e1d6440d863103f108f632e861100c2351c360919517ea01145cd87f107aa0f4c6b38d590012002c2a18545065e10648608d5f086e12d41f4823d0ee10fa63a787550dfe1fec1f4853b105d1b068fb84ab1ace1f9436084a11ab11b063aa87fb065e182c4178d5e8cbb40a4663400380661dc491c80030ead18c62e686308c23184421484251abd18466a884311fb9157e197855f0c161244580916288eb11d4036890288b30a3422c44b1807a12c20e2c1c5132916de37a9058852b1b7c14a441186be01f2018c3cb0061030606084108b3b395c46645998b321d7a273cc2b04c902061db80808267075c099447388e6099225dc56b0c21127632e90bc86270edc18944658b6e3aaa231c3b9155d0b46168884a877b0a346d841f38ace07ca170c35d0d810b2e5bf82ca84f707ac13d41fd8d1e0e843c84103878649c205acaf1144d026e00d89e10572006c0fe806d13c2026c1d18a75073a296c53986eb144e492c446843b070e282c48c85c7264e02d42288a690206029628780a482071a143558a79106220cc53787cd0f76459c20384e708c6129424e8a6a816b07f40368a730036278404d83a314ea171c1ce8a5b0d0a0e1c48c8ea514e1026e1c381fd123201b4539801b13c225640e6809b14ea0e7c5138a5b02c2040c8e5873b21061fa484f8a7112b205840fe8919039a282c1d9845114d2147405a870b0262133c536410392b2040c2858a7082bb18f4938410392b21444052c4d114d5026e4ac851503fa01b453986eb123225640e683871416175c2e38a2715e2040c20586ab14d61b1c2688a71253a32643a28f3d0fd6029404d81a702ba1ccc3eb888b099a1dcc53682e10975040e51381fd123207340368a731416222c9258225019220c441987330fde1d0c3dd909f2402472c081818d14e2069c052845114d22f241de81508877059c76043e1a39244d452d41fd9e9a0f8490885df08ae3d341f09211144e177c53481fd14ea1344267843b14d629b453792510a1e189c20484651fc22ea47ec41fd9e9a0f8444881fc8877289c1f08f4d118e282c05787cb09a2256428a88c701421a742ce8af1031a1cec3d98a6b0242189c6658b4d2422113c2e88a690876101c6e647cb918e3d341f08c4d1232074c2d58a0b144e1a7422784d1099e29a45358a6d1e5e189c085813124d21f2c0a9815106aa017413247cb8a1e1cbc39887b30f961ff48b3849f08421ab2797c39d07012e963798ba49e570ae43cc4e7da4b201b400a86f30d6a18e45b3423d97ea25dc11e8ce29cf707340e7889a9b0339ec7958d81091639f2795c489092e35e2794c019192d3c6e108836088f3288c87f8a3486eb006c49c837508f134f62d182649a4334f46908d2702fa36e2784c1eb240a2d7c61347738ee6054255fc0bb157d3bfe05d82ee9beb49540f64a058572281415a4c419882098a6f7d03f2061332e6658def1be93b8622084569bdf10c46f74e93844a01f269cc30b1a3d03f607d80fc95bb18f456b4941928224e24e7c19d12711a9630a86a4927f07041a78d388d470e4c1378faa899304fc2644375927e0dd2350cadd0d461a82246c48d139e3e02246ce931eee12347b14e93a00212247b04e8b92ca413c4504b17962e0a226d1c0191b4631d2728c01b23c634341568f149b47368c64b4e3d895a46526f4ca3507462522170c3fb04960b841de4ddf91be0d4a639cddf1d952d0e8c390ee8af70f3c60f8e430af6393a59fcc730632315a49ac21104c924be0f481b7068e4b24010445982de42da0a3c147126a24ba0a3c107028d0d0636f86d90da2001c0058458852b1b441a082948c03182c5a144fb8262073427d8b3f0212180224cc4991bd104461208323022138ee305923e9c5f12948634e0b804e0cbc1228b4a9baf095c03e4b138aba091458983fb235917c61fd85f09b9f194462e4dc1803201fa68fcf4f000a347a000d03b000136de129807c928b0ac472e46538de6229a1ddd0350776194a11ac945258208d26c7d2bb24f535be5118339145d123e6b78e41091e391a6a9c6351e6d34ae0b484609a1f39142108e4c937334ac3ed41698dea05a40368015137219bc67ac63b0c6a2d9a4dcc1690dea214635a806d0b9f005408bc11724b1137e2b185ce8953354c0ce4169895214d437a8851032e06ec0de816902da137c5cd8b8121b23b9c22684d1099e1e761e983d50a821e7226fc4a91e662144228882509be437c679485190a212a429a819708b63b04915854916d526de2b68aea90a312a429a8d49032d213e35a8c630d161a2479b44a9a05212a226fc6f50b8641f47dc83a1216912a629a86f509521aec345884e89530e8c6d0800f147613444dc86f5136e214426f84a8936f13444dc86f5136e2c9c86c49b78dce496c29a84451dce00248cd44879b9e121c4db4cf388063682659c3df1819325e12e807c97330a345cc9294933309944cc4c63a5ba1ad24e5c22500fa2dca4bfc8b31396))) (q (q (ReplayFast.packedGroup 6 0x40a458d8b39005a05fc1978885178a12848ca8ac907ca2d445a749d7939e2e744058b1b005a2f3c0bf880b1636247c1308b39178a0cbc442c8852509273e2168bce92df1284577492b93620b7450a491f97ba2c0c2188bd291af019c3f2914d02a11eee5c783568f4f06645c746e393ae29244ea46559c8210bc726447da2be399a225ca6d08f6112c22d85e10dc6406c23e463399d2195221cc6fb0c0d107e5ab8eb9057601620abc06703a61fac3f68733202a055c0d587e487bb24ac51e896e872b06dc01043758ce602a211dc26f056907be537803901c101663ea8a0f145608ec4f2805912ba04845c4839507720eb41d2868f03de01b45428a830dde1a3c48e8375263a2ca4527437580da2a142e8891e83df1bc400d8451099e29dc5358a7f139e18ca02cc23b13ca006c0368a85145607640f78a8302d229ac54383750dd60e5c2288a770baa17f4850881915021eec0b68bc7099e016453f83dd1f663f4420f843883df08ec4f28a2b00da2a14377801b123a29ac2fa87eb0eca1e9c4d5859500d60d740f782508f4f01b4542891d0dde149c05d87a711ae01746f248d79cd6440c53f88d7149d1e9e48e8359149e235c269423b817628ac3d38a8314d608ec4ae8de503b230aa11dc91d00da2a1437785f50fd61ccc5948a4f18a226ac105835f04753146035835d02a9114e1c584528f4f114453b8a6b03ba02ec0368a85099e29fc1f783dd0f4e3794615c07d00ea29bc0c047a78baa04845c48d951bb23774212842b0be610e43d383fe984b133c53f4c0b80361724628406f87ca01140374aed9d06302c6cb84891995210657688411996307618b8d1e90830c644204aa5969e00a45524c0f867a211a605ce830916125c788422d996232bc1168cc6815302a478d41a78152069a32ec0a90cb91a9605486a48fb302a43ec4add81522b72497c0a9125d24d6054893497eb02a46f74bed8152397a5e4c0a9183908ce054823280b302a402c4ba98152363a108c0a9042107fe05481fe8b0b02a42c2433f81520cfa430c0a910c10b5e05482d6907702a441d470d81521c3202fc0a900bd2e460548f26845702a411546c381521b0a5bfc0a91e151dae054876a934302a44d0443f815210fa5bac0a919052dc60548c9289cf02a4273427f815209fa5b7c0a918152c9e0548b2688f702a423d4ad781522b5a2ccc0a90b3112ee05484ba90ab02a442a46d581521b525b6c0a91dcd06de05481b68b7702a42dd4b6581523e625b1c0a924bd21b6054886c905b02a44164415815210525a9c0a918e92d060548c24850302a41404a8981522a2259bc0a926092c8e05492d4961702a46e44b018152379a572c0a91d452b6605492a68b3f02a42cf4acf81524a5a558c0a923752abe054922e94f302a475e4a6f8152466a0d2c0a9034929b6054914e947702a45c849cf815247a230dc0a90c3526560549176928b02a48cb4829815220a2481c0a920dd2076054881c91cb02a483548e3815240b2466c0a920491b9e05486e6839302a40e4489181524c0a446c0651231222e05482c70b3d186686085478152151c30c484b86160c8c6d58da507ee369a418c30b064636aa410c3251995206e1c583b88fcb074c8ab47118152095c607830517222b6491347018e220e44645870112710f461e885968faf02a481842a38db20a8a3e5cdbb08ad1c7e004871e8477200c11d476f81524bda11dc0bb0d96468c105823b04e222dc805897c8e3f005c70746e58cf6181a370c4cd1d190be600582f906951b7614e8b97139d1b5e2f0899a85571104155423d9bfa304203dcf190dae3bec713862f044a01ec697843104791b5e78c842b1e2519565af8d3a8c5f089403e871e8b37185c84092108ab746c41f784cf08bd15661fc8b3688db15b492b43b99b8e32ec2188dc2876f371c2158dc2876b05a422b4309863a0c2418f8d6c86eb2a1c2e38a84866735fc6b585f31af90c1e2b1855d1e310bde112876f0e3d098e46a8237821a238a113cb530eaa1fec19184970d3e14e20dac56700070cbc00140a9836a02a413186e5242239820e1c67b04bd06f673d90db11b506d60de81b51476098c256932709561b5c36e86b52486070c6d182270dca1b8426892bf06e902a61838227015207ec1dc8815128a28ec37286d70c0e0ae4405826314761b741da86d7095608da131c22707720bdc1318815060f01f40da426384c628ec05481fb232a097a17bd05f04c7434c51d4237a4061ad41d44227844e2d9411b867316e908de5918237161600cc0548567065e098c5b8822d0fc21d543fd82f716da2d045b1860d0c5e125c5b742f781522c8c1318b71045a08dc585832f00661f843ab872b0e9e1efc3058491169611b4821850116dd098e113867b16c908de8148a3a844f08dc5b8826316ea28ec1aa880b1616156c0548b23044e159c3b8874f0eaa1de43fd860116da2d0417b8b6284c708dc3378b70846f0ed41db823716c62c7c11b8b6315ca2c2c5a08b6d16ea1564193860110421d645a98b22846f28ec11b87c30b220d54183423781520ccc2c8835514761b5c3708655161602a411b859106aa07ec1db826311ca2ac22adc32f164500ae021802b0ab615dc1fe859a8f2305f449c4175897a05d23b9d31910f117ee2c185fa830712f408f418188764c9a0bec17d1b8e) (ReplayFast.packedGroup 6 0x1b6c2ed8772949b202c52685ab06aa2f5452acb8b06ad29362d086f70ada16ac0368015003a0d543018a4d0ca238c434a880b17aa2e3c38682b5195246aa526c5ab14fe49ea48dca2912360d6452643bd83b2067408d83bc887b04c40e980670879252e2d59091227e39f2486c109021a2432311c1090216252a304c67516dd06ce46a8457088606cc41245ed824207640f741b38cde235424e806d1c2218240078a55057215b436f801904222e0455081b310163b0499385e70db60ea404a85ed0bc616cc13086228bdb01b400c8b8110163b049938609001e29542be8eaf0bd9295603680191c22202c52a46098ada01b400c8e11042215f476085e7258a2354304845694ab2e047609327042225f415a8a548c1315b403680191c2208445c0880b1d824c9c2f388d50b66434c20086091ca223dc2428ef2954300643b688d591aa077436986df00320384543c1c5104923562b68eea8ed746ac56f8b9e893b110c22b446588ca1c2211bc14711aa08dc47642198b4a168437b806d002a1f5c33184cd21d61a5469f876b0432448a1b7c21d093a0dba540caa115e908660298219143e113238ccc1118121c645fd46e58dee1b9253fc007204d29b6025844c94930ae415a839d17fd28f61d48a7d0759287e373869516d927566878e408f23006c15c819d0f2122ee7708fe0805300a48ba482f865e38ea280c0330a011d5e6728cc91ad23fdc2808d5a8e5739dc2808de289bf330c66f84df1ab914f645d8e2a89bf1dc43aa87fb065e342c6ad869f105e14f400d84de8a031dc43ab872b0e9e1efc1978b4b22c6140482149d38c363eea4e7d26f21aa16fc311cafb0c45270601c91bf17da0472410c323104126462278a1e9187223c7598c671c4210ac34f8ef71766311a459c01b1b41218631d8635215a4c72427c99712620e2c4d246b382ba134a258c6b3073e33342588763a60e0ad2360cb6d10491ace25886c10d661ac46d0800f1c611b0631e86170606002c58f839f07422d843b186b1122a0d948ad86c11b99207e29a81de8fab111441246c19c122ac2258c61709620c14005849a896312c4005839f003a2d1c8ad44b1873e0db400e86c1001e32a45a384b106ca1c4e6ce8cb508623662360c61706061acc3588e308b170d7c12d44ef903e087a0d2c3490b16088400981a4897701b400a908088bf0aec3ea90ac83370024389401d8336007400a81690ce612ec27786c108be3fe459346c195ee4242277c66f033512ee0cd84bb0ce616c400e801509de229c63d88c289df066c00e801502d21bc431d86350cde2d9c277868f15623fe422e44ef897601f40cd86730cde2dcc4cb819b0ce61bc483e863d0b6205a436084ef1c4a0c7476f480d84ba0994027880c8e1f3b4471483171b39129e253870e8e17129c385473d894e1cf23fcc4a70ff11fde25387f68c831acc35886e68977066c31e84bb03361904358819c8c83066c3208ab0897712ec339819a8977066c320801d0ae600548df826504b6160c25d48079b3a125478a47d9966e0992320c641003a05a43ec860308b91f660cd801d002a3fe2320c01d002a066c7fc819b003a1f643208e7d08b51f662d8800f1b422d340cd45ff93a6270445985ff13a907b60f6834a8f0709741f382648b9f1bc442744779dc63b7c2188d0083371bc435a819b003a173a1dac2c516150e8e4ed833d11ed045e08b87d6851b045c718419b9a5600765cc83a1033616c40ec8169051a37947608861017602e405b8197003a35c43e18ca90f0600f486c8935130218bc23b8806803b0a340ec8ec1032e066c00e8892851b16c44c880dd00fa01cc03a819b1732076494789951125066e0ec83a3051a400c0cd8b6b1bc90e8e6d089cf01fe07640b483a303220ed43ec876d0252017400d806d12da2f6400f86ef13d9275e2668232939f4c9c7998ec116d626460f58ca910bd25be00d885e926f16a45fa491f9f02392418c8f24908b006c45a806d17b204240e6884506aa006c4b685070a561fa44f69083132205ec007801b0f32340c32389df0d1e4c72422c35500362f644b688450f6d047e251811e910b0cf475047078c1607e4235451b9fc23f645d68de08307128c0c1448b8646052c073848b247114660b48120894f129c28c842f139d129e2538b9b0a36146228ec16d0d5d146e5ca8431173914662538af315fa10ac5cd8ae0894f147428c891f094e1c1c4428ad10a36434c8ca8ad515f22a8c943874f0dfe1efc1f28ae707aa0f4c003854107e6458c25e8aee8a37129c383896f094e2214568891f15fa146428d4885a0521c1e38384a715fa10ac5794707894e2b8228dc55f15a9129e442842f0a362a0444284a70e0e10c458a4707923e2214540851b13ae2ccc19784a11491146e53f88850a3610c45da451b950229b4442891f0a320184383851b08622ef4599855f2511146e28d90d3232a1fc45e08a3d15791e860ed89368e0f1e84383928508622ef2540c88508622e5253fc429110929b653689d7110a10bc5ca4a498a3a2ccc524905094db12144eb891f110a14748148b33162a04d4524c4290e9e2ed437f806121a646545d58bcb07ca2b0251ed23b174d275e2188885923e273c5ce8885179e125c8148b1a910b273c5ce8885176201845dc8427179d22164eb8bd7139e2e7448f851d179e)) (q (ReplayFast.packedGroup 6 0x39e3d390d2810f356c03084271fb5010e0f081f900b62e6c3f88485095a1e9c0f285b5101a30e47fb8757081e35fc6168e891c0e182c0f180430536039c1e080870e0a2b4a207c7f1095a121402d8b9b03c2079440681f90f4e16d461c87571fee1dcc3f887a7095a121402d8b9b08d507963f887a7095a12140f081f900b62e6c0f2840f08ce35945fb82450ead119e5cd805b03c21fc424284ad0f4e12d40f2840f1fee119c235c061084e3f8c7f282450e55119e6098cad065e039c3058b5b256d103e67284270537018473b41e58fe2132c25a87a7095a12140f0805b173648ac01d805100fa45842a48225109a0a6c0f28ce51afe00b421380610e550a6e6b4842700c23f920f2c2250a02182c6f88cc9005e07943a787bf08d6119c07184d509ae0084395809305360ad44a041e5963a36720f0c1f900b62e6c6b08e811fe63fa43f8860b090a12b43d38ded1fde0cbc07381e1096a11ac3e38759169e1dc47498ca483c3039c1e08e81005e07842da880d1d4e30d465280430ee21d3c3df81e50dfa458c761808709aa170c7ef41f9897a12843ce405b97360f6c02d922b232a38f401d8051167a18c440691610a92121425a84cb00da103c4268061184e157c29d85f309e21c1c21488631fc221c428d8de1006607e22afc061197a1872207c05b0c62103a02dc05b0fe20f4c2a083d5000e0fcc25e840e80b7128402d840f881e109421880611a99103e6ab842900c23f6202dcb9b07b61e9c29d8557095a121402d8855099616d461a840f0852218c55687590abe15dc03081e10782378464a8fe11c16182c2e287488abf018474f440f87823fdc5f98cc51ac633846758061250e039c0f0855f0086103c6a7405b87b614ec2128431112e229c02d806119b9016e02d8500914f01846aa489780c2330202dc87b048a016c2208bf090ab2e6c1ed87a70a7612b42428855085222ec43188710c1612141568ae290e3218c19780611bc1218e0308e7290ab3fdc5f98cc51ac63384705860b065e1734803470799c233146b180e700660cbc383484d83b24a3a406d22b0a82408a3d3d027000e13349194773993e304c656850119491dae1928d388dcb1a5c3eb46c38b6a096a349d05b104a1a342e1466186ca0ee21e8c23f0aba0f42329c0af01b2441c8b340f781ee48c432940f78c4a465425086c3245615142aa8485167a00ec32982ed192e272c027807901be03743728693065e2104330892f01ed1b967bf85011c991a4e4e586e51efa39246938edf01ce2c743aa87fb0d251b96280843119a91b0e6928f7908623dda349cb590c0227da330ce4919aa109c72246539f0234b42188f8685db32e46dc84311b790ac63138cca8183006c060806d13da030403e801b056227ac0ee88628563006c4c08bd903aa1bbc68e87eb0e66194c33080c100da0bb415d805917b20ac475d82c500fa006c626806b1bca45cc49c4661803626045ec84cd13ce1a4c6264653803646aa10cc01b13d903060608653114e25bc00781170c0d03063308ef1114e003c00d807d112e030425584ad0dca16644e440c18cc23bc46268e5d099a0fbc03e84d1114e1bdc007801b08ae46c46dd8f8d01821a6410c8e310ede3cfc4514661803622d44f78485114e1bdc72e9279189a143c1e6807d17b5188e00d89ee877712141dd82868bf7183401b8ac68b37198432086350c7642b22ccc599104221c22cccc1f17f22fea11ec97b047912a6311890d11b90eee91b84bd002619d442a43b583a623e2152c6f7017e01b400a83550a9e43a487a86070bb646141da82a5160e21e2152c355017e482415283bb177e0ed42a790e900da005437b86070bb646142ef9259033a2f541ce8b8f206a185c25481db0b310eee05f83550dee43d492c880d05490ed605f86f721ea0d5492c82a5101a02fc1aa90e900da005415283b50b362e3c0dc81b1027200541328ef5159d0ed61aa80bf24120a945df806d0dee181c2ef90f524b200742a2825d04ca0f7c8df8ef513f245f41da8c3b0f4d0ed605f806d068e0c148ee81db17410a961aa80bf00da005403e86f7241249642a790e921ea181c1ab85db035e185c840856f045213bc008801310f20c1448a91aa817f16ac03e8355149a08a42c1806d002a0a9433180bf149a0a941dd83550ee62f545c742a5854a1dcc2d5807d06aa29341148583003a213436185fb042a0ad4138803f076917ee32885ab127e17ea361c2a506aa16ac03e8a4d0452160c2f085df1a921b0a152c5a50ee616ac03e8355149a08a42c1806d002a00740d881db0ed621345c7893f0bc2176c8c982a521020f2400380110c2e2a0249fc6510b4a1bdc2c1806d002a38c434a870d056921362d583568ed716ac03e8355149a08a42c1806d002a198c3b580bf843a30cc17a80bf0fae2edc8e6476b86aa06c45268b8f077716ac03e835504520eec2da86630dee46ac301827f1c621dac14e801724fd0eee37b85ab109a186c17d85df054a0eea426c5a50dee160c2d5806d002a420468c8e310d2a16f46fd86e08ee71dcc1aa86f70b4a16ac03e8a4d0452160c036801506ae15cc5838651043e07b42f0800b0dce09fc34a893f0f4616f420d88248ee70d542d5807d149a08a41ab8773116646aa3b9c6510b56046408d85a50dee160c0368015109a087c2fd801116fe) (q (ReplayFast.packedGroup 6 0x1b43cc83ad07720a7449c814902fa28840d686e28303007406e84d1028317b41e040cd819a1144815807d003219dc0a081670f4220920a0c141075a1e6403e807503ba03340dd83b9030206c20ddcb2111c6047407581bb01760b5a0d8c29d1271060607f80cd08a240ac0a083ad0f3201f403a8181035b041c38d8475203a15bc18a418181fe01b4371817c82930eb43cc83b9052624e40368180819b05240a083ad052624e40368799019a2bfc1dc818198aa05f44ba86e2819b05240a083ad052624e43cc81dd00da037458083b902fa3484066830d0dc5052603e80190cee01cc03a80dd09a217b442641418dea00740a0807d00ea006433b8073074a05bc0a4878509621a020a4c451205600740a083a50d1e01f403a86f50d6a126c412414180fa01d41c881b1260e01f4039807508b206c400e81490032325c14981810282185c31c8365035906c680e856f0d7906061498019192e01f4039807508b200740a48181035a13441b241ad87720bb4184838e83031bd40ee83010daa0d24543414180e601d422c86f5029200640df88ff0282084c557414182820dfc330414983ba037447141418d721bd40ee84cb219e12cc06e8ae482332e3c32882f92016237a07dc06d1cca007407d81d903de02f448d8119146a171c515850f0baa1bac50d83b120060e1c1ce8a2308f246dc342882b1e8e0cd43fb4119946a28ac28785c71a063c52089c88103020d5a07dc01d146a01b4732888106ae13445dd837701f610ec3968e9b145e0e1c6c140fb89a22eec0368e65003a28d4375890b143604bc44080ff0232046c86e8de500ba007a072c321063e332a066c0dd01be06dc796817f1a2d020e337800b204e004c907927b044a0394041801b05da05047278c1f1c821594089814903623e7c24c857b0f2e03343fd81ad01f621049148e2c835b392472082ed1c9e12643cb87fb0f261efc2b28e470966458c41e84d914b2180418d81ac83632cb44ea41138026483c07281411c9e39042b282ed006a038c0d890a502263e7c39385b5246e1efc25a883d1c8d06c6009920f24f608940a08e41183e393c1768035108213ac07d88471c8e06c47cf90bf088e1f5a0d8c4990f261e6c3df8717107a1d1c25a92331c850506009920f24f60894072808300360bb42b481411ed20f3c8308b2d1eea10847c341418036004c93d822502b21d543fd920f006a160c11182bb10fa06c40a083cf1e4203ec7b085011ec506c61978c5701f6180463541418036038c1978b4502b21d4c3bb80670461020e1768013001623dc70d8ee50ee2159c3aa87fb0282020c75a882f246e3b720a0c56d204212843008edc810723dc04140e5802649ec2d4866f090a002c8108a8c80bf2e241764027a05e015c23380e50cde05042c18221068e06c40e08dd701c2448c242828b05da017c1008f43004d080687085e10dee169413d80e7050105062d58dd7038206c426880e108c1009e6218ecb1c363b94013887c81cb375c2c18057028216ac110834706620304036846700be40bc62182ed1d96039470d80330cde3b9419588c1040105066eb8583234e40bc23380570cde0a8411080c1136e489c0a08139068e2dec70d8ee51d6a3b5c2fd8eca85430894337902f08ce0bb402f8d0300ae386c7728033054207dc3a787550ef21fec3008edd098203d40a18331068e31ca233d02f101623ba216c4cf08c1017e02b81b10382119c0db8347028640bc2168257036207040dc805f036e0c0c30f85ab01c21f5c267905c88cf19bc2168257044a40bc2c191a1003611ac2338e4f108203ac44991a70fea3e7c48f84930af5119e817842d04ae46842358467108203ac00d82250b0611b444991a70fea15a42ac8f7088db40bc216825708ce468423582250b06159c18c846d234e3c8a236c01b108215644058ed288d7119c7db80cf1a2a0c6466a4467967e307a216d02f08ce160c216805704420d1c89181c108da2102233c583085a119c02b8221068e04e4891902f08d6386c66a8eb119e200f432a442d88ce160c02b8221068e40bc0e081b109ae29bc337803d19aa1fd4216891e89af160c02b8221068e40bc337884088cf19bc2c184d700ae08841a3902f038206c44208a6f007a119c3fa44d78b06015c1108347205e135c4208467095a3b4a26bc05722460704236c56b111618dc22f87a288d7030425791a088cf40bc4ee43d78322064c0e44297806e36d2073c56d07ae48ac80e83d30012003433d829700da16ac3018b9b04c2039c3eb846701821b7447b876124fe32a44bf44678c061f5c15c82b508ce153c26886950f95119e56287d687e7100c36e42978ada0f4c268867b0ada4074004859108c2115c0d980bd07e611b47ab8aeb1f5e106c233829717360f5c230872d08c24074004922b07ae176406088df15f6265c3dd884088cf15b433d83f315d648ac31643f38b4611840d984570ada40740068009000e4a0c1f98faf081f19d43318a1e878324040ce43718572030436e432b913222a214dca35121e244c6c1891083f301f46688d11044a48c46898d0d03f233fc444860d053638f465a429b970a1dc20fccd110d3e33440f28cb50ee20cbc3aa87fb092e14e20f2c0ef1125078e277862e83c3373c1ab40878dce0dc451d405b86520cac665404383f2016c0f08043010d) (ReplayFast.packedGroup 6 0xc41108ff7246200b401792dd0d663e7425080232456152403e816718de11820b3c0df00e64a3c96384010b86394415a8166805f00c41108b3d1fed00b601882211fee0b0c77a802300f20f7c33c8673045a00b4149802f120633dc0bc9059075100be7fb803104420b0c0168edb03bd00b67fb8031044219cc16182330046458403c8e93167a104401682c303b60814230402d803a3fdc0188221045a0134025890323ba0b8c1d3828b005a332c16a802f066609f41408279054236046bd8a470c1615d44028628805b00cc016827d050209e41508d8119ce405c668860b0aea17cc59842c39fee008c03e807301be0b0c00e928f10ea0f02161cff700620884339822d1db6037406f86670cf23a4c1198205167a1044149828b056a20ec16183a9257e481424e82d7006600b41508ce1084a337216bcccb05ae00bc16accc9198a1a7c16a42d786662a7c6bd42c39fee037c06e8031044219cc11684110cf20a4c15a883b05162c147498205167a1a7435a8b81073e16f445b8b5f134213341618ccb05aa00bc1508d7b084a35da16accaf03e632da161c951006609f415085f325990a4e34083ac845b1af40ce82b9045908ce7fb803121f20882116c799075a028a102c0310442008c8b482051fee00c4110841100da008c1ef8f1f060508167fb8031044210441198b3b0bde2cf41028033005e32c41168cb7198e15dc2ae859710121d6459e8cc70ce6332c65a8319003613b2102cff70526177c9268279050200c41108ff705260b0c2ed85e100da1bdc59e8d6b17fa3bd44528a05057221e440f8204858700c41108ff7167a09f42ba85ef005a334c30786731d26339c80b849116610a86672802d1afd0a4e7fb803104421bdc59e8606850335e40168cde84fb35f40168ce284f3336c0168d7484672cf432686f70bba49643734221993633640168d72832b00240088b07032906663288a3882cb1bc456e415b8dda02ec34e816500ce46048ff815b161a1f4c3f683552356278c49c901513b21f9432881ab015e007c4e180ff0bd6412c10582d50332289440b416583aa02ec11091ab06b2276445a81650b8e2d543a685d1214e270a110c1d50176059468e87ed116a1ffc2e38b5523061d3436485d11302270c53390a70c4a03340548ee282cb27b403688b482b7055c8ff40bb8176056c26880c1001e05942879211199d059605d815b09a203040078165242208620b2c5ef0b8e333c31383cd1fe62d347e140bb82b6134400d869d00da02ec77880cd0c4e042c22883cd0a1e127c3e487cf0f661ffc4f689c319da1bac2eb85c707b617e47f98b4d191d056e0ad896d02ca088400d806d13da1a7419d81d9046601743b64233819a07362e38ca482cb1bb4060800f003603248c089d906be19448d28b3482b7006c49c823302b6280c4f5415b8442006c49c81070732073411980c10d3a01b405d896d12de0eb40b2850d077247241aa83590a4249543f387e913da27644e19089210619440f685d72126472c01c89df0352056c12d82650d2e0e0c0fd82c28467006c49c810707321a741d6901f077108c6118820101822f641af81ef025e25b41aa801b13da1bbc8a989f084630804110c01b1169080605d80c1001e22dc107911d0d960334100821116ca0f0a100c0bb0182003c45b820f0d9624dc066822081772f6405d84d10176030400788b7041e4474365820104622e4410842318402380c05d80c1001e22dc107911d214e1b2c00d81d9046209e413e83ab230a38fc4e442318402003c88e86cb0442030400786e5239a1f5a110c26501810806100806d003625b402e812f235e21a48a840bb817617b4110422f919a402c0704221819a0aec02c8221040202ec6f2801b019224e40848845003621a4176422183ba08848ca8e028443003c496911c8403003c06090a703df006c4ec41bf80fe2ff4027825c81470a740df807d044a48ac2b78555232a40a415c84850772067436e893909421e442f98d1b0066028c69884df0a0234da051c1590ea61ddc2f980a3045d06fe59e81bb9f523e8c2188d3283630ae400786dc835b0ae436e4181961e1dc20bec05114d9044e337826481470284051893881f712a44b4405f8242017a066c16700360504066807d00da05f41bb8a311466172c700874d1dc628a45008ef91a22029c4a480fb022505f60b3801b019a05040be807d00ea3b8c0c08f1d064a38a20c0c01b093636820bec06d0a4600742e5887700da25944928e171525059e0a0818111f227240ea807d003219dc039807500ba01b44f686ef1a3a1fa48418167003a24e4285810708a6007c4ef812902de2d4a0b3c1d500da27b468e87e90ffa1bbc4f0807300ea01744f7833b0b8e1f4c49c816702fa06b46c186ad0e721aac4f4832713ca19fc5c392c6835b017418f801f02522d4a0c0c0cd13d505f602e91511a8604a40838b5302ce24e20a4c17d1c5105060a48db7019a115c8d880df01ba104403686730282006c14e86491952148c41d8e290e6e05f618c8ed0828301f406e80df029219cc0be841100e6006403a806d1392217c0b38b53030227b40a084cd046647d42b089da8303059c94a417d96021e641d683b9053a27244ba823482930074378817c819b03340c081490dea05f63398680829306040ee80dd160203346db807d00ea))))) (q (q (q (ReplayFast.packedGroup 6 0xc860d582a522a5092e12589b11262144426889aa8497142c498423f9832092c11f8c2c861f27cc2e14303990e0c0a184c44908b50c0e5f98a9919490be62ba85771d310a8e2448500834b1b440d240b387f602ca11cc6cf054500ae11c802a834f06e40d340378c7a49ca014c03700510a8625182a085c727145b940898142022216bc35511cd0b563788c62812320b404842c3887e2242150c1c10d490a4e18783271ad90a366658d1f061a2102140cd6507d2271a06bc0d7239206a493b87e884ff142467d41878a0e1edc0c3852a84ef148401e8df4847713dc400897284670e9c00e83a4845f0bb41948f58843f0c8c18e83b684270c9c1928d7e807b003401e8da082bb00e40ae8b730c5a001c15a8ecd0016084c4e986cf0fad084e01c815d16e618b4003866f24f6003401e9049246641ec10f8b9f094a084a10fc03d001a00e40ae8b730c5a001c337927b209241ec15a8ecd173e001c919800d007200f433a8b750427121c461415d8426003401c803d0016087c9238c4902ba0d5c111d11f102d05760ae8fbb0c2e24f41928996843f00f40068b9f20f5084e15a800d007200f4005800704263b3411492271f76239c83d4213801a002c33786750cc6265c32b80870285057670f8c1b07fa389a0a1d1a10ed61d2c715411b8b02209202ac343058a0722013c1c12635003608d8055004e00f40068a49023319ec871400d801a046c73c811b05720ad40048ac500aa050c32886f70a9e38c4301822e801b046c15a82b900aa050c00680090de60e7c36b828c80ab046c15c80550426087c8d8811b1cf200f409081192616057210fc11b00aa00f401382131cf20ad415c8143001a0d147588641043e19ec2b8421f842e09cc5914213804e046c15a82b9028600e40058009000e2b14111821f042619e42774213804e050c00480390236015400582b90446087c1a282b5158a0954109822f804e00f40048673082615c44e78824843f087c3288dde84473eec2a88afa843f0d7c40a4027807a2094013805502360ad415c80090b7e106c08cc121206e12949398906804f050c328811b056a009c01c803d001a002c00480070452153c10f827321c63ac468c85a504fe1f5c3489049104a34fc20e4027807209942d580550446046c15a82b90072099412d85830286003401385b904ee08cc1d44027807209940a1811b04b6082c00482b50b56160c0068a0505122bec08c8b8f02423eac7b78027230a08ec3b58c691c6d088e01c82650b56015480f4143844619ec08d82b50072050c111811b0012001c239822f20661dba117c1430072097c08d803d04de0b14140812117060ae42b8822f07510a0601c8143000e11cc908805484771dac41b80cf0a7a0c3c6694223828600e4132800704b6160c111811b0476046c15a811b028600e4132800704b6160c11182b9007209942d4811b04b608bc2d58055075109f609784a682870d840a142798de21ac431d8ea882870d5c01e88ee80ab046c01c803d00aa05340a1405580aa0d7c08d8039007a096c1058a4880ab046c01c803d00aa05366fb8a4880ab003400480071ae2107c00e811b007a0ba474a8f430c4e015415a8825244200e401e86730cf622f202ac00d0012001c6b8841f003a3a547a186271e920ba408d8039007a002c02a814d0cde091c45181a30bca0c7418588ab18ee019c1ce8aa918b2317c55c8c5a829b00e401e89d120c211f4913831d0ed62d2463f4055801a00240038d71083e007474a8f430c4e0ba47a48815023600e401e800b01fe162402a83ef0bd609bc8248aa916de1824566862112f2123449486e90a660ff4136814d0a09050e08d82b90286205401e8039001a00240038d7106c20ba41ab841f003a3a547a1862704fa0fbc25e8191032609e48d88ad9230e123213ec8a30cde418213cc3610e4609e20a1c11b0572002408d803d1492209479c81930322046c1ce827d15120a04162814303910a0615a811a8287002c003842d028509f608d8039007a0034004800704ca0ad49578b17104a0b1410781c9068219e43e08a1e84f30ba41ab8ba9114508be139846282370034060800f023616ac1178bd91a0616a42d189f101762fd4311422f8182046c1008d0300722f6400d800f001a001c4f080bb045e096c2c182230c4608ce32885a911c908be33882108237030401c8265023608b63398210823700e4060826504be08b408d803d09a213342da822f129608c61188402845f006c1d689fe845b0484110c01d040b2f6400d89c913de02ec4f0417d8db23f545b7834e82f3110c50f4141870e3caa018c0190b5601fa017cb350181008e0118031005a46fc03e83e707be12fc3f18c0d17da12bc01785910b5646c415c829d166a195c2ff402f805a008c03e80310f05008e01680bd01be23340188f2903d2008c03e80730042006401780cd095e133415a8f9d0b6a024c7d74031805a00c458491b0806300b42088023006221d415c814117da064c03c80bd13ae00ba0a0c07d023a49541ef80bd01be08ba018c02d0cf6050401881678dee113c5d0403186aa01746598403237e14845f684d1003a0a744f788f9116a278455b89ea805f04840ec8a6e805b00c41108ff7232a00c41108ff7246200b4268802f1f3a059c01882211fee010c22b8faf02fa2ff20b3c4cd09a2) (ReplayFast.packedGroup 6 0x12400c8c0508a2002c5f240e380160d0447740b980160992024c15b0136002c22880190f1602e4520804920f627d470d8c431db2039c3ae404988a200643c580b911be1be40ad809b0016012438480e7173621941328b8b21cd01268158c3f056a2782005c019045a1be40ad8451003201b426784d10ce619ec07183d30fe20f542a08543000e00240058db308321864024826281c7199c26884cf0df2056c0ee845100da05c40718547150e2d8a071c45102b603c433386730df2209420a83ed01c614741d440f189a2133c37c806d02420644583921d01e218620b8c6730d7a19ec33384d1099e1be40ad81dd08a2006441285bb0556105420c8c0519160e044148b2524d2069c1dc8fff188a24ca0adc1dd0032380a09fc27b116d038e37a85b708a2496c35a401f80ce007a06fc695258d037600e8120819b0bec3e28304812b038c0c14085810a44e4135408f915623844d340758bee2e5c35089528033006406640738036026c5ec896d02b6188a00cc0190569008e4b181071461006600c807d00ea1144815898909a20062010ce731d0210a4670401983d601f403980750032024c2e185bf11d603740f5807d00ea01cc01080df128a3c2427486cf0541006622b81eb00fa037406f8019037222c43198043104900660478457072a07ac0b8807d00e601d406e80df003201740368b5302520b9c67490410db60dec04a8f9d019a0d546db835f05160ae40118a7923ea0e1c18781cb0802187478682f9027e28d414d8985146104fe7868c371cda12e41e882d8812b2d4c1ca81eb00fa01d406e80df027e13340cd80cd057202541d4430f88ae178c0b8807d01be00647ce80cd06be0e744d042e796a6023c22b817100fa01cc06e80df0032010c8d384c50b1a0fac2598a7906be325a047c1eb02e201f4039807501ba037c00c806d128a402c0478bc909822d041af8f9d25ba4104173830e872b07ac0b8807d01ba037c036839507ce2d7c22c89452016023c5e484c117024454572830f0dea410222cc39507ce01f403a845907aa2ffa22cc0dd01be0074580817109660e541f38b5f02e201b40218b8109a241021f3c171003201b45c08dbf1b6e0b521cac0cd03d601f4039807501ba037c45883e704ea0e52187d265098e120a150c17101ba006436c86db05a636dc33e417180fa48c406e80cd02e2128c5c1830f104905c6066807d003219cc33b923100e601d406e80df14de1d8c0b88b530542213442482b8889312140908403160e00f45248aa710f1095612a8c2f003a3a2c40a84490ce6044c3ba809a88930954617801d1d1614440858815002a35ec6658b810b9e1af418c865d1b51095634e810b0c4e143c6f682551ede16748d7918f07eb10bc6624255890a1a7408586271996461c00a92a304aa3a2c04d8d890ee9095622d801d185e189c08582551996026c5cd83cd0a1e374212ac485007a076c537801d185e189c28782550f861f5212ac403007a076c1fa839d087e464440a8d1f05e63ec4328812301d62c1c8c8857303da0b4470a8255194e3fcc73f85f3119d10fe50488c514c90f6e5f08e4c87770c8c1858dac87630fec55242b182160ac216fc2df00da396a1a5c94911b60bd61ac8954857b215c084810b129d0abe31a845f11c907a66ce8d990856364a0dbc03d11c500d601a8d7282fb07a42c1803f207e448c0088a05056a16e43eb41658b0616b401fc67b007e15b4477413983661f5a01fc43f007e082c15a834916be0af201fc43f056a1af41a4856d03d216c437885a51b820bd432882bb058e0b1413882150dce1a3409c8121007e05946c2834b0a6a06da0b2c121173e1644136887709a61b841dd83db150a01641d882ae82731bc432886e70d1a05f409c9013007a05920bec7bb02fa376a21fc5a906ad0d261cf86bc85eb151437885a9224642f45e88013060a1a3c1cf86b68287050c07385ab00fa19ec1144143887e19ec33780e702861a4c2d580c1003a180c379806d19520bd41a485af16de1c4447b889f12fe2f9a0a1c43f0cf616ac060866f01ce00740368143113e3444682842b1a1910fe15a866f01ce1a4a21dd0bd085b039c1144293955e0a3200fc1d70bea0a4c00f44278a12216a20ec15b13dd106e10791b080a301442c24413985234ba024cc3510f6109c024438987121a3c3cc43f986aa1664410847d064e35d41fc8d7287d31a2c3448f3725b90f9e1cf90c4876f234c1d8c3b100d601a444e43b1915e019c476408b8116024c22643a5874a32ac62f43a587f20ff479d439b8b560d321ccd2910d850d366e0801908b6095c8d88019167a33cc12b91b100323bd415a82b9158a1f5c2dc8afb1bae19ec36f834d167a00642218399148a31821cccdd70afa2cf42324391856a23d21c6c6270d0a0e3465f40d78a1a035a1c7c0070022085451c4383835645421bfc00d23210bee2a882fb0511044e9188112868f0f7c4e043458be60862187c30f05690d0e2b191ea840f01b4103839b17dd0d0626890d307a60f542a1800908a2272c20c83d500160f4c2a287f1099e4304131c24b22b908ee54d823a828f051c131433b80da24944b2810714650cd61eb852086630fa46b2432ba02a348a192c01d12710a4e0d590ae851b210414683250525092e125801d0656143c4da432b935626d428484d11361)) (q (ReplayFast.packedGroup 6 0x1ce1ab86df035e161c16b40718016197c015800b0c6a18ec37880590092190437382b30d1e2ffc45b813f0b3e0d5c0a44059801619bc00c8264801701641aa80730ca2241403880e3263a0fa400584571b9e133401b802b0032237c69f817d14a901ce02c8355003201ca038c05906aa00ac005801900da134c038807386ae179c2e7407185aa4364482865b0b9e059202cc0490016016400e812124e21a341788b891bda0fd46e84059805641d4015834900b201b4053807112b2296c53984e315e2142c03b4071814e0164024801900e201cc07c8f87195a3f2c1fe867b1fe901ce053800b10ee03c402c8049003201c407c80fd01ea14ac19d81070fd61f9c3d487dd01b6101c05e80730b2a084449840fd801621dc036892511b6245c01b86ef213e0e2c0b089210fd21a1c84184dd08522da207cc00b10ee01b407c892511b6245c01b86ef213e0e2c0b089210fce1d14343910481f3002c43b852b0fce1e1c07a832d020e0c6c4ab9073006e258207ac00b10ee14ac3f490831f0604c407a8453099a257a07ac4cd14bd01c601b807081b7255c01b833912c102f605e8407084218441ff81b322fd029e0058877090a016434e804900da289c485888310fe25245118a330a160ebc377909f0fd61f9c3f787a90fba00dc5178d6f09b61a1c2068d41014e036c2c985d30ff20efc210857907fd029e02c89490a16002c43b806d1466427c3f387dd144e242c01b8d6f080e012400c8073014e0844210899700d6322206dc5390c1614fa053c0591292142c7f940778dde04da039cf871ed210847ba405980b2007400580238046248a02cc04911de016400e8049003202a43289271006e1bc436d868b00e62b5c2598dcd01ea03e407e4073a4aa1b0202cc00b003a01640908077003201cc10889b10cf608f203bc00b00922a0c00e80da80e704841768059857a0f72015c00b005627ac0368a930b96060c5ef80731a2100ae02c88f900da24942e5802b003a23e446d850b014e358202cc059030625244e4806d1466075403980490032172c2858efd18a605c41fe8a2680b300ac00e802b0de21a0403b86510c7a04845c481890c82174409e805903aa1b120c4c6bb07120ee209ec1d500da04f4548818304d225945bb84f5228d060e00e802a827b00ac00e806d005600dc542805903aa2594283818e80ef00641ba818300b20754015806d027a00741ac82f51cca293c68e85070fd2420c03b413d827a00aa0c1c02b0c7a05ce37880c9803a1a0202cc02b00da27b4377805913b22ca4192405980da27b40ea80730056194468e87eb0fce1fa43e690890f66420c06489c30bae452c2c8805902920d7c4c082a913c1052662e863d027b007402f40598b22270c42f8355003a0d7462e89390c4a18f431d8635020e2794283849f0c8e277c34780590b66278c67682bf22ce0a0c85940c9803203248d5886f0366429a064c06d13da01cc00c89e1019217440d986c710de16544c040c993c201b44f681d51a3a1f9c3c387eb0eca1bbc039802b214e4c744c08d8b0d1a1a3c2ca82511a8627a44ef8317065241ca039c02b0092002c00c806d003603040078d0313da08045ec801d12da07544e689750dde142c29687e92106114c4ef868f00b206241c38ec1216e49bc1168c6080b30d6498e89d8805700ac51a802b1a0601b4371800b1462142478a402b801600ac100807280570164064802b00da148c77140598192016409e800b00da148c54a89b5152e249c0ea835914ae445c0368a970ba2175c8538a1880b3002c036805904da2eec54981490ba2175c8538a1482930524036800b00b22a4c3758bbb0ca209b40158bbf01920e5c2e690a10bfa2a3c40c88110e861ff42058a83099a05cc4b1851500ed05ce23883bd074e481471783c080b3052406483970b9a01b428481d5147e05cc8928be309e6016436486850fd2302c3fe8a9114ca1ab423884cd240a0c9c7178dec829303241cb85cd001601b4491892502921b241be4149924614242e68ada8193002c4f088f9083a27aa015c67b0056278405d804901921c2205dcd030c4602ec5ec40c98016012400c822d08ae11040608a0c805701b400581831286006c024800b00320324339867b04223c74054802b0172267419e81488307006c00c806d0a463c54339867b0a12084405c89b482e701b4291801b075a1e6477741718036172c1ad415b83661b9202cc06d150a3eb402c40f18016115a015cf1918a63a440158efc81c706cc7ce40e191be2c6415c8a3d171d01be71182451895012607080490cf22e6c814804301ce00640058457017a10dc037876d003208441b0800b08ae02f40ec8371056a269c4cb8971067a29f451e8b7d17021132037c01904220d847fb80c9130201bc4cb89a712e20cfc0ec83710d0228f2070c04900322e6c10883612052002c22b80bd01ce37941718413148649cc4a640b9847e47e2024c0e7139600640738265049601b44d9800b08ae010c5cd8f9d1f5e101c96e90291fee10dc1e580c924e201241368cef0fd21ebc21985c7136901be7438173143a01bc14c40499efa3dac742806f18d9002e0058451003201243c585e7016e02e446a85a90b46039c20788248173006405c804981c60d5c00c81dd0df2194402481c501c1012602480e710490126005834101c6) (q (ReplayFast.packedGroup 6 0x4de00588a0824f002c44d411f8016116a08bc00b11a103ee32c8317017d03e6005845c813719441684091865e026a03fce41065e3da203ccf85142d00ee35f83bb07b500e61af89552302236a00ac00b00fe03e426785b50ce6038c1ef811f0cbe14d403c803b00721be477a845b104a02444168b6d024e48140cb80151f1a0eac1f940158016005407d82b881fb00ec01c800b002a06b40f4836501f7264c13c8e7880f3002c03f8079009e03e633791c281eb3a2c3ca843f021a206a079cc7d17d610c463c40d9804a29ca063d25903c502fe1d28f351e620fec62c406d92c628c453d80b122f10196012800b00fe01244d388c71232019403680e718a6311c2178be680db002c05f8025089e29a44d388c712320194058804900da036439087650e3a4224063862f06aa00944d3804903f60b041278a0b0b222aaa063c00b118e012401289a71232019403f8b9f188502fe07980f5004a012400589a7118e29c406389190b3a02fc2d8806521c629d450586ed015e450207ac919018e002c463806d14e200944d3804900ca007453a86ed2282002c4638025134e01941c140f3818e009400589a7118e29c44f0891900ca007453a86ed084d031e0058959118e00944d3804912320194691891912b2002c4638025134e1c8439982e1144d01b60e98918805b16ac5d240258b5601b437b8ba10bde225437b85ab004a33d401285ab1845009626880252422176c6188535005a066c43c402d8092048407d8712804b01b42688a6b004a1ca409080fb12d63312012c5ab0bde1344930844f044a076c0638c8b0376065420b85370e3620245a683d324ba00943ac802d14c2155c2a290f303ee0d7c65040c789a20e9c0b581db089e30c403684cf01e6065c0cd8a610ae60d7c0638a7881e72d340248da081e3002c230402599ae010c07380a3184206ec7298e59004a3872072c26f0da9038e0188bc301c301b403f85ab1dea038422786fb05b6181a070c06d01ce06fa06dc39b1b8102f6050918c816f323443583fd078d0006191817f092e00043b840518dce130c02840a98aba2aea04dc567030101de2b3834280b32acc15a82751621012600580590136046402c809b0dee43d404d80590092178400a85a10b4a1f5c08b823914ea01dc15288c714e20f844ac407780b2026c2f087d7002a16942d08695009201dc2668d3f08ad01de37b927911dd012602c80490136178406080150df6133c2688a6b24f22aac2d085a50cde1f5c331869508f612342f082a521ce4764143815d164a07b202cc05914960ba404d80a903f602dc52d80bd06aa289c48c82f300ee0cdc53a92690efe1e241b3826723a102f605b8a5b00b2292c4638919025e02f44ac8a2725e200aa05ec01d14ea02f453884d114d6016405480b714b6143c0ed86f91496289c97882cb05e63c9205ec0b714b6007453a8685118e24640e98a73242e09fa05bc09b13e2467c22d40a9a3a6026a02cc9f105d2026c00a820b0e3e23cc959865106be2e2c40b819904de469442181b901e600f44be8c411e6e185c513805909d62b3c1d4408384de3a5c3c74077803a01244f8809b0f1a0d5403b895880b3012400e8959144e27c404d805906aa0d7c3c680779232231c52d802b025e292a02cc0590092289c4f8809b002a096c132820b1aa613ac146839f05fe4bc404140598092289c4f8809b00ee1e3400a834d175e097410791c700b101de024801d12b2289c4f8809b002a0d7c1ef878d04b2246417f84e3020e0ee42cd8b9325da30da02cc6f107860a4a024cc31013500ae083838b094d00663af83b88017016433180590dbe1b6400c800b0fb224d2005c0590dbe1b640158ab1001500ae01580191bee0ae415a839d16be01da005c0490ae20164005802b0032194405489cb10a63abc32540a787520e4c1dc40759262041c4cb407194022424083894680b3012441280710056006402c8de51bee02dc43c405980b201d4005802b00920ae415a8e79115a15c4562813880eb0164038800b00560064036856b05720ad473c88ad07522b142e1807504ca097c33680a720d901d601582b500160ae451e8019115a39e4562806d00ea0d8459b8ddf08863e2a03ac00b00560ae451e801911be01243dd88ee80b3016406d80930b8601d405e867301c20d5c02488ee81c3002c038801911be00ac14f827701c102f62a68071003200ac77f866f05121a64132825f0b0e2cda03ac059003201d41088d3c80eb036c2e1809300b201c400c806d00ea02a4071821705121a6405e40e38032016406d809300ea02a42a688df157e0d4c1bc90470edd01d6024807506ae23ba03ac0710032237c005806d053e0d4413b821705120db403a82df17de081c69080e50771036e15a802a80b301c4015887500323b04005855300b2185412485c31d7e0ada02cc071005621d42a980191d82002c024805920ee170c15b83a9171a0f2413b84b280b301c400c88df001600ac036812105720ad451e8e79115a0ea4562805901520d4c05ec6790ede029e2218b7080b300ac43a801911be0124146834f14562a3402c835680ef01244124071805600640058049029a3aba02cc01902b624d2005c00b0ce600ac2d8800b0c7a017c00586350c7601c422f86df00b200ac00c806d06ae01cc48284b11ff2237c1598f8b14a9) (ReplayFast.packedGroup 6 0x107c085805705da00348c881210ae6048c00e80eb230e2e3c39189fa80af005c20f81d903ba00c401f801306ba0d5c328838f054e09ec02b89b10df2133c2c2405782ba03041c68a03134a1e3c4984031807e004c5588eb1002e004c01f80c111e646c432f866b05fa49b4018856f0406077420f81d906ae042c3e182ec80630304009801703ba07640188c0314aa0b5c40181c10c2e03941664031806201f403a403f80fa004c01880c10db6184c01f88f305a6070402b91a9029a29542b780759146012202bc017051200fe01f8017023d00fe06090df04e609bc0098613007e1a6c13880c50062005c03a80c3002e107c13d81dd0d9e19fc03e862503b22d0c08580570106272c4c34057870e32fc02b82ed0a3a09b2061c4d101e101d606090df04de00fc03e8031002e014e11683a9010500fe01886db0db2004c00b801d0cca18ec31e83c5206e07740ec8b890bd2300c176401380623e740608013059e0b4c13781c117160d5c06191b7007d004e00980c100623e74328838f03da00fe00b81d900fa272c0294013807e0d5c060803125ba3e7400680750026030e03e801703b2272c235815c81072f3417440758f1e09bc2908d4b02de03bc1c2403f80624b74060803f0f1e005c0ee8357139601d4176403f802e0764146801385fe0c04009879e8063030401888f3007e030c36f857d010615ac10181cb00bf0d5c02f40c3802e077401f81d90062030416782d304de07045c58a5505ce2694498815d08de00aa041c03f006246c400b808305fa0482041c01700fa0764018862d00a7023c2cc403f802e0304018808303b2077401f835d02ee295416b880300a500fe00b81dd003a09ec018803f03b6200c17389b30dd6267c4d8808f220500fe00b80c10062020c01f88171716014e0e092270da900fe00b801d04f60304018808303b246c401f82cf059a17442be80c307e20b9c4d989a500a61bac342899f05fe0c04366813b1359014e03e801700a6076201fc07d0cea03040188083002e076401f82e700a726944cf82f3011e315a01fc22b05922aba018c66f00a6005c0ec80d10182160c138827304de0b1c16280cf029a26dc01f8e7900ae0a340d2903506020e3c08d84b3041200c2067c0d101820b14163827304e2005c0ec85830a8a07ac73c8057019e0a3202bc00d07ae064c02b8b0a81a30ae406040cf8c3e1f5a029c017055d00c623f841e802f00c40e280168063005c30180310b4a153c37b867b0cc6039c0fb829f0451005e06792090dee005c33e83550c0e014c54e85df21c6034400e898f11d226a44cb8287015e074c15889ab099a01240478c651359034637b860700a6176c92c854f11d224c406881031369034602990e3132e033c00b8a9d0562280c4d584d11255033e90486f7002e19f492c90e3035e1bdc3038017241219f403e83550bbe014c54e9259099a12b4024898b24e239c42f288bd016e033c06880cb0d3e26f44788c65137d06be006837f024615cc075836109de0d4a00bc01700a6265a00bc0c121c61bdc30385db0a9e072c00b8053241219cc0ef81af001221e40bb805e802f2bec00b8f9683bf01f42a786f70c0e176c0e5920921c619cc0d7821d22b608a2029c54f0dee030417790e324b2181c31780c7224e176c02b805305be091c44282dd056e0bd40e581df021608f217ac0c105de438c92c86f7018e181c2ed862f00ae014c1238885056e0b7c2a791270b4d0ade0098011000e0cd408e82b71dda21ca178c65900910b7609382dd1211091e177862f0a9e438c893824685df0bbc0e2c6f70cc616942a786030fae071406082b501ce09c436042ef8cf600c430186f705de38c421d42ef8062180c2d2854f0dee1b644fe829f0c590bae674845685d326cc0dd85f304963e92173c07d0c590a5e1d980af0e7907b601e8d85002e07b210fc21f052e392418f8e54852f0ca41918f54843f37446bd821f05d900d616282ee80530a5c014803485b72e2452e83b88017002c0ca42d997260d1461b4159860e056216ac3e309c10abe08f90df036503d686f82fc8017002c07a41bf801606fa147c28f055d037e14780de819b0a3c066408f8016023a168c00b08910b2e005843e84ab002c12a4231801608c2160c00b07210afe0058346857b002c184402f801600ba0bcc28f02f1059e005816685670a3c20742ab851e1b92154c00b0f050a9e14788608543002c40f429f851e0dba14dc00b08950a6614785ce80f7002c03d429380160eda0dec00b03790a26005855a850f002c39d4103851e040a0b7c28f02dd0a0e00586a284f7002c74a427980162ff213ac28f099109ae1478d2884d3002c8b04263851e23ea12cc28f11f90946005859c8493002c783423f851e35c211cc00b07bd08b600582ea8423002c4d14207851e0c4a100c28f1b1107de14782a683e3002c3f141eb851e2c8a0f4c00b1d9d078e005840283bf002c6ff41dd80163d220ecc00b1e85075600592a083970a3c8c241c5851e1a520d9c00b1029069e0058fb08337002c86d419980161e520cac00b1f55064600588ca831f002c0f8418980163dba0c1c28f0b6506060058ef482fb002c8df4171851e23920b5c00b03bd059600588be82bb002c455415b801622d20a6c28f0aa5052600588b8827f002c463413d8016232209cc00b119d)))) (q (q (ReplayFast.packedGroup 6 0x4546a140398046059448580670642005e0b289491d1e005c044402d886e115a011c1650dda00dc51a4017804605944a481bd035202c40578a2900e2177c050850b231614ac3f690151a46006c00b90df1d3a2722011c949037a28cc01680810352008c01c40818a16427a016ca330dde3a3c0b240238fda40540b280b1145217ac05585271466020468190df225e00b404180228103348c0b240238752008a016c165121600b405a403994661bbc0b2890b00e2065405791d7028a14c414b87f2804721dc011890b02ca220c43f8a35020a040401c8a230a1a440404089c9026636bc03840398a1a44043f487fd21061f9c3c387f30dda0ebc67c836902c24a94342836b012e1aa430681e7052e00e4385408180460204083812701ae249a040c01b1216059451a809f0dda33f45134073818216ac452406d9272042428881bd06aa084404090b113d61cfc3999087099e279a01cc0ad010900de01c801d006e13440908b8911b620d448e4037806e00e6016801d00161bc401c84cf09a20a84036895f087a04c44ad895d02422e2406780ab015e251c2f582c315d901b601c84d1005a019c00e819b00e606ac5c4806c80e701cc01c84d1099e00b400e80c9945a2e2409880ce80e700e400e84d1099e00b4033800b020e0484039835506b203240678129026229441d18b8a819300740cd80c5835601b6036815080e700b4033815500db0cac39a4039807201b2016c00b01c600b400d806700e6272400981e3001e03440f7812f0432006c00e819b004e1bc408383590466053c347872f04921df4327864513ce03143dc89e280e700b401c8067003a066c0138387073e01cc0ca82cb0312041c1d78161099e064409881510e5e1cc4385908301960612039c03900ce047c013839f0026007400586f1018a17ac8d88ef921be2abc106827308c616a42b8827900e616dc2678d3e80e705ac51881b7034100b600e801b127200b4013839f070e002c34e85b71bd2255c4b080dd12aa0d2c41f91c5237100e60398527007101ce293802d0a4e01cc0098067003a066c07481550e661fac06440e980160d5414c403980da00dc033802d003a21dc039800b0072050c074835514c20d540f040e982ae0326285852a80db00dc033802d003a01cc06480e9136209b4170917900da1cd40578767142a46c40fd824f0b2216548718a9281d300dc064801d02d601cc016810700ce03a41aa9179015602bc50a81190afe06dc1298c0081d3002c14c40c980e600b40838027070e006c4f5839f14c6032406ec00b00260d7c14c40c994a62eec13e4037924600b401380c901d20e7c0138387123a245c01b892109ea0372074c01d00161bc434040c9805a007443b8073004e0e1c283810d0a561fa484180a1031900e60138387024a041c00f86ef150a133401b8a8b152204c48888b76805b0074039800b0192256409b802d01d2259493a86ef01da24c401c829881db1fb43ff90150fd61ea4034859523060354217840481d3002c071c6f110a100b6009802d01e1032600e896280e701cc378800b05160322039c9c91462009c1c3800b0d3a37a4039927081bb028456540738d1a28bc27a816302ca02848a440278d7a002e337800b0ce609945b980270c6a18ec31e801d0de2037435d8ab10962117c11b807305d90376005867304ca2dcc01380e90c7a0074358868f109e051c1dc40278c7a0372005c67301c60054076801d03e203e4558868b0d1a1a3c31d865f02e22c9c339866f0c6a18f411c818107d6260c240802704ea0a7400580fc81f318d431d8183097603b600a80f881d7065412a818e81d303a4558863d0c6a18ec0c1845f09760664075813d14ee2474535843d184903ae31e86350c7612ec5428a830dde117c0cc801d027a2e2448e801f14d503a600e863d0d1e1ac409082da81cb15bc255864281a30d7c56140bd839e02f2067c1d311ad030e1c387008137067410d408385061e62040c1d1030d01d60bc886c80bf2f344c640558482122a029c245076100fe0dd83fd01e500c6105858a80570a840e440278c6a081c147845f0b1e083c02f401782864242009c01703660304018801703b2004c03e86670ce619ec0ee8361004e03d401582710c5e0b8c10a823e804f0d840ee81d9003a09ec060841f056200341bf82b50246009c4ca82b88057005c018801d04f626cc375801300fa19cc33d802b06aa1344266804907de26c44d681a3117a0cbc29240318026199c00b80311262076401f800d04ee048408e925506c209ac26880f501da05ac02a403f802e0774009807d0ce619ec015810700a600fc84692ff0091014e009807d0cf600ac178403f802e004c03e867b005646c414482fd083e0424178403180260d8400b81d9002619ec015862f00fa1f0433c867301820b8c10b812101ea098c13780528057004c00b803108220764015803f0cf619cc3bd82e2807f00ac01f80130062005c0ec8411003a134413d841f0c4e19ec33980e8805700fc0098031002e07640ee8651018200ac13d807509a2076c20f8673056200340f2809b0ae60ad4013808080eb00ac73c80c08057005c01f801303b207741aa80c1003a1e3449889a502ba00ac02bc131099e26b201fc01701e100c61b08013807e004c01886370c7e117c55840318062004c00b81dd03b2) (ReplayFast.packedGroup 6 0x2e600480f480f3002403c40b5801229ca058c00905a102b60048a84815700244d940a980120b02053c0090689027e0048288813b00240f440998012399204bc009034d02560048190812300240c7408d80123faa044c009142d02160048138810700244b2408180122a4203dc009124901ce0048a8a80c3002408f402380122a5a001c00101ce2e6c004807b1a1a109468480611a0e48341408cd100e607e45f3897707f6008465a811f0082125c0018437004637e203dc4311c4a3c4c5cd807300f600846cc407b886204d43a780090dfe18740308f0101e2047c21b83e51db6313a020c32f0081010e0df8b7304ca010c1258f128087000475b807b0042010c6808d0d044e32d2021ceb7055a10c40218e7480f709945b9824b1e2d01ce68984311e2d01be15c806d801201b40b9801b0a460002036c06502e60004033c009202101960b9820480ab00241184053885e32d2023c0470cf623da023c9db046a115473488f707fa0fdc4dd896700123b1411c8295010e14cc078404585562aba020cd131e2e10c40004037801203c2019c009033100960a9812f20c900060008021a0523682000cda1004238a40008d9d065e00ca010cd9d00423c54688817f1c52039c05c830700021c5478784a1004a125c019c6731e39009601080b91c520c1c0008c531b3a2e8c1498ed12572097a000cd9d0042314c771814b1c520c8c12080251e320c1c0298f051a223c5402a800102fe3c3c78e8095021d00960108c531dc638a412080251b3a19bc78e809104c23c3a012c009004a3b8c0108c531b3a3bf47598a071e3238a40888f0f02ea12f407882bd088e14d42688533112100966ce802118a63b8c7148323048226640108c53048236740a5866f1e3a481c0da84910082011478792371e090086004834d00fa08946ce8f191c5200cc012879b0eb205643f087710e1e3c7430b8020804b060478c8d9d004a3bf4403870916ba324478240259c520c1c11c807d044a3674134827924623c140278f1d1e2a3444748832f0ee2125c151817f0e9e3c3c5d1875b07b23b44023854508d1008611c89150609005e41082131d11004633988bc801300940088009006e030400b8021130202e40338976804300840328009195200dc87a8085018e092c728402180ca2e6c814800924120a746548043006e030436986fb0042115c04180850116276c17b899680cf01ec214806e80cb002401b80c100221c2201bc0110012019400b82b500ce00dc03684390bb601cc81485351dda065a039c4390bb6177492c80110402133c61184d10c3a0f4c272823a80db005c5e14037802e4964904803680cf002400940178cf6005a032c0130e11005e00880170012004c60b40378a3e0086008804305d5005e008882501ce004401b801700220024126824b0042002400b824d04962e6c2ab802520523fdc02185ef10421f843a8870300ca17c47e8406580862e6c01290291fee005c12680090496208403280110bde0ab42148b131f99019603285751a8901962f780a8802f00440128c8101ce482400880251902039c5cd8886802300940368081085a01cc22080650102039c036802500ce002400880c123563ad2008c073010211142c185df0022438404985a505650046040807301ce160c337806d004a177c004801322463ad400882b30a862bec447876b002d02060b3807280db01b4039406b82ba01ac093407380e600940338009010240ac15a4081a35642e401c4073801240ac15a806706c21bdc328882d0832004404690e10cf6031c4c0406780ce32a2036c67b02cd019e815828b216a170c34c90470fae059a012c07d001330c490885df08ae16ac21c85dd0bb6002401282b9056a02041af84cf0a6a13444d0919506e6139a012c99100131bec0398da1001232a40ad85ab089e02240048ca901021bec039802524b223e44f183b500ce10f432989e7080e145c0619121099601b44f240898df601cc6d080091952270a004c5ab0df610e49048867010a00240c083d504be12b442e8535036243dc0ff4085800e00441424083a10a2074512408181c21812038c8ef007240a407b4063865e0bb201ccc7117d210c463640378c223b1c198402d802e00b421b811e805b28a40b28a27006e005c485802d09a200e40318a01032a02bc26780c8807328ac51a8a27002e28cc0ed80390b8e0f34287816d178e3f0a031ca2b146a005c51989491712048428980a7233e27241d687990b923e92016c01701e1008e03183e522da1e9200bc165121601c4518802d1452289c011801700ce47fc1e687eb0f5210142c88166805b00b4038ca2702ca113c51480b11216074c0338071054a31942678a2c80e3113c514816509a228ac01b8a350a1e242c03380b112922e240a08740807328cc01c8a2f146a13f42e38f14807328bc51a84fd1466171c37580391a06065486f919f04ce288c0388387201901c615c8d02807305945198a2f1452175457487b50f661f7c3fe880f00e228d437588390b8e216449d89c9221e00e4511407182ca28bc5198a2915d21ecc3f38b7914621ef439287b50fbe420c20481691292073c05084ff02c602f40c58d6f1a0600e60ca83871b5d005e518802306ee21fc44181651216019c8ff87eb0fda1ccc80a801702f600e40698099013a0a948e7812d0256)) (q (ReplayFast.packedGroup 6 0x3a009c00d005a001c07380010ce62e4a008c0011829003e000852e800f164400780c90012097c006802d104a2cb40038048801f00340168b9b00020012003c001001203ea000c01d005a000400380e701a20ae400787c3035a015c0ce909917b1003e0378001800e003400c80d1000e039c0048265044a3fdc008874f0ed200b412f833d004608cc00983630002003c32e4001800201046c38b2b1969008e19e8c0f00b20ad4163876e8033185c00580e480270db41484007807219cc0038013001a00ec0164007802600b4003800d0012016c11a805f03760c542f980aa800f0344003801300120894437800d005a00fc0168023079e26e2003c01d0072004c0048029000e097c337806e800f121401692b9067a0b94013801901de464400382d4804f009c8334029801a00b40098029007719bc02d803a8053002401480d1044a00b401c801304be398c70681f51c661d441e7870300a20ca46c987191b9637540598dd2807f002402d803f0fb50146068800901e606ec6f98f9301663e2201cc01301a2003401c80258cde009201cc009005a014401c82ed06523d440dd83fd048619a424a821e802700340098673002619bc00482650039005e02480b5006e000405e80688027004c33d80168027004c016805d00920004020805280bb004c02e83fd138d017600483028027005c33d802d08aa012402e80090026097c60787d10edd01760048502802f00b4410801705da0cbc03f842f1a590026006800880af0ae40d68791014e026a004c0570012017415c81ad00ab015405e820480bb002415c802d00a20bb411783291daa029c33781ba80af0034004802d00b6028c01dc9b9062a10ac7814009801a0024918802d0076001661b803d19960c6465b802d0632001201ec32f183900ee004922b00da151453e82390609002601d8673001100ee15f805701b6007402e802d0076019c01e85f3013223ba02ec02d00ce012402e88170446095c425807080cf00b4756830b06463632004c057057e060401689db01ae012433d8ec9001200ce6db8679013e00ca02bc239003a01ac61e835f047201ac61e85c109623e5c00e91a300ae0344033406b857e01ac6db823908220bfc1b6802d01520004020805308a901ae016882100ba01c2028c31d01c500f64188e0480673b1415c82b5158a014200fc03d017a01e400f8a1909a2283c00691ee803f282c0358a0f007a02f450c801f01ba01ca00fc06b141e0f3401e80bd1432143c03c80ff006620cc3d587b1086a007c28e81db1426108c5048827099e2842039c06b141e00f405e8a190a1e022403c80ff0dd61a9c3568a13070e4a6c46c406b89a200f60398a19142a0524019806b007a0e744a3802d1ee62422039ca1502920224377803300d60e1c2d8839f128e1e04504406b857200ca01eca19029202240eb8a090d0a425c13f403381a2270a012c00d01c1008e0168311033e0062010c00d05d9004603b81f4801b003401080cb04090036035800d055201cc12d8583056a202c33186750b5220940498074801b0d54035802101fe01cc33d802306be097c12881fb009200340198091012e133401284b701290036039867b04be19e43338021001a45bc339822501a2083c106803d095a4b7c05c87c101be09640088e71034602dc163870d0d3e07cc05f403d80e6048401e8193057101ce15f82b880d3171c53a402389a215cc0be8069004601ae00980208047008405e8049004602ea034c021006702c40194057805e000201ec03d0246030c466402380c2008c26783ef21be106c2f58ce90116015c60284cf07de36ec05e90290a3a39e202bc5a90565008e05e8a7501b20124060401f9b3e052200ec037003e0074011888d027d008e00e806900d5007e00f83cb00fa0c0a00fc07d003e007401180570b2a10143d687a90e4a204c039801f017a007408b81d501aa10c48c140738b8e004c8c14057817a029453a4023803e02f400e8c8501ce329465185c70b2a29d200fc0bd003a021401180b500d2007c04084d1015a0f34287807d010a3214814851d17e60284041401f803e1344056401f816a01ec03e80bd004613e4242868309aa021400e80690df2133c039808d09f6020c0ed829b19390076055801d136a171c125808f00fa329200ec01f134a057405580bd004e26c41c3801d0dde1e04498401f803e26d401386f100160e841cf8680803f02ac37580eb01a2260400f89b1015e015c49840af89a2133c797405781561bac00f89b102ba269c04788e9002600b408380af00ae033a057c15d11d2074c00980c4803f03444c0815d134e03ac4748013003e2ad4057802d131e041c603893081d703b407589b081db26bc07689ab017a26d427c80bd136a02ac047807d039903b600980ab09a226c4076893103fa03044da40ed82ba02ac009808f165d03ae293803681d3475447c40e386460ee2031c02d057e08e400b8aa90075005e00b8e4d00c63e1a00cc52900b60062070c4eb00590376313802c81a7036c12d40bd817a002c26785b524e21a2c2db8b8100c2032469f80d3005d02f6268851900c246c406480bd0065035e146802c81a70ad40458a0481a322cc00d80028197007481b81728193000c6d040c78cde19ec14640c3856a0b140e1825a8183171c000400980120b6205ec00901d5) (q (ReplayFast.packedGroup 4 0x97c97f8c051c321f4430d803d003d002e0068007005a0d7c339867b0472071c0c08032800f003400382ed0016039c0168477004a19d406380db04b6010496f87d10076004c022400b800e003c23b803504ca004415c81bf0be60afc01f85b5097a4b7c02980ac800f00b400380370016034a009c00500a200c45c582bf0372115c05e86af00b9002e6eb800b01ce0034337806c8017133c1cc4007857200b401a826504720afc15a800b000a001c04c82ff00c6016c0098a368017099415a82bf006a013c0c082390016016401b8a3d002a035a02cc2b5005e0994027839d00ae4abc02c854b0a86019c55880d680170e7c0058dcf00b101b61fc804080d719bc47b401380b617cc186801280d328dc389403584ba0072000c0011cdd007e01a801e806300c400f40678576033202fc0011045017673c801e80b70004199405985762c5a02bc2bb10f1014e000848e80a33be400f4049800238d2020c0011f3d00fe0009300807b0aec706403b8576027201cc001202d00be15d8ac480530aec0174027a362007a00cc2bb1335004e0008e3880230004725400f80023932004c0011c39001e137801e800b082c00f4001803a002400282650cde00b4000876b007a0082002c00d002600b400080070cde0012003c02d000e00043158011085e) (ReplayFast.packedGroup 3 0x7400380030cde01940004003800e000402a8007000200a45ec801b005a097400280110042041c110893880030004006802d0ce6000c0074001805a0004006806a8003001c016800d04ba034423b88f704ca002c000806913c2197c335804f0472002402f815f010d004600380e8801f011c00b4007800e0072005c1130085001e00b8007005a19cc33d800b001a0ae412f802312e230dc01c8b2d08520122005c00b000e094c0c0827900960134007802700c1003e15a82b9005e1dbc2dc801900ae33dc015400b800e19ec016835f0ce615c433c800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32606 : (runProg 6 (evenMask 217) (s32606,get4 s32606 0) p32606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h104 h108 h110 h118 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32606 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,(R (R (R Z5420 u32 32) u90 90) u96 96),Z934,Z934⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6734 u88 88),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2885 u40 40),(R Z7180 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4378 u32 32) u90 90) u96 96),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1070,(R (R Z5733 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2134,Z6840,Z2134,Z2134⟩,⟨(R u63 Z3125 63),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z460,(R Z4946 u76 76),Z460,Z460⟩,⟨(R Z1283 u90 90),(R Z6098 u70 70),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2358,(R (R Z6947 u70 70) u88 88),Z2358,Z2358⟩,⟨Z3319,(R (R Z7535 u88 88) u110 110),Z3319,Z3319⟩⟩,⟨⟨Z690,(R (R Z5197 u32 32) u96 96),Z690,Z690⟩,⟨Z1496,Z6438,Z1496,Z1496⟩,⟨(R u113 Z2623 113),(R Z7052 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3575,(R Z7684 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3849,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R Z5518 u90 90),Z967,Z967⟩,⟨(R u38 Z1930 38),(R Z6753 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2958 113),(R (R Z7206 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4757 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1089,(R Z5954 u70 70),Z1089,Z1089⟩,⟨(R u108 Z2164 108),Z6873,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3195,Z7374,Z3195,Z3195⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5007 u32 32) u76 76) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1301,(R Z6174 u82 82),Z1301,Z1301⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6971 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3394,Z7568,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z726 15),(R Z5237 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,Z6566,Z1536,Z1536⟩,⟨(R u124 Z2678 124),Z7095,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3647,Z7722,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4006 u32 32) u96 96),Z88,Z88⟩,⟨Z984,(R Z5573 u90 90),Z984,Z984⟩,⟨(R u104 Z2004 104),(R Z6793 u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3008,(R Z7228 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4816 u90 90) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1154,(R Z6015 u110 110),Z1154,Z1154⟩,⟨(R u108 Z2219 108),(R Z6893 u70 70),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3232 63),Z7460,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5084,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1371,Z6246,Z1371,Z1371⟩,⟨(R u113 Z2525 113),(R (R Z6999 u70 70) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,Z7611,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z751 79),(R Z5313 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6663,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2750 u118 118),Z7118,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3699,(R Z7763 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z150,(R (R Z4271 u32 32) u96 96),Z150,Z150⟩,⟨(R Z1020 u82 82),(R (R Z5658 u32 32) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6816 u118 118),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u124 Z3101 124),(R (R Z7253 u82 82) u110 110),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4921 u76 76),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1192,(R Z6063 u70 70),Z1192,Z1192⟩,⟨Z2340,(R (R (R Z6913 u70 70) u82 82) u110 110),Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R Z7509 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5143 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6346,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z7646,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5363 u32 32) u96 96) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1772,(R (R Z6714 u70 70) u82 82),Z1772,Z1772⟩,⟨(R u127 Z2841 127),(R Z7148 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3739,(R Z7814 u110 110),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5443 u32 32) u96 96),Z941,Z941⟩,⟨(R u38 Z1873 38),Z6738,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2912,(R Z7187 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4470 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z5739 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2142,Z6847,Z2142,Z2142⟩,⟨(R u127 Z3151 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z472,(R (R (R Z4955 u32 32) u76 76) u96 96),Z472,Z472⟩,⟨Z1289,Z6110,Z1289,Z1289⟩,⟨(R u38 Z2362 38),(R (R Z6951 u70 70) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3325,(R (R Z7542 u88 88) u110 110),Z3325,Z3325⟩⟩,⟨⟨Z694,Z5202,Z694,Z694⟩,⟨Z1505,(R Z6478 u110 110),Z1505,Z1505⟩,⟨(R u113 Z2634 113),Z7079,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,Z7688,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R (R (R Z5534 u32 32) u90 90) u96 96),Z972,Z972⟩,⟨(R u38 Z1934 38),(R (R Z6760 u82 82) u110 110),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2986 u60 60),(R (R (R Z7213 u82 82) u88 88) u118 118),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z268,(R Z4770 u90 90),Z268,Z268⟩,⟨Z1093,(R Z5962 u82 82),Z1093,Z1093⟩,⟨Z2172,(R Z6881 u118 118),Z2172,Z2172⟩,⟨Z3200,(R Z7395 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z512,(R (R Z5014 u76 76) u100 100),Z512,Z512⟩,⟨Z1305,(R Z6194 u82 82),Z1305,Z1305⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6979 u70 70),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3417,(R Z7576 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5260 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6586 u110 110),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u124 Z2688 124),(R Z7103 u110 110),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3654,(R Z7730 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z113,(R Z4070 u76 76),Z113,Z113⟩,⟨Z988,(R Z5585 u90 90),Z988,Z988⟩,⟨(R u104 Z2010 104),(R Z6797 u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),(R (R Z7234 u82 82) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,(R (R Z4852 u32 32) u96 96),Z353,Z353⟩,⟨Z1171,(R Z6023 u118 118),Z1171,Z1171⟩,⟨Z2241,(R (R Z6899 u70 70) u118 118),Z2241,Z2241⟩,⟨(R u63 Z3238 63),(R Z7488 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z576,(R (R (R Z5104 u32 32) u90 90) u96 96),Z576,Z576⟩,⟨Z1382,Z6282,Z1382,Z1382⟩,⟨(R u113 Z2529 113),(R (R Z7007 u70 70) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,(R Z7629 u110 110),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6690 u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,Z7127,Z2768,Z2768⟩,⟨Z3707,Z7767,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z160,Z4282,Z160,Z160⟩,⟨Z1037,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1037,Z1037⟩,⟨Z2105,Z6820,Z2105,Z2105⟩,⟨(R u124 Z3108 124),(R Z7257 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1201,(R Z6070 u70 70),Z1201,Z1201⟩,⟨(R Z2344 u110 110),(R Z6924 u70 70),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3264,(R Z7513 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),(R Z5150 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R Z6366 u88 88),Z1470,Z1470⟩,⟨(R u49 Z2551 49),(R (R Z7036 u70 70) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z7651,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5368 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,(R Z6719 u70 70),Z1791,Z1791⟩,⟨(R u127 Z2850 127),Z7162,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3759,(R (R Z7838 u110 110) u118 118),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,(R (R Z5458 u32 32) u96 96),Z951,Z951⟩,⟨Z1912,Z6745,Z1912,Z1912⟩,⟨(R u113 Z2940 113),(R Z7192 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4550 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1080,(R (R Z5744 u32 32) u96 96),Z1080,Z1080⟩,⟨Z2146,Z6855,Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z482,(R (R Z4975 u76 76) u90 90),Z482,Z482⟩,⟨Z1293,Z6134,Z1293,Z1293⟩,⟨(R u38 Z2366 38),(R (R (R Z6957 u70 70) u88 88) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3351,(R Z7556 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z703,(R Z5212 u100 100),Z703,Z703⟩,⟨Z1509,Z6546,Z1509,Z1509⟩,⟨Z2647,(R Z7084 u88 88),Z2647,Z2647⟩,⟨Z3620,Z7694,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R (R (R Z5538 u32 32) u90 90) u96 96),Z976,Z976⟩,⟨(R u38 Z1944 38),(R Z6765 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2990,(R Z7217 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z309 15),Z4781,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5974 u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2182,(R Z6885 u70 70),Z2182,Z2182⟩,⟨Z3210,(R Z7400 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5062 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1341,(R (R Z6218 u82 82) u110 110),Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6988 u70 70) u110 110),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3433,Z7588,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5264 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6595 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),Z7107,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3677,Z7738,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4190,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,(R (R Z5602 u32 32) u96 96),Z996,Z996⟩,⟨(R u104 Z2065 104),(R Z6803 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7238 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z367,(R (R Z4858 u32 32) u96 96),Z367,Z367⟩,⟨(R Z1179 u88 88),(R Z6031 u70 70),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R (R Z6903 u70 70) u82 82) u88 88),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u127 Z3249 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z5112 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1392,Z6298,Z1392,Z1392⟩,⟨(R u113 Z2534 113),(R Z7013 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,Z7633,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z762 15),(R Z5334 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1758,(R (R Z6696 u110 110) u118 118),Z1758,Z1758⟩,⟨Z2806,(R Z7133 u110 110),Z2806,Z2806⟩,⟨Z3713,(R (R Z7792 u110 110) u118 118),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z165,Z4290,Z165,Z165⟩,⟨Z1052,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1052,Z1052⟩,⟨Z2115,(R Z6827 u118 118),Z2115,Z2115⟩,⟨(R u124 Z3112 124),(R Z7264 u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4936 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,(R (R Z6086 u70 70) u110 110),Z1235,Z1235⟩,⟨(R u38 Z2350 38),(R Z6931 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7521 u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5175,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,(R Z6390 u88 88),Z1480,Z1480⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7042 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3536,Z7659,Z3536,Z3536⟩⟩,⟨⟨Z885,(R Z5379 u100 100),Z885,Z885⟩,⟨(R Z1814 u100 100),(R Z6723 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2860,(R Z7170 u118 118),Z2860,Z2860⟩,⟨Z3763,(R Z7850 u110 110),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z963,(R (R Z5463 u32 32) u96 96),Z963,Z963⟩,⟨(R Z1920 u102 102),(R Z6749 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4737 u76 76) u90 90),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1085,Z5843,Z1085,Z1085⟩,⟨Z2156,(R Z6861 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3166 127),(R Z7366 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z492,(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),Z492,Z492⟩,⟨Z1297,(R Z6162 u118 118),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6967 u70 70) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,(R (R Z7564 u88 88) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5225 u90 90) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1519,Z6558,Z1519,Z1519⟩,⟨Z2670,(R (R Z7091 u88 88) u110 110),Z2670,Z2670⟩,⟨Z3639,Z7702,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R Z5547 u90 90) u100 100),Z980,Z980⟩,⟨(R Z1998 u40 40),(R Z6777 u118 118),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2997,(R Z7224 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4802 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),Z5994,(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u118 118)⟩,⟨(R Z2212 u44 44),(R Z6889 u70 70),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3226 u110 110),(R Z7419 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5077 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,(R (R Z6227 u82 82) u118 118),Z1364,Z1364⟩,⟨(R u49 Z2511 49),(R Z6992 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3439,(R Z7601 u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z747 79),(R Z5273 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6623 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),(R Z7114 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3684,(R Z7746 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4258 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,(R Z5610 u100 100),Z1016,Z1016⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6808,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u127 Z3062 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4906 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1185,(R (R Z6046 u70 70) u88 88),Z1185,Z1185⟩,⟨Z2302,(R (R Z6907 u70 70) u82 82),Z2302,Z2302⟩,⟨(R u127 Z3253 127),(R Z7503 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5138 u32 32) u96 96) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1397,Z6318,Z1397,Z1397⟩,⟨(R u49 Z2543 49),(R Z7024 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,(R Z7641 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5341 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1762 u100 100),Z6706,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7141 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3721,(R Z7804 u110 110),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4312,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,(R (R Z5726 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2128,(R Z6835 u110 110),Z2128,Z2128⟩,⟨(R u124 (R u108 Z3116 108) 124),(R Z7271 u82 82),(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1273,(R Z6091 u70 70),Z1273,Z1273⟩,⟨Z2354,(R Z6938 u70 70),Z2354,Z2354⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7527 u88 88) u110 110),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z669,Z5186,Z669,Z669⟩,⟨Z1491,Z6414,Z1491,Z1491⟩,⟨(R u49 Z2608 49),(R Z7047 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3553,(R Z7676 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z889,Z5408,Z889,Z889⟩,⟨Z1822,(R Z6730 u70 70),Z1822,Z1822⟩,⟨(R Z2880 u40 40),(R (R Z7174 u82 82) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R Z5424 u90 90),Z935,Z935⟩,⟨(R (R Z1843 u40 40) u44 44),Z6735,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u104 Z2891 104),(R (R Z7184 u82 82) u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z194,(R (R (R Z4379 u32 32) u90 90) u96 96),Z194,Z194⟩,⟨Z1071,(R (R Z5734 u32 32) u96 96),Z1071,Z1071⟩,⟨Z2135,Z6842,Z2135,Z2135⟩,⟨(R u63 Z3127 63),(R (R Z7289 u82 82) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z465,(R Z4949 u76 76),Z465,Z465⟩,⟨(R Z1285 u90 90),(R Z6099 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2359 38),(R (R Z6948 u70 70) u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3320,(R Z7536 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z691,(R Z5198 u100 100),Z691,Z691⟩,⟨Z1497,(R Z6442 u118 118),Z1497,Z1497⟩,⟨(R u113 Z2624 113),Z7056,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3578,(R Z7685 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z969,(R (R (R Z5521 u32 32) u90 90) u96 96),Z969,Z969⟩,⟨(R u38 Z1931 38),(R Z6754 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2961,(R (R Z7207 u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z263 38),(R Z4758 u100 100),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1090,(R Z5955 u70 70),Z1090,Z1090⟩,⟨(R u108 Z2165 108),(R Z6878 u110 110),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3196,Z7376,Z3196,Z3196⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5008 u32 32) u76 76) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1302,(R (R Z6178 u82 82) u88 88),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6972 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3395,Z7569,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),Z5241,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1546,Z6570,Z1546,Z1546⟩,⟨(R u124 Z2682 124),Z7096,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3649,(R Z7727 u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4058 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,(R Z5577 u90 90),Z985,Z985⟩,⟨(R u104 Z2006 104),(R Z6794 u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3016 u90 90),(R Z7229 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4827 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1155,(R Z6016 u110 110),Z1155,Z1155⟩,⟨(R u108 Z2223 108),(R Z6895 u70 70),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3233 63),(R (R Z7484 u110 110) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z562 u76 76),Z5087,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1375,Z6254,Z1375,Z1375⟩,⟨(R u113 Z2526 113),(R Z7001 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R Z7619 u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5316 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6666 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2756 38),(R Z7124 u110 110),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3703,(R (R Z7764 u110 110) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4272 u32 32) u96 96),Z152,Z152⟩,⟨(R Z1021 u88 88),(R (R Z5659 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2083,Z6817,Z2083,Z2083⟩,⟨(R u124 (R u108 Z3105 108) 124),(R Z7254 u82 82),(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨Z406,(R (R Z4923 u76 76) u90 90),Z406,Z406⟩,⟨Z1194,(R Z6064 u70 70),Z1194,Z1194⟩,⟨Z2341,(R (R Z6914 u70 70) u82 82),Z2341,Z2341⟩,⟨(R u127 Z3260 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5144 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R Z6350 u88 88),Z1447,Z1447⟩,⟨(R u49 Z2548 49),(R (R Z7033 u70 70) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,(R Z7648 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5365 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1785,(R Z6715 u70 70),Z1785,Z1785⟩,⟨(R u127 Z2846 127),(R Z7150 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3741,(R Z7815 u118 118),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R (R (R Z5454 u32 32) u96 96) u100 100),Z948,Z948⟩,⟨(R u38 Z1874 38),Z6739,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2920 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1076,(R (R Z5740 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2143,Z6848,Z2143,Z2143⟩,⟨(R u127 Z3152 127),(R Z7308 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z475,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z475,Z475⟩,⟨Z1290,(R Z6114 u88 88),Z1290,Z1290⟩,⟨(R u38 Z2363 38),(R (R Z6953 u70 70) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3327,(R (R Z7553 u88 88) u110 110),Z3327,Z3327⟩⟩,⟨⟨Z695,Z5204,Z695,Z695⟩,⟨Z1506,(R Z6486 u118 118),Z1506,Z1506⟩,⟨(R u113 Z2635 113),(R Z7080 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,Z7689,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R (R (R Z5535 u32 32) u90 90) u96 96),Z973,Z973⟩,⟨(R u38 Z1941 38),(R Z6761 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2987 u60 60),(R (R Z7214 u82 82) u88 88),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z300,(R (R Z4773 u32 32) u96 96),Z300,Z300⟩,⟨Z1094,(R Z5964 u82 82),Z1094,Z1094⟩,⟨(R u108 Z2176 108),Z6882,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3201,Z7396,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z513 15),(R Z5038 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1306,(R Z6198 u82 82),Z1306,Z1306⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6980 u70 70) u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3418,Z7577,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5261 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1550 u96 96),(R Z6587 u110 110),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u124 Z2691 124),Z7104,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3658,Z7731,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R (R (R Z5598 u32 32) u96 96) u100 100),Z989,Z989⟩,⟨(R u104 Z2013 104),(R Z6798 u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7235 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z356,(R (R Z4853 u32 32) u96 96),Z356,Z356⟩,⟨Z1174,Z6026,Z1174,Z1174⟩,⟨(R u108 Z2269 108),(R Z6900 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3241 63),(R Z7489 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,(R (R Z5105 u90 90) u100 100),Z579,Z579⟩,⟨Z1388,(R Z6286 u118 118),Z1388,Z1388⟩,⟨(R u113 Z2530 113),(R Z7008 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7630 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z758,(R (R Z5330 u90 90) u100 100),Z758,Z758⟩,⟨Z1712,(R Z6691 u110 110),Z1712,Z1712⟩,⟨(R u38 Z2769 38),Z7128,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3708,(R Z7768 u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z161,Z4284,Z161,Z161⟩,⟨Z1046,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1046,Z1046⟩,⟨Z2107,Z6823,Z2107,Z2107⟩,⟨(R u124 (R u108 Z3109 108) 124),(R (R Z7261 u82 82) u110 110),(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4927 u76 76) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1203 u32 32),(R Z6072 u70 70),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2345 u110 110),(R (R Z6928 u70 70) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3266 63),(R (R Z7518 u88 88) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5156 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,(R Z6370 u88 88),Z1471,Z1471⟩,⟨(R u113 Z2569 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3521,(R Z7656 u110 110),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5369 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,(R Z6720 u70 70),Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R Z7167 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3760,(R Z7839 u110 110),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R (R Z5459 u32 32) u96 96),Z952,Z952⟩,⟨Z1913,(R Z6746 u118 118),Z1913,Z1913⟩,⟨(R u113 Z2943 113),(R Z7193 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4561 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1081,(R (R Z5747 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2153,Z6857,Z2153,Z2153⟩,⟨(R u127 Z3163 127),Z7340,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z483,(R (R Z4976 u76 76) u90 90),Z483,Z483⟩,⟨Z1294,Z6138,Z1294,Z1294⟩,⟨Z2367,(R (R Z6958 u70 70) u88 88),Z2367,Z2367⟩,⟨Z3352,(R (R Z7561 u88 88) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z709,Z5219,Z709,Z709⟩,⟨Z1510,(R Z6554 u110 110),Z1510,Z1510⟩,⟨Z2653,(R Z7085 u88 88),Z2653,Z2653⟩,⟨Z3632,(R Z7695 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z977,(R (R (R Z5539 u32 32) u90 90) u96 96),Z977,Z977⟩,⟨(R (R u38 Z1945 38) u40 40),Z6767,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2991 u60 60),(R Z7218 u82 82),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4785 u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5978,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R Z2187 u110 110),(R Z6886 u70 70),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3216,(R Z7408 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z524 15),(R Z5063 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1343,(R (R Z6219 u82 82) u110 110),Z1343,Z1343⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6989 u70 70),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3434,(R Z7593 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5265 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6598,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),Z7108,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3680,(R Z7739 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4210 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,(R (R Z5604 u32 32) u96 96),Z1004,Z1004⟩,⟨(R u104 Z2066 104),(R (R Z6804 u88 88) u118 118),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3056 127),(R Z7239 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4861 u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1180 u88 88),(R (R Z6034 u70 70) u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6904 u70 70) u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3250 127),(R Z7500 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5114 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1393,Z6302,Z1393,Z1393⟩,⟨(R u113 Z2540 113),(R (R Z7014 u70 70) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z763 15),(R Z5336 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6699 u110 110),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u63 Z2811 63),Z7134,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3715,(R Z7793 u110 110),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z173,Z4292,Z173,Z173⟩,⟨Z1053,(R (R (R Z5714 u32 32) u96 96) u100 100),Z1053,Z1053⟩,⟨Z2116,Z6828,Z2116,Z2116⟩,⟨(R u124 (R u108 Z3113 108) 124),(R (R Z7268 u82 82) u110 110),(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4937 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1236,(R (R Z6087 u70 70) u110 110),Z1236,Z1236⟩,⟨Z2351,(R (R Z6932 u70 70) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3292 127),(R Z7522 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5177,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R (R Z6394 u88 88) u118 118),Z1481,Z1481⟩,⟨Z2594,(R Z7043 u82 82),Z2594,Z2594⟩,⟨Z3545,(R Z7665 u118 118),Z3545,Z3545⟩⟩,⟨⟨Z886,(R Z5381 u100 100),Z886,Z886⟩,⟨(R Z1815 u100 100),(R (R Z6727 u70 70) u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2872,Z7171,Z2872,Z2872⟩,⟨Z3764,(R (R Z7851 u110 110) u118 118),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,(R (R (R Z5510 u32 32) u90 90) u96 96),Z964,Z964⟩,⟨(R Z1922 u102 102),(R (R Z6750 u82 82) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z256 38),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1086,Z5846,Z1086,Z1086⟩,⟨(R Z2158 u44 44),Z6862,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3175,Z7369,Z3175,Z3175⟩⟩,⟨⟨Z503,(R (R (R Z5004 u32 32) u76 76) u96 96),Z503,Z503⟩,⟨Z1298,(R Z6163 u118 118),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6968 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3378,(R Z7565 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z5228 u90 90),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1520,(R Z6562 u118 118),Z1520,Z1520⟩,⟨(R Z2671 u60 60),(R Z7092 u88 88),(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3641,Z7704,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,(R Z5562 u90 90),Z981,Z981⟩,⟨(R Z2001 u40 40),Z6778,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u124 Z3002 124),(R (R Z7225 u82 82) u118 118),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4803 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1129,Z5998,Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R Z6890 u70 70),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z7442 u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5078 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1366,(R Z6230 u82 82),Z1366,Z1366⟩,⟨(R u49 Z2515 49),(R Z6993 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,Z7602,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),(R Z5276 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6624 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z7115,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3686,(R Z7755 u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4260 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5653 u32 32) u96 96) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6809,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z3063 127),(R Z7247 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z379 u40 40),(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1186,(R Z6050 u70 70),Z1186,Z1186⟩,⟨Z2318,(R (R Z6908 u70 70) u82 82),Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R Z7504 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R (R Z5140 u32 32) u96 96),Z618,Z618⟩,⟨Z1402,(R Z6334 u110 110),Z1402,Z1402⟩,⟨(R u49 Z2544 49),(R (R Z7025 u70 70) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,Z7642,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z788 79),Z5346,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1765,(R Z6710 u118 118),Z1765,Z1765⟩,⟨(R u127 Z2834 127),Z7142,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3724,(R Z7806 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4326 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1064,(R (R Z5728 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2130,Z6836,Z2130,Z2130⟩,⟨(R u124 (R u108 Z3117 108) 124),(R (R Z7279 u82 82) u110 110),(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4942 u76 76) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1274,(R (R Z6094 u70 70) u118 118),Z1274,Z1274⟩,⟨Z2355,(R (R Z6944 u70 70) u118 118),Z2355,Z2355⟩,⟨(R u127 Z3298 127),(R Z7528 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z671,Z5187,Z671,Z671⟩,⟨Z1493,Z6418,Z1493,Z1493⟩,⟨(R u49 Z2610 49),(R (R Z7049 u82 82) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,Z7677,Z3559,Z3559⟩⟩,⟨⟨Z917,Z5411,Z917,Z917⟩,⟨Z1828,(R Z6731 u82 82),Z1828,Z1828⟩,⟨(R Z2882 u40 40),(R Z7176 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R Z5427 u90 90),Z936,Z936⟩,⟨(R (R Z1844 u40 40) u44 44),Z6736,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u104 Z2902 104),(R Z7185 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4393 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1072,(R (R Z5735 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2136,(R Z6844 u110 110),Z2136,Z2136⟩,⟨(R u63 Z3128 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z470,(R Z4951 u76 76),Z470,Z470⟩,⟨(R Z1286 u90 90),(R Z6102 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2360,(R (R Z6949 u70 70) u88 88),Z2360,Z2360⟩,⟨Z3323,(R (R Z7537 u88 88) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z692,Z5200,Z692,Z692⟩,⟨Z1499,Z6446,Z1499,Z1499⟩,⟨(R u113 Z2632 113),Z7065,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,Z7686,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R Z5525 u90 90),Z970,Z970⟩,⟨(R u38 Z1932 38),(R Z6755 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2965,(R (R (R Z7211 u82 82) u88 88) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z265 38),Z4768,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1091,Z5958,Z1091,Z1091⟩,⟨(R u108 Z2166 108),(R (R Z6879 u110 110) u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3197,(R Z7392 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5009 u32 32) u76 76) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1303,(R Z6182 u82 82),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6976 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,(R Z7574 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5247 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6578,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u124 Z2684 124),Z7097,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3651,(R (R Z7728 u110 110) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4060 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,(R Z5581 u90 90),Z986,Z986⟩,⟨(R u104 Z2007 104),(R Z6795 u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3018,(R Z7230 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4838 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1167,Z6018,Z1167,Z1167⟩,⟨(R u108 Z2224 108),(R (R Z6897 u70 70) u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3234 63),(R Z7486 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z567,(R Z5088 u90 90),Z567,Z567⟩,⟨Z1376,Z6270,Z1376,Z1376⟩,⟨(R u113 Z2527 113),(R (R Z7005 u70 70) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R Z7627 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z754 79),Z5326,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6667 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2761 38),Z7125,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3704,(R Z7765 u110 110),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z158,(R Z4274 u100 100),Z158,Z158⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5660 u32 32) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2084,Z6818,Z2084,Z2084⟩,⟨(R u124 Z3106 124),(R (R Z7255 u82 82) u118 118),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4924 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1195,(R Z6066 u70 70),Z1195,Z1195⟩,⟨(R Z2342 u110 110),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3261 127),(R Z7511 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5145 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,(R Z6354 u88 88),Z1452,Z1452⟩,⟨(R u49 Z2549 49),(R (R Z7034 u70 70) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3510,Z7649,Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5366 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,(R Z6716 u70 70),Z1788,Z1788⟩,⟨(R u127 Z2847 127),Z7151,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3756,(R Z7817 u118 118),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,(R (R Z5456 u32 32) u96 96),Z949,Z949⟩,⟨(R u38 Z1879 38),Z6740,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2921 49),(R Z7190 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1077,(R (R Z5742 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2144,(R Z6852 u110 110),Z2144,Z2144⟩,⟨(R u127 Z3153 127),(R Z7309 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,(R (R (R Z4969 u76 76) u90 90) u100 100),Z478,Z478⟩,⟨Z1291,Z6118,Z1291,Z1291⟩,⟨Z2364,(R (R (R Z6955 u70 70) u88 88) u110 110),Z2364,Z2364⟩,⟨Z3328,(R Z7554 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z696,(R Z5208 u90 90),Z696,Z696⟩,⟨Z1507,Z6534,Z1507,Z1507⟩,⟨(R u113 Z2636 113),(R Z7082 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3596,Z7691,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,(R (R (R Z5536 u32 32) u90 90) u96 96),Z974,Z974⟩,⟨(R u38 Z1942 38),(R (R Z6762 u82 82) u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2988 u60 60),(R Z7215 u82 82),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4774 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1095,Z5966,Z1095,Z1095⟩,⟨(R u108 Z2177 108),(R Z6883 u118 118),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3202,(R Z7397 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z517 15),(R Z5055 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1307,(R Z6202 u82 82),Z1307,Z1307⟩,⟨(R Z2477 u44 44),(R Z6981 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3420,(R Z7584 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5262 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6590,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2696 u100 100),(R Z7105 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3660,(R Z7732 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4128,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R Z5600 u32 32) u96 96),Z990,Z990⟩,⟨Z2029,(R Z6800 u88 88),Z2029,Z2029⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7236 u82 82) u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z359,(R (R Z4855 u32 32) u96 96),Z359,Z359⟩,⟨(R Z1176 u88 88),Z6028,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6901 u70 70) u82 82),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u63 Z3247 63),(R Z7490 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z582,(R Z5110 u90 90),Z582,Z582⟩,⟨Z1389,Z6290,Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R Z7010 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7631,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z759 15),(R Z5332 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1723 38),(R (R Z6694 u110 110) u118 118),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u38 Z2773 38),Z7129,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3710,(R Z7772 u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z162,Z4286,Z162,Z162⟩,⟨Z1048,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1048,Z1048⟩,⟨Z2108,(R Z6825 u110 110),Z2108,Z2108⟩,⟨(R u124 Z3110 124),(R Z7262 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4930 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1207 u32 32),(R Z6078 u70 70),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2347,(R Z6929 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z7519 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5173,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,(R Z6378 u88 88),Z1478,Z1478⟩,⟨(R u113 Z2570 113),(R Z7040 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3524,Z7657,Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5370 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u100 100),(R Z6721 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2855,(R (R Z7168 u110 110) u118 118),Z2855,Z2855⟩,⟨Z3761,Z7841,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R (R Z5460 u32 32) u96 96),Z960,Z960⟩,⟨(R Z1918 u102 102),Z6747,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),(R Z7199 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4578 u100 100),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1082,(R (R Z5749 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2154,(R Z6859 u110 110),Z2154,Z2154⟩,⟨(R u127 Z3164 127),Z7343,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z484,(R (R (R Z4980 u32 32) u76 76) u96 96),Z484,Z484⟩,⟨Z1295,(R Z6155 u110 110),Z1295,Z1295⟩,⟨(R u38 Z2368 38),(R Z6959 u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3357,(R (R (R Z7562 u88 88) u110 110) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R Z718 u70 70),(R Z5222 u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1517,(R Z6555 u110 110),Z1517,Z1517⟩,⟨Z2666,(R Z7086 u88 88),Z2666,Z2666⟩,⟨Z3633,Z7696,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z978,(R (R (R Z5541 u32 32) u90 90) u96 96),Z978,Z978⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6775 u110 110),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u124 Z2992 124),(R Z7219 u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4788 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),Z5982,(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118),(R (R (R (R Z1125 u70 70) u82 82) u88 88) u118 118)⟩,⟨Z2189,(R (R Z6887 u70 70) u88 88),Z2189,Z2189⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7409 u88 88) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z530 15),Z5066,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1345,(R Z6222 u82 82),Z1345,Z1345⟩,⟨(R u108 (R u104 Z2498 104) 108),(R (R Z6990 u70 70) u118 118),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3436,Z7594,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5267 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6615 u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),Z7109,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3682,Z7740,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4254,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,(R (R Z5605 u32 32) u96 96),Z1005,Z1005⟩,⟨(R u104 Z2076 104),(R Z6805 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3057 127),(R (R Z7244 u82 82) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4904 u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1181,(R (R Z6035 u70 70) u82 82),Z1181,Z1181⟩,⟨Z2295,(R (R Z6905 u70 70) u82 82),Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R Z7501 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5116 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1394,Z6310,Z1394,Z1394⟩,⟨Z2541,(R Z7015 u70 70),Z2541,Z2541⟩,⟨Z3493,(R Z7639 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z765 15),(R Z5337 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6702 u118 118),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u63 Z2814 63),(R Z7135 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3716,(R Z7794 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z179,Z4296,Z179,Z179⟩,⟨Z1057,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1057,Z1057⟩,⟨Z2121,Z6829,Z2121,Z2121⟩,⟨(R u124 (R u108 Z3114 108) 124),(R Z7269 u82 82),(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4938 u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1248,(R (R Z6088 u70 70) u110 110),Z1248,Z1248⟩,⟨Z2352,(R Z6936 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3293 127),(R Z7523 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5183,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,(R Z6398 u88 88),Z1482,Z1482⟩,⟨(R u49 Z2597 49),(R Z7044 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3546,Z7666,Z3546,Z3546⟩⟩,⟨⟨Z887,Z5396,Z887,Z887⟩,⟨Z1817,(R Z6728 u70 70),Z1817,Z1817⟩,⟨Z2874,(R Z7172 u118 118),Z2874,Z2874⟩,⟨Z3765,(R Z7852 u118 118),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z965,(R Z5514 u90 90),Z965,Z965⟩,⟨Z1923,(R Z6751 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4744 u76 76),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1087,Z5863,Z1087,Z1087⟩,⟨(R Z2159 u44 44),(R Z6870 u110 110),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3177,Z7371,Z3177,Z3177⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5005 u32 32) u76 76) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1299,Z6166,Z1299,Z1299⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6969 u70 70) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,(R (R Z7566 u88 88) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z5231 u90 90),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1534,(R Z6563 u118 118),Z1534,Z1534⟩,⟨(R Z2672 u60 60),(R (R Z7093 u88 88) u118 118),(R Z2672 u60 60),(R Z2672 u60 60)⟩,⟨Z3642,(R Z7708 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3982,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,(R Z5568 u90 90),Z982,Z982⟩,⟨(R Z2002 u40 40),(R Z6791 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u124 Z3003 124),(R Z7226 u82 82),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4810,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1130,Z6007,Z1130,Z1130⟩,⟨(R u108 Z2217 108),(R Z6891 u70 70),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7451 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z5081,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1369,(R Z6238 u88 88),Z1369,Z1369⟩,⟨(R u49 Z2518 49),(R (R Z6997 u70 70) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z7604,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),Z5291,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6659 u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z7116 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3688,Z7756,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4269 u32 32) u96 96),Z141,Z141⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5656 u32 32) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6814 u110 110),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u124 Z3099 124),(R Z7248 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4911 u76 76) u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1188,(R Z6058 u70 70),Z1188,Z1188⟩,⟨Z2319,(R (R Z6909 u70 70) u82 82),Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R Z7506 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5141 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1408,Z6338,Z1408,Z1408⟩,⟨(R u49 Z2545 49),(R Z7026 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,Z7643,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z793 79),Z5351,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1770,(R Z6711 u118 118),Z1770,Z1770⟩,⟨(R u127 Z2837 127),(R Z7143 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,(R Z7812 u110 110),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4370 u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1065,(R (R Z5731 u32 32) u96 96),Z1065,Z1065⟩,⟨Z2131,(R Z6837 u118 118),Z2131,Z2131⟩,⟨(R u124 Z3119 124),(R Z7282 u82 82),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z455,(R Z4944 u76 76),Z455,Z455⟩,⟨Z1280,(R (R Z6095 u70 70) u118 118),Z1280,Z1280⟩,⟨(R u38 Z2356 38),(R Z6945 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3317,(R (R Z7529 u88 88) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z688,Z5193,Z688,Z688⟩,⟨Z1494,Z6426,Z1494,Z1494⟩,⟨(R u113 Z2621 113),(R Z7050 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,(R Z7682 u110 110),Z3572,Z3572⟩⟩,⟨⟨Z922,Z5412,Z922,Z922⟩,⟨Z1834,Z6732,Z1834,Z1834⟩,⟨(R Z2883 u40 40),(R Z7177 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R (R Z5432 u32 32) u96 96),Z940,Z940⟩,⟨Z1871,Z6737,Z1871,Z1871⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7186 u82 82) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4426 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1074,(R (R Z5737 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2141,(R Z6846 u118 118),Z2141,Z2141⟩,⟨(R u63 Z3140 63),(R Z7291 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z471,(R (R Z4952 u76 76) u90 90),Z471,Z471⟩,⟨Z1287,Z6106,Z1287,Z1287⟩,⟨Z2361,(R (R Z6950 u70 70) u88 88),Z2361,Z2361⟩,⟨Z3324,(R Z7538 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z693,Z5201,Z693,Z693⟩,⟨Z1500,Z6454,Z1500,Z1500⟩,⟨(R u113 Z2633 113),(R Z7068 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R Z7687 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z971,Z971⟩,⟨(R u38 Z1933 38),(R Z6756 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2984,(R (R Z7212 u82 82) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u38 Z267 38),Z4769,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1092,Z5960,Z1092,Z1092⟩,⟨Z2171,(R Z6880 u110 110),Z2171,Z2171⟩,⟨Z3198,(R (R Z7393 u110 110) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5011 u32 32) u76 76) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1304,(R Z6186 u82 82),Z1304,Z1304⟩,⟨Z2454,(R (R Z6978 u70 70) u110 110),Z2454,Z2454⟩,⟨Z3412,Z7575,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6579,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2686,Z7098,Z2686,Z2686⟩,⟨Z3652,(R Z7729 u110 110),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4066 u76 76) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z987,(R Z5583 u90 90),Z987,Z987⟩,⟨(R u104 Z2009 104),(R Z6796 u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3031 63),(R Z7232 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z349,(R (R (R Z4849 u32 32) u96 96) u100 100),Z349,Z349⟩,⟨Z1168,(R Z6022 u118 118),Z1168,Z1168⟩,⟨Z2230,(R Z6898 u70 70),Z2230,Z2230⟩,⟨(R u63 Z3237 63),Z7487,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z573,(R (R Z5091 u32 32) u96 96),Z573,Z573⟩,⟨Z1381,(R Z6278 u110 110),Z1381,Z1381⟩,⟨(R u113 Z2528 113),(R Z7006 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R (R Z7628 u110 110) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z755 79),(R Z5327 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6670,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),(R Z7126 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3706,(R Z7766 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z159,(R Z4276 u100 100),Z159,Z159⟩,⟨Z1023,(R (R Z5662 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2104,Z6819,Z2104,Z2104⟩,⟨(R u124 (R u108 Z3107 108) 124),(R Z7256 u82 82),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4925 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1198,(R Z6067 u70 70),Z1198,Z1198⟩,⟨(R Z2343 u110 110),(R (R Z6916 u70 70) u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3263 127),(R Z7512 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5147 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1469,(R Z6362 u88 88),Z1469,Z1469⟩,⟨(R u49 Z2550 49),(R Z7035 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3512,(R Z7650 u118 118),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5367 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,(R (R Z6717 u70 70) u88 88),Z1789,Z1789⟩,⟨(R u127 Z2849 127),(R Z7159 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3758,(R Z7837 u110 110),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,(R (R Z5457 u32 32) u96 96),Z950,Z950⟩,⟨(R u38 Z1880 38),(R Z6744 u110 110),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2932 49),(R Z7191 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4542 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1079,(R (R Z5743 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2145,(R Z6854 u118 118),Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R Z7317 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z480,(R (R Z4974 u76 76) u90 90),Z480,Z480⟩,⟨Z1292,Z6130,Z1292,Z1292⟩,⟨(R u38 Z2365 38),(R (R Z6956 u70 70) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3342,(R (R Z7555 u88 88) u118 118),Z3342,Z3342⟩⟩,⟨⟨Z697,(R (R Z5211 u32 32) u96 96),Z697,Z697⟩,⟨Z1508,Z6538,Z1508,Z1508⟩,⟨Z2645,(R Z7083 u88 88),Z2645,Z2645⟩,⟨Z3613,(R Z7693 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z975,(R (R (R Z5537 u32 32) u90 90) u96 96),Z975,Z975⟩,⟨(R u38 Z1943 38),(R Z6763 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2989 u60 60),(R Z7216 u82 82),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u15 Z308 15),Z4777,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1096,Z5970,Z1096,Z1096⟩,⟨(R u108 Z2178 108),(R (R Z6884 u70 70) u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3203,(R Z7398 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z518 15),(R Z5059 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1308,(R Z6210 u82 82),Z1308,Z1308⟩,⟨(R Z2478 u40 40),(R Z6982 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3432,Z7587,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5263 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6594 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z7106,Z2700,Z2700⟩,⟨Z3672,(R Z7737 u110 110),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4146 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R (R Z5601 u32 32) u96 96),Z995,Z995⟩,⟨(R u104 Z2064 104),(R (R Z6802 u88 88) u110 110),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7237 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z365,(R (R Z4856 u32 32) u96 96),Z365,Z365⟩,⟨(R Z1177 u88 88),(R Z6030 u70 70),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6902 u70 70) u82 82),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u127 Z3248 127),(R Z7491 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z586,(R Z5111 u90 90),Z586,Z586⟩,⟨Z1390,(R Z6294 u88 88),Z1390,Z1390⟩,⟨(R u113 Z2533 113),(R (R Z7012 u70 70) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R Z7632 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z760 15),(R Z5333 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1736,(R (R Z6695 u110 110) u118 118),Z1736,Z1736⟩,⟨Z2775,Z7131,Z2775,Z2775⟩,⟨Z3712,(R Z7791 u110 110),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z164,Z4288,Z164,Z164⟩,⟨Z1051,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1051,Z1051⟩,⟨Z2110,Z6826,Z2110,Z2110⟩,⟨(R u124 (R u108 Z3111 108) 124),(R (R Z7263 u82 82) u118 118),(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4933 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1208 u32 32),(R Z6079 u70 70),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2349,(R (R Z6930 u70 70) u118 118),Z2349,Z2349⟩,⟨(R u63 Z3272 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5174,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,(R (R Z6386 u88 88) u110 110),Z1479,Z1479⟩,⟨(R u113 Z2575 113),(R Z7041 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R Z7658 u118 118),Z3525,Z3525⟩⟩,⟨⟨Z875,(R (R Z5372 u32 32) u96 96),Z875,Z875⟩,⟨(R Z1813 u100 100),(R Z6722 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2859,(R Z7169 u110 110),Z2859,Z2859⟩,⟨Z3762,(R (R Z7849 u110 110) u118 118),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R Z5461 u32 32) u96 96),Z961,Z961⟩,⟨(R Z1919 u102 102),(R Z6748 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),(R (R Z7200 u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,(R Z4735 u76 76),Z249,Z249⟩,⟨Z1083,(R (R Z5751 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2155,Z6860,Z2155,Z2155⟩,⟨(R u127 Z3165 127),Z7359,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z485,(R (R (R Z4991 u32 32) u76 76) u96 96),Z485,Z485⟩,⟨Z1296,Z6158,Z1296,Z1296⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6960 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,(R (R Z7563 u88 88) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R (R Z5224 u32 32) u90 90) u96 96),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1518,(R Z6556 u110 110),Z1518,Z1518⟩,⟨(R Z2669 u60 60),(R Z7089 u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3637,(R Z7701 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,(R (R Z5544 u90 90) u100 100),Z979,Z979⟩,⟨Z1977,Z6776,Z1977,Z1977⟩,⟨(R u124 Z2994 124),(R (R Z7223 u82 82) u110 110),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4789 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5990,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R Z2211 u44 44),(R Z6888 u70 70),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3225 u118 118),(R Z7410 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5074 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1362,(R (R Z6226 u82 82) u118 118),Z1362,Z1362⟩,⟨(R u49 Z2509 49),(R Z6991 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,Z7596,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z746 79),(R Z5270 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6622 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),Z7112,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3683,(R Z7744 u110 110),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4256,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1006,(R (R Z5607 u32 32) u96 96),Z1006,Z1006⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6806,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u127 Z3061 127),(R Z7245 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4905 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1183,(R Z6042 u70 70),Z1183,Z1183⟩,⟨Z2300,(R (R Z6906 u70 70) u82 82),Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R Z7502 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5127 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1396,Z6314,Z1396,Z1396⟩,⟨(R u49 Z2542 49),(R (R Z7023 u70 70) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,Z7640,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z767 15),(R Z5339 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6703 u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 Z2815 63),Z7136,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3719,Z7795,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4310,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1058,(R (R Z5725 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2125,Z6830,Z2125,Z2125⟩,⟨(R u124 Z3115 124),(R (R Z7270 u82 82) u118 118),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4939 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1259,(R Z6090 u70 70),Z1259,Z1259⟩,⟨(R u38 Z2353 38),(R Z6937 u70 70),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7525 u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5184,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,Z6410,Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R Z7045 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3547,(R Z7674 u110 110),Z3547,Z3547⟩⟩,⟨⟨Z888,Z5407,Z888,Z888⟩,⟨Z1821,(R (R Z6729 u70 70) u118 118),Z1821,Z1821⟩,⟨Z2877,(R Z7173 u82 82),Z2877,Z2877⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3848,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z5517 u90 90),Z966,Z966⟩,⟨(R u38 Z1929 38),(R Z6752 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2956 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,(R Z4754 u90 90),Z261,Z261⟩,⟨Z1088,Z5870,Z1088,Z1088⟩,⟨(R Z2162 u44 44),(R Z6872 u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3194,(R Z7373 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5006 u32 32) u76 76) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1300,(R Z6170 u82 82),Z1300,Z1300⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6970 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3393,Z7567,Z3393,Z3393⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z5236 u32 32) u96 96),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1535,(R Z6564 u118 118),Z1535,Z1535⟩,⟨(R Z2673 u60 60),(R Z7094 u88 88),(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3644,(R Z7710 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3986,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z983,(R Z5569 u90 90),Z983,Z983⟩,⟨Z2003,Z6792,Z2003,Z2003⟩,⟨(R u124 Z3005 124),(R Z7227 u82 82),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1153,(R Z6014 u110 110),Z1153,Z1153⟩,⟨(R u108 Z2218 108),(R Z6892 u70 70),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z7459 u118 118),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z5083,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1370,Z6242,Z1370,Z1370⟩,⟨(R u49 Z2524 49),(R Z6998 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7608 u110 110),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z750 79),Z5302,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6662,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z7117,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,Z7758,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z149,(R (R Z4270 u32 32) u96 96),Z149,Z149⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5657 u32 32) u96 96),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6815,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u124 (R u108 Z3100 108) 124),(R Z7251 u82 82),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4917 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1189,(R Z6062 u70 70),Z1189,Z1189⟩,⟨Z2338,(R (R Z6911 u70 70) u82 82),Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R (R Z7508 u88 88) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5142 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u124 Z1429 124),(R Z6342 u118 118),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u49 Z2546 49),(R (R Z7031 u70 70) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3501,Z7644,Z3501,Z3501⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5352 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1771,(R Z6713 u70 70),Z1771,Z1771⟩,⟨(R u127 Z2840 127),Z7144,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3735,(R (R Z7813 u110 110) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4377 u32 32) u90 90) u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1069,(R (R Z5732 u32 32) u96 96),Z1069,Z1069⟩,⟨Z2133,Z6838,Z2133,Z2133⟩,⟨Z3124,(R (R Z7287 u82 82) u110 110),Z3124,Z3124⟩⟩,⟨⟨Z459,(R Z4945 u76 76),Z459,Z459⟩,⟨(R Z1282 u90 90),(R (R Z6096 u70 70) u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2357 38),(R (R Z6946 u70 70) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3318,(R Z7530 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z689,(R Z5194 u90 90),Z689,Z689⟩,⟨Z1495,(R Z6434 u110 110),Z1495,Z1495⟩,⟨(R u113 Z2622 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3574,(R (R Z7683 u110 110) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z927,Z5414,Z927,Z927⟩,⟨(R (R Z1839 u40 40) u44 44),Z6733,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2884 u40 40),(R Z7178 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32606 ok32606)
