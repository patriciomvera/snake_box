import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s28172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 9002893914660080746552) (lf 57349)) (node (lf 270359) (lf 6715389545532692463640) (lf 270359) (lf 270359)) (node (lf 68723839311917) (lf 117660227125306) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257831) (lf 1004413780866187334) (lf 15638257831) (lf 15638257831))) (node (node (lf 22541666230281) (lf 3342691) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 98966515908636) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 136354072559706) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323209296) (lf 8560117987306438590472) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1695887) (lf 13086851112) (lf 1695887) (lf 1695887)) (node (lf 32439284441139) (lf 102258876825640) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248672326) (lf 1044912086343999500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641238713) (lf 7231862348601457147924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13745439023113) (lf 810727101253877776) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 1080958476085723180) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 1004403883382341674) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 7453367401470543560740) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1204359) (lf 3342661) (lf 111056043720764) (lf 1204359)) (node (lf 999887088542466190) (lf 10201071640) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1663171) (lf 1135020364117164096) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 1044957722653294666) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 57728185999369) (lf 1134992876326354972) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 122608700391487) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 6789140486433576091660) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 13086851136) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 123151745384488) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1004413777510744084) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8560117993903508357140) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805780629) (lf 810727102059282448) (lf 10805780629) (lf 10805780629)) (node (lf 31339772715033) (lf 837768491032854580) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 122607492366386) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 828753594928267302) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 945863679390908484) (lf 4630683653)) (node (lf 15100813457) (lf 123155503644696) (lf 15100813457) (lf 15100813457)) (node (lf 12027736550504384708614) (lf 1080977167783411788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 1099000919389798492) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009381) (lf 9298140883638609985564) (lf 4094009381) (lf 4094009381)) (node (lf 62127843434573) (lf 891787499385962504) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028021) (lf 765688906493804556) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004497941) (lf 1080977173353726030) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 1117015860944044072) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191345281055680184474) (lf 122606552842276) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 9003056024455457079316) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698127515) (lf 1008885487811264528) (lf 14698127515) (lf 14698127515)) (node (lf 136901614280857) (lf 1080962874132234292) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990891) (lf 122607895183416) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 828755793951522858) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 1080949679992406044) (lf 99517413499013) (lf 99517413499013)) (node (lf 15637979273) (lf 123159127523406) (lf 15637979273) (lf 15637979273)) (node (lf 7584211023) (lf 6789140484234552836104) (lf 7584211023) (lf 7584211023))) (node (node (lf 774698310208405636) (lf 1080943082922598416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15973269646) (lf 819754091852234792) (lf 15973269646) (lf 15973269646)) (node (lf 50033618214931) (lf 801717705861644300) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 945832893065166860) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 1117015865977405536) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 828761849185206420) (lf 837764092986343468) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12839366271999406604316) (lf 1098968476817285156) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2023663) (lf 801730898994544676) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 8855446040869469945872) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 137451504287914) (lf 1116992771199598646) (lf 137451504287914) (lf 137451504287914)) (node (lf 15638241445) (lf 134148203995196) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 9002893911361545863218) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548869) (lf 3375425) (lf 1098979471933440056) (lf 548869)) (node (lf 778263) (lf 9150359763266782461976) (lf 778263) (lf 778263)) (node (lf 68723570745373) (lf 8043744288718243676218) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781927) (lf 990900776048754758) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740061028098951421958) (lf 3309929) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 31338833174537) (lf 100066027552796) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 136355548954736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 1044909887320457224) (lf 1990771) (lf 1990771))) (node (node (lf 1140957193) (lf 123158389325864) (lf 1140957193) (lf 1140957193)) (node (lf 100617462112403) (lf 1116994970222805032) (lf 100617462112403) (lf 100617462112403)) (node (lf 16577650887) (lf 738671709124853780) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 9002749779680795328532) (lf 17249018041) (lf 17249018041))) (node (node (lf 31337759285257) (lf 79169937801232) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107986675685277862) (lf 8265069181109560524844) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827023) (lf 882798991828877354) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 9002893903664964468772) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3293511) (lf 120952453726268) (lf 1597579)) (node (lf 4362346525) (lf 1116976278525181976) (lf 4362346525) (lf 4362346525)) (node (lf 1459208065340948484) (lf 16107044928) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1925227) (lf 122610311200848) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 981870486714155036) (lf 12550774955) (lf 12550774955)) (node (lf 61028197556295) (lf 127558314950719) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 7453223273088327909388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 123158389325888) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864371) (lf 13825065000) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626206978123) (lf 990873288258060308) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 909808493555843092) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349897) (lf 9297969740255699828752) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953542169) (lf 9150422829054728552500) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 1004413779524010034) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 91264834306086) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 909835981749305414) (lf 11074084997)) (node (lf 417827) (lf 8043744270026546003992) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 15033172044) (lf 15503909063) (lf 15503909063)) (node (lf 16980467885) (lf 6051162634893771505672) (lf 16980467885) (lf 16980467885))) (node (node (lf 81000833945388945089052676) (lf 878287698908119056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068316684945203691532) (lf 819749693805658152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62127843434513) (lf 1004418174752014344) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298276040563618513076) (lf 801717703512834060) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182836931263069331460) (lf 14630469667) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64324987297813) (lf 1135043453861691432) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 1004411579561197604) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 7453232293481722200100) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 8043708236831480463376) (lf 14698111115) (lf 14698111115)) (node (lf 1116994424628740248) (lf 9150512901047276126260) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990819) (lf 1099000916973879352) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 93463857561642) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 1026919682161262724) (lf 6862963500321660567580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829174317131) (lf 8043744299713359953998) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194319) (lf 8117306057544056471560) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 1171471) (lf 1171471)) (node (lf 7583670313) (lf 12080021544) (lf 7583670313) (lf 7583670313)) (node (lf 12470512453668770955282) (lf 122604942229516) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9150697582724241866934) (lf 7453367388276404027404) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 684626312492679184) (lf 5838659603) (lf 5838659603)) (node (lf 1098979476296204436) (lf 9297996777246626889772) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139103053766813) (lf 1004403883113906214) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 7231952429390097743908) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 85772107743256) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 8043744286519220420662) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 909834883244310596) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 9003056040948131495986) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 891820483057057852) (lf 286739)) (node (lf 1319055) (lf 98966247473176) (lf 1319055) (lf 1319055)) (node (lf 4362575929) (lf 622656) (lf 4362575929) (lf 4362575929)) (node (lf 62129454243881) (lf 1098987168514957382) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731907717) (lf 3441009) (lf 9731907717) (lf 9731907717)) (node (lf 2751766537) (lf 8264979100320919928860) (lf 2751766537) (lf 2751766537)) (node (lf 51132458688581) (lf 9298140915524447191126) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255332435) (lf 1044909887320621064) (lf 8255332435) (lf 8255332435))) (node (node (lf 79724190736521) (lf 981891932693938220) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602810945683) (lf 524328) (lf 133602810945683) (lf 133602810945683)) (node (lf 2040023) (lf 1004400583371014164) (lf 2040023) (lf 2040023)) (node (lf 8389615707) (lf 801722101559345172) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428900450345598984) (lf 1080943082922639376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 136350985551916) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695248) (lf 1004413778987139114) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3195139) (lf 8560199067492894195748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3244363) (lf 1098993765584617532) (lf 872488965)) (node (lf 6509830169) (lf 1008889885857775640) (lf 6509830169) (lf 6509830169)) (node (lf 125357547602052) (lf 1008923970718318656) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 1004423677276291154) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 7896134290838605381660) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717255) (lf 738665112055087112) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 9002749775282748817420) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 622627) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 14630469672) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961242) (lf 1098959680724262932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558109) (lf 1098959680723976212) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6789122479188201341064) (lf 79169937997840) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279119897) (lf 1080962874132135988) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 1044957721042681906) (lf 1925349) (lf 1925349)) (node (lf 3260685) (lf 8560172046994641551398) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 1098989367538090058) (lf 13221601413)) (node (lf 1466531) (lf 8855446045267516456984) (lf 1466531) (lf 1466531)) (node (lf 1630405) (lf 1008923970718318668) (lf 1630405) (lf 1630405)) (node (lf 16980418733) (lf 7231754255613330292744) (lf 16980418733) (lf 16980418733))) (node (node (lf 95117487743115) (lf 89619861864464) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611185293) (lf 927836086473162792) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192721) (lf 1098953083654496264) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135043461982748852) (lf 828739302619283468) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025331) (lf 8264952087519248678956) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605901) (lf 90166329475108) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457138689183988937637950) (lf 765702100633337892) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025429) (lf 119856431841296) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064487979) (lf 8855401024664405458996) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 111057050353724) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 828760191998033970) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 94568469331996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081278475) (lf 9298167932724164952142) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 747672310303211528) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 1116999920173121560) (lf 9731956875) (lf 9731956875)) (node (lf 4362412049) (lf 1116991671687872552) (lf 4362412049) (lf 4362412049)) (node (lf 133605361344659) (lf 1004411577950584844) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077753) (lf 909804095912099852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 702640709391581200) (lf 12282175639) (lf 12282175639)) (node (lf 65424633258023) (lf 963864884029161516) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 1004413778718703654) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067521) (lf 882795691481989156) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506840682637) (lf 819738698689347608) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504349) (lf 12482773050) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 1004418178778546244) (lf 7449944167) (lf 7449944167)) (node (lf 3227955) (lf 945857082320977976) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 990899676335603772) (lf 1204357)) (node (lf 1826971) (lf 9150404799263056248856) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 138546787221568) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 1004418179181199434) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 57727112224777) (lf 927827290380304412) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 122604673818632) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846332147) (lf 7231790286609372577804) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724123619464) (lf 13087719478) (lf 79724123619464) (lf 79724123619464)) (node (lf 8929061901273753084066) (lf 138546787123240) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843353) (lf 1004410478975811604) (lf 1843353) (lf 1843353)) (node (lf 16980599027) (lf 9002812830075578630164) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715094462601) (lf 774698305845559312) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279136309) (lf 9298167914032467279916) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248821469) (lf 1044957720505810986) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 1098968476817162276) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 891820483728162884) (lf 1409392645)) (node (lf 10805813401) (lf 8265069170114444247064) (lf 10805813401) (lf 10805813401)) (node (lf 56630687883271) (lf 1135039055815114816) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925323) (lf 1099000918718709842) (lf 1925323) (lf 1925323))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 3020251173) (lf 131951865233436) (lf 3020251173) (lf 3020251173)) (node (lf 1071978770998050958) (lf 1004403881100640264) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250566708) (lf 747674509326467084) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161436819) (lf 13825064995) (lf 14161436819) (lf 14161436819)) (node (lf 33538930286613) (lf 16912449576) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 1004400584444756004) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599029) (lf 945837291111841812) (lf 16980599029) (lf 16980599029))) (node (node (lf 6107389979) (lf 1134986279256588304) (lf 6107389979) (lf 6107389979)) (node (lf 66524279021593) (lf 12080218164) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925351) (lf 882806688410271800) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 990883183661285414) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414894044227608610) (lf 85766202261532) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630345) (lf 1117015860944044108) (lf 1630345) (lf 1630345)) (node (lf 138554573144236) (lf 666607515668217864) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 95118293082253) (lf 981874338628845584) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040386703) (lf 1008900880973791272) (lf 16040386703) (lf 16040386703)) (node (lf 12396716473473078771728) (lf 738667311078342668) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130803) (lf 882782497342455820) (lf 16712130803) (lf 16712130803))) (node (node (lf 6641530511650192507012) (lf 1135024766928781398) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 100067101294636) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332555702301) (lf 990882084351082532) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105567) (lf 765702101975515172) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 138548129792016) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 9150666023434607001652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 122609640030268) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 97861904072754) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981061849222) (lf 9297933718055750565916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233316286277107722) (lf 131955757547606) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211049) (lf 828737102253850632) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171595) (lf 1080971123422527516) (lf 1171595) (lf 1171595)) (node (lf 1369129474045837328) (lf 963870381587218472) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1089990970752647314) (lf 945832893937762316) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130793) (lf 8560280119092047478796) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642887) (lf 85771570872336) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957927) (lf 1135001672419377196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1044957720237375526) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 945846087204700196) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084564) (lf 1008889885857480728) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570860061) (lf 1080966172667117626) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 1044957722250641476) (lf 6912794663) (lf 6912794663)) (node (lf 3506485) (lf 7453367412465659838520) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 909828285167910968) (lf 90117)) (node (lf 270351) (lf 774702703086764056) (lf 270351) (lf 270351)) (node (lf 68723839311901) (lf 123157785346106) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 122608834707526) (lf 16040911047) (lf 16040911047))) (node (node (lf 9739988966106397196292) (lf 3178857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3825541159) (lf 8855247889082935050268) (lf 3825541159) (lf 3825541159)) (node (lf 981897982089117834) (lf 131956428636256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194345) (lf 882780298319200264) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 327715) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 102259682132008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 1044957718492545036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114361) (lf 738671708118220820) (lf 16712114361) (lf 16712114361))) (node (node (lf 31337759301653) (lf 819734300642836496) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 1116987273641558060) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 93462716710954) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 882795692287361060) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597575) (lf 3162439) (lf 990902974870536252) (lf 1597575)) (node (lf 1318945) (lf 981868287690801176) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 14362001472) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 1098989367538212938) (lf 16712016103) (lf 16712016103))) (node (node (lf 5033287691) (lf 3375481) (lf 5033287691) (lf 5033287691)) (node (lf 1400875) (lf 927827290380402716) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 122608834625599) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 738667308729532428) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 113262784528448) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286643) (lf 131948912148520) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 122605479264276) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 9002839851673342902292) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094446217) (lf 810727102864588816) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279136297) (lf 837768491838160948) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 1004410480989077554) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 7231952430489609371686) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 990899676335702084) (lf 4630814725)) (node (lf 303139) (lf 131951596797976) (lf 303139) (lf 303139)) (node (lf 14430101703) (lf 1117005965339246668) (lf 14430101703) (lf 14430101703)) (node (lf 15772246187) (lf 1099005860212703327) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217707533) (lf 3506559) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020201997) (lf 8855446047466539712540) (lf 3020201997) (lf 3020201997)) (node (lf 44535523155985) (lf 1004411577682149384) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641205941) (lf 7231889365801174908940) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10182728842672787832836) (lf 1135020368882270286) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661720085) (lf 1135030259721961512) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 882795693293994020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549853) (lf 6789149506826970382372) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550627475) (lf 1080943082922934288) (lf 12550627475) (lf 12550627475)) (node (lf 101717040857240) (lf 1116991671688069172) (lf 101717040857240) (lf 101717040857240)) (node (lf 1925315) (lf 1004418177973239864) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 882798990016872490) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 4764803079) (lf 4764803079)) (node (lf 810742502000967812) (lf 1116978477548240924) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1908873) (lf 131955220676686) (lf 1908873) (lf 1908873)) (node (lf 7449960527) (lf 738665109706276872) (lf 7449960527) (lf 7449960527))) (node (node (lf 774704907479523466) (lf 1080953530431176720) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130853293572238) (lf 837768490630152232) (lf 130853293572238) (lf 130853293572238)) (node (lf 12470512453668972421186) (lf 1004400582834143244) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 990868890009960460) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733705035423876) (lf 1117024662070427760) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1098979476296319140) (lf 102266124582956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492372788972978204) (lf 1099000915631702052) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2023647) (lf 8560090981101837107236) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 9298167898639304491024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 137451504287898) (lf 1116992771199696950) (lf 137451504287898) (lf 137451504287898)) (node (lf 2007269) (lf 134155384815676) (lf 2007269) (lf 2007269)) (node (lf 3162411) (lf 909824986633027634) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 90119) (lf 3408193) (lf 8560280143281303289912) (lf 90119)) (node (lf 86441664369572614215221262) (lf 9297933715856727310360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 532543) (lf 8265105217603160948794) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 1004423676470984774) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740061028098951421956) (lf 3342697) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57728185999399) (lf 837755296893321244) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388921925) (lf 138554572243056) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255348851) (lf 882780299124572168) (lf 8255348851) (lf 8255348851))) (node (node (lf 44531361882121) (lf 131952334995496) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945179827) (lf 1135009369000722472) (lf 133602945179827) (lf 133602945179827)) (node (lf 14430036119) (lf 1004392886789505044) (lf 14430036119) (lf 14430036119)) (node (lf 16712016057) (lf 6789149498030877360148) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330320810210796666888) (lf 927820693310341136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1107986675685277846) (lf 8855364991469339918380) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1843297) (lf 1004410480452206634) (lf 1843297) (lf 1843297)) (node (lf 1157563659344281824) (lf 891802891542118436) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1597587) (lf 3342663) (lf 127550328799292) (lf 1597587)) (node (lf 6509830173) (lf 927825091357147160) (lf 6509830173) (lf 6509830173)) (node (lf 11953940561512599404548) (lf 16643981376) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960523) (lf 127558314950736) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 1080949679992700956) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 630578720997998600) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 738667310071709708) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 131952334995520) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834789) (lf 1008919572671741992) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398212635) (lf 1004423673115541524) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 81369229656084) (lf 2072701) (lf 2072701))) (node (node (lf 10805780617) (lf 837748699823554576) (lf 10805780617) (lf 10805780617)) (node (lf 66524816023605) (lf 9297996781644673400884) (lf 66524816023605) (lf 66524816023605)) (node (lf 876579) (lf 122607492530226) (lf 876579) (lf 876579)) (node (lf 3178765) (lf 1044926379994873894) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 945866977925791818) (lf 13221568645)) (node (lf 1351843) (lf 8265123213309972791320) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 16107044940) (lf 14430036103) (lf 14430036103)) (node (lf 16980517093) (lf 6124949611188743929864) (lf 16980517093) (lf 16980517093))) (node (node (lf 81000834017446539126980612) (lf 774708755769425936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 837764092583575592) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 1004423672310235144) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135043461982863540) (lf 828739301277106188) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86321931657363) (lf 14631329882) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 6862999537914772619308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332555817037) (lf 909817291058266148) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007727) (lf 747687703466000420) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 8265069165716397735952) (lf 14698373275) (lf 14698373275)) (node (lf 136351858475160) (lf 123157382692916) (lf 136351858475160) (lf 136351858475160)) (node (lf 1597603) (lf 107758515421244) (lf 1597603) (lf 1597603)) (node (lf 3408159) (lf 990885382684377130) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 774704902110019612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43435877294091) (lf 8265105228598277226574) (lf 43435877294091) (lf 43435877294091)) (node (lf 1974511) (lf 8560027915313891016712) (lf 1974511) (lf 1974511))) (node (node (lf 5301739535) (lf 107212584583192) (lf 5301739535) (lf 5301739535)) (node (lf 4362444817) (lf 963869282075574312) (lf 4362444817) (lf 4362444817)) (node (lf 102158438020456222074355730) (lf 882782499154460684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 882782498147827724) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 7600743184681767469072) (lf 5838921751) (lf 5838921751)) (node (lf 1499191) (lf 94563100786732) (lf 1499191) (lf 1499191)) (node (lf 139103322218653) (lf 122606687060006) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 828752496758816804) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230797) (lf 8264843990133075312664) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 8265123229802647207990) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547813) (lf 1004413780731969604) (lf 16443547813) (lf 16443547813)) (node (lf 3326257) (lf 882806686598266936) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 909834881834975292) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 9150395792063801491480) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 123151745384512) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500754985) (lf 1099000917913403462) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (node (lf 7046766629) (lf 8855274910680699322396) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 9298167937122211463254) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332403) (lf 8560280116893024223240) (lf 8255332403) (lf 8255332403))) (node (node (lf 88520417976457) (lf 1008900885470511148) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619585683) (lf 123151745286184) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761433) (lf 1004403881905946644) (lf 1761433) (lf 1761433)) (node (lf 8389615675) (lf 7231925398996240449556) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345582600) (lf 1116971880478474256) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953558581) (lf 8265105209906579554348) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695200) (lf 990885382885965866) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 945846087204864036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 1044956066809086012) (lf 1409359877)) (node (lf 4362346513) (lf 1080947480969445400) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 1080987063388209216) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575352874) (lf 1044950569250971730) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 117658213859356) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 1004392885984198664) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389300) (lf 6789149493632830849036) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 1597516) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 15033172008) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357895706) (lf 1099000914557960212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 882786896194338836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 9664200720) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 1116991671687970868) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 1098976173398679602) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 891803991053746214) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 1098999263142838352) (lf 11074183301)) (node (lf 1351717) (lf 810733698323644444) (lf 1351717) (lf 1351717)) (node (lf 15637995717) (lf 1008926169741606988) (lf 15637995717) (lf 15637995717)) (node (lf 138554573144292) (lf 8117197971152999383048) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 95118293049483) (lf 89619861962768) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119165653132) (lf 11543085096) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396716473473078771788) (lf 1099000913752653832) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147479) (lf 8117396131735627300876) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 9150395803058917769260) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398229021) (lf 122606553006116) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 7231889378995314442276) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069845) (lf 123154966773776) (lf 51129237069845) (lf 51129237069845)) (node (lf 32439015923739) (lf 8855419039062914973748) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 122609103093820) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 828760193340211250) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 12282290311) (lf 8264916049926136627228) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233317385855918146) (lf 9150666037728258162766) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1958119) (lf 8117315064743311228936) (lf 1958119) (lf 1958119))) (node (node (lf 9731956871) (lf 85764591607836) (lf 9731956871) (lf 9731956871)) (node (lf 7583834153) (lf 100059853537320) (lf 7583834153) (lf 7583834153)) (node (lf 1089990970954113218) (lf 909804096918732812) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515448) (lf 8117477196528920117260) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159251) (lf 6641530507245635469328) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 1008900880973955116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1135030266232520860) (lf 122606687223846) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 891802890870947876) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 83567179005976) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860085) (lf 1008908577555349562) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 990899676537126980) (lf 7986815079) (lf 7986815079)) (node (lf 3277107) (lf 990893079265771576) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1044942872669356092) (lf 1335429)) (node (lf 1237135) (lf 102264782405656) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 13825065024) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 990902975072010314) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1812045835) (lf 3195253) (lf 1812045835) (lf 1812045835)) (node (lf 3825541129) (lf 10469507100) (lf 3825541129) (lf 3825541129)) (node (lf 51132727140365) (lf 122605479125012) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662547) (lf 6125057699778824273932) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170764) (lf 1135014320695902262) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929043885775664726162) (lf 113254932774952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950489) (lf 891794096455729172) (lf 16711950489) (lf 16711950489)) (node (lf 16980599019) (lf 828743699323617300) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893321) (lf 94567664025616) (lf 10268893321) (lf 10268893321)) (node (lf 35737953558569) (lf 9298276000423524368428) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304993) (lf 1098971775352168490) (lf 15101304993) (lf 15101304993)) (node (lf 3318163) (lf 8560280132286187012132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 909834882237677636) (lf 2483134469)) (node (lf 10805813393) (lf 8855364980474223640600) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504854511682) (lf 13825065036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925291) (lf 1044956066809110620) (lf 1925291) (lf 1925291))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094009387) (lf 136349911810076) (lf 4094009387) (lf 4094009387)) (node (lf 1071978770998018190) (lf 122604673794056) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028083) (lf 8560036924712169029644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524332597) (lf 1080981565829988392) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139035) (lf 1004403882979688484) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599005) (lf 1044916484390387732) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361555) (lf 927820693310636048) (lf 10537361555) (lf 10537361555)) (node (lf 101717107974297) (lf 963869282075770932) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990887) (lf 1004410481391730744) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 1044926379995037734) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 85767007567900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15637995657) (lf 1117024657037197388) (lf 15637995657) (lf 15637995657)) (node (lf 138554170441900) (lf 8117233999950018412552) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 95118293049477) (lf 981891930814890000) (lf 95118293049477) (lf 95118293049477)) (node (lf 11409866894) (lf 1080958476085461032) (lf 11409866894) (lf 11409866894)) (node (lf 12396716473473078755344) (lf 1004392886252634124) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16712130791) (lf 891789696731414540) (lf 16712130791) (lf 16712130791))) (node (node (lf 702645114753925252) (lf 1080983770423492698) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702591025317) (lf 8264961094718503436332) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057693) (lf 1004423674189283364) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 6789203550022498926628) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 8265123208911926280208) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 9298276004821570879540) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 120952655151164) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 1098976173398392882) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (node (lf 2751782949) (lf 6862999529118679597084) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 136353804124246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8657969257) (lf 7231952413996934955016) (lf 8657969257) (lf 8657969257))) (node (node (lf 13892706443) (lf 107214866432040) (lf 13892706443) (lf 13892706443)) (node (lf 1369155862324903952) (lf 1008906378532012072) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 8929206034056095482002) (lf 1004418175020449804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130745) (lf 6567779561946705330196) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429905047) (lf 8855139796094808195088) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957911) (lf 11543347244) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 1098969576328912934) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 990882084149493796) (lf 8657969217) (lf 8657969217))) (node (node (lf 990879889489084556) (lf 1080947480969150488) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977629) (lf 1116994970222952506) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 1098986069003329604) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 882806687403638840) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 990893079265935416) (lf 155653)) (node (lf 778273) (lf 94568200896536) (lf 778273) (lf 778273)) (node (lf 33538661785629) (lf 136351925076026) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911015) (lf 945864779774967878) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740061023700435124228) (lf 3211625) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782921) (lf 9150395794262824747036) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576127045770) (lf 136354475212896) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952553) (lf 74772159889416) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973577) (lf 1597480) (lf 1140973577) (lf 1140973577)) (node (lf 92487031319405306755432466) (lf 927843783054671912) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 1098955282677751820) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018089) (lf 8117306064141126238228) (lf 17249018089) (lf 17249018089))) (node (node (lf 18143619751945) (lf 837748699420753936) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968418983) (lf 1135001672419475500) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 93464864194602) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 8117450188125295378468) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204363) (lf 3211591) (lf 1044946171204288572) (lf 1204363)) (node (lf 2214830105) (lf 1008889885857677336) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 14630469696) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 1099000918181838922) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (node (lf 10994736873683535806474) (lf 10469605404) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806791) (lf 122609103093823) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846315699) (lf 7231862344203410636812) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 1597504) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 136347495530536) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978131) (lf 945837291984273428) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250203) (lf 882786895388966932) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876937) (lf 98965710602256) (lf 10268876937) (lf 10268876937)) (node (lf 66524279136281) (lf 102266661453876) (lf 66524279136281) (lf 66524279136281)) (node (lf 843843) (lf 1004411580500721714) (lf 843843) (lf 843843)) (node (lf 3260681) (lf 828753596270444582) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 1044942872669454404) (lf 9463472261)) (node (lf 319523) (lf 136349643374616) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 14362001484) (lf 15503843527) (lf 15503843527)) (node (lf 16980517099) (lf 1099005867393450088) (lf 16980517099) (lf 16980517099))) (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009357) (lf 9298167905236374257692) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192783) (lf 1004413776705437704) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664461493) (lf 8117333081340843999244) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182836929063844724740) (lf 14362632278) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524299813) (lf 1117024657037197352) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029609626) (lf 1004410480049553444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 747687702123823140) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 1134986279256686608) (lf 14698111123) (lf 14698111123)) (node (lf 136351858475188) (lf 113261777895476) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 1004423675531460664) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 891806189405831210) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682631049378) (lf 1134992876326158364) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127556637982856) (lf 136353267253326) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175194347) (lf 7231862342004387381256) (lf 16175194347) (lf 16175194347))) (node (node (lf 774704907278172292) (lf 1080943082922860560) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362444841) (lf 98960341893160) (lf 4362444841) (lf 4362444841)) (node (lf 12470404365078690807826) (lf 1004403881369075724) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781943) (lf 1044912086343712780) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 1135039060579942512) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319124) (lf 8264979109117012951084) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218715) (lf 1004396186532397094) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 9002812838871671652388) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 6346382606463792283672) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 137451504222362) (lf 113261912113206) (lf 137451504222362) (lf 137451504222362)) (node (lf 1876165) (lf 891820484734795844) (lf 1876165) (lf 1876165)) (node (lf 3244331) (lf 945853783786258482) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 9003002001051137835064) (lf 155655)) (node (lf 1319067) (lf 810731500105793560) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 9298167921729048674362) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 1044943972181205062) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731907719) (lf 3441003) (lf 9731907719) (lf 9731907719)) (node (lf 57727112241161) (lf 837755297698627612) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140427) (lf 8265123247394833252438) (lf 51132727140427) (lf 51132727140427)) (node (lf 7852679251) (lf 8117450172732132589576) (lf 7852679251) (lf 7852679251))) (node (node (lf 5435957261) (lf 136352529055784) (lf 5435957261) (lf 5435957261)) (node (lf 102816485367955) (lf 5100797992) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 1004393986301149204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 765693304540315668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598996) (lf 9664004112) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1107986675685179542) (lf 9298086849239174463532) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 70925010313297) (lf 1004411579963850794) (lf 70925010313297) (lf 70925010313297)) (node (lf 3162371) (lf 909817290051633188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 134148203872316) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 10201169944) (lf 2214797329) (lf 2214797329)) (node (lf 1459221259480481796) (lf 16912449600) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960491) (lf 134155384815696) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 1116978477548535836) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929432590) (lf 1004379691844468744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867109) (lf 7748371178268217606156) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013707411) (lf 131954482479168) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 1080977167783411752) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033349713947) (lf 1044916484390510612) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084829) (lf 990873288056471572) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416458905) (lf 102264245534736) (lf 12416458905) (lf 12416458905)) (node (lf 31339638497305) (lf 98961147297844) (lf 31339638497305) (lf 31339638497305)) (node (lf 106994141370981130044981282) (lf 1004418177570586674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 7453367402570055188518) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 990902974870585418) (lf 10000375941)) (node (lf 1368227) (lf 9150566928849641881624) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 16643981388) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175112365) (lf 6789032397843495747592) (lf 16175112365) (lf 16175112365))) (node (node (lf 81000834017453136196747268) (lf 819744752043212816) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611234469) (lf 94562295316520) (lf 11611234469) (lf 11611234469)) (node (lf 53331750395921) (lf 1044909887320743944) (lf 53331750395921) (lf 53331750395921)) (node (lf 1117027414004498612) (lf 7231952416195958210572) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 99516071190675) (lf 15033172003) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 810742495222071340) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057755) (lf 1004413778584485924) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 8117315080136474017828) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 8855364976076177129488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136351858458776) (lf 131953475846196) (lf 136351858458776) (lf 136351858458776)) (node (lf 8929278100447367282850) (lf 122608700391484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 1044928579018129450) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 774704902915325980) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 8265123242996786741326) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 6789149491433807593480) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 107212584779800) (lf 5301723147) (lf 5301723147)) (node (lf 7583834157) (lf 1008905279020367912) (lf 7583834157) (lf 7583834157)) (node (lf 133605361377491) (lf 1004410478438940684) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393833) (lf 8117450174931155845132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893331) (lf 83572547584016) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796967) (lf 927836086473326636) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295962) (lf 1004410480183771174) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067569) (lf 8560118002699601379364) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 774702701744554008) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 102259682181178) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369543845) (lf 122608700489796) (lf 15369543845) (lf 15369543845)) (node (lf 3162419) (lf 909828284765143096) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 107757508788284) (lf 1106053)) (node (lf 1269911) (lf 819738699360550936) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 131948912148544) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 122609103142986) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 31338833158153) (lf 9297996768450533867548) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458688525) (lf 9150593986731289870426) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 6272559594774731063308) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 1008913530458210348) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945163411) (lf 131948912050216) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711868569) (lf 122605479100436) (lf 16711868569) (lf 16711868569)) (node (lf 8255266907) (lf 801722102901522452) (lf 8255266907) (lf 8255266907))) (node (node (lf 84122774184073) (lf 1134986279256391696) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813353) (lf 8855446056262632734764) (lf 31339772813353) (lf 31339772813353)) (node (lf 106390194929471084095471648) (lf 1004423674591936554) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 990882084149657636) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 1098999263142838332) (lf 2483101701)) (node (lf 6509830161) (lf 1116976278525280280) (lf 6509830161) (lf 6509830161)) (node (lf 56630687948871) (lf 1135030259721961536) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958123) (lf 1044957723190165586) (lf 1958123) (lf 1958123))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 119857237147676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717199) (lf 1004393985495842824) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724918087124272316468) (lf 747674507984289804) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013756563) (lf 119859854393420) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 16107044904) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 1004393987374891044) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 9002893894868871446548) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3959660571) (lf 1080943082922835984) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023593) (lf 1135006070465888308) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876163) (lf 1099000916571226162) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 909818389563260966) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 1099005860212703312) (lf 13221666949)) (node (lf 29140078370853) (lf 819740897712603164) (lf 29140078370853) (lf 29140078370853)) (node (lf 13356277897) (lf 1135026961187029068) (lf 13356277897) (lf 13356277897)) (node (lf 1135039063198040236) (lf 8559919828922833928200) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 86321394720901) (lf 86321394720901)) (node (lf 11476983951) (lf 963864884028997672) (lf 11476983951) (lf 11476983951)) (node (lf 12396644407632502292496) (lf 666609717040283660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 8560117989505461846028) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 16644595832) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 9297969755648862617644) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725718605853) (lf 945846088077295652) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 7305676355290286866468) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069837) (lf 131951059927056) (lf 51129237069837) (lf 51129237069837)) (node (lf 67623924949035) (lf 8855446060660679245876) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 14965932092) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 8117396152626348228658) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 15503646887) (lf 8855211860285916020764) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 119861129461846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958095) (lf 8560036922513145774088) (lf 1958095) (lf 1958095))) (node (node (lf 1187983) (lf 107212853018652) (lf 1187983) (lf 1187983)) (node (lf 7583637521) (lf 100060658843688) (lf 7583637521) (lf 7583637521)) (node (lf 981902380672499858) (lf 1004413776973873164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259417144) (lf 990868890010124300) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 6862891436130552741904) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 1080958476085624876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 1004418176765280294) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 909817289648865316) (lf 8658034785) (lf 8658034785))) (node (node (lf 720662262378037388) (lf 83567984312344) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 33539064438813) (lf 1080966172667019322) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274567) (lf 1004423676336767044) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 1044936275599523896) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1098986069003108412) (lf 1597573)) (node (lf 1826967) (lf 8043618169236979400728) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 1008919572671742016) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044840) (lf 1004423676739420234) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 7046897705) (lf 1008892084880932892) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 122606552866852) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662515) (lf 6272631652368769122316) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170760) (lf 13087752250) (lf 87970662170760) (lf 87970662170760)) (node (lf 8929061900174174208146) (lf 622632) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2039961) (lf 1004411578487455764) (lf 2039961) (lf 2039961)) (node (lf 16980599003) (lf 828743700665794580) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416393367) (lf 8855211853688846254096) (lf 12416393367) (lf 12416393367)) (node (lf 35737953558553) (lf 819754092523339828) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564941984) (lf 1099000916034355242) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 9003001990056021557284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 7748542345840383574084) (lf 4630618117)) (node (lf 15100813469) (lf 117657945423896) (lf 15100813469) (lf 15100813469)) (node (lf 12027664488512300269574) (lf 981897974504865868) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 1044957723861254236) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 138548935098396) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092016033906830) (lf 882780300131205128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 6567806579146423091212) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1220629) (lf 1008919577168183374) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1008926169741606952) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 90164181827620) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050869) (lf 1098959680724140052) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361547) (lf 9664299024) (lf 10537361547) (lf 10537361547)) (node (lf 136901614297269) (lf 981883680853688372) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892547) (lf 1004411580903374904) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 8560280133385698639910) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 10469310492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1908933) (lf 117661569302606) (lf 1908933) (lf 1908933)) (node (lf 138554573095084) (lf 6125057697579801018376) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 6346382602072256233604) (lf 1008895936393117712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15973302438) (lf 1116987273641295912) (lf 15973302438) (lf 15973302438)) (node (lf 1728595) (lf 1004393985764278284) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 909804095509331980) (lf 16712130743) (lf 16712130743))) (node (node (lf 810733705035423890) (lf 1080987066810892384) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702591025301) (lf 9150404810258172526636) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718491165) (lf 1044925280483532836) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 801730897652367396) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 8855419019271705673744) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260044443) (lf 100060658925622) (lf 138001260044443) (lf 138001260044443)) (node (lf 1908965) (lf 122610311200828) (lf 1908965) (lf 1908965)) (node (lf 3326245) (lf 7453367409167124955186) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 810733699129049116) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 138552827412566) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584161873) (lf 828737103596027912) (lf 7584161873) (lf 7584161873))) (node (node (lf 1171591) (lf 10939269160) (lf 1171591) (lf 1171591)) (node (lf 1369155863667081232) (lf 1116992771199516712) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 65426781003847) (lf 990868890211549196) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249018101) (lf 6789140490831622602772) (lf 17249018101) (lf 17249018101))) (node (node (lf 7896026202252887867526) (lf 9297861653864642740240) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 963864884029259820) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 1099000915765919782) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 1044925280483246116) (lf 8657838145) (lf 8657838145))) (node (node (lf 990878240020267148) (lf 1116976278524985368) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311925) (lf 1135009369000869946) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577798375) (lf 1099000917779185732) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 8117450199120411656248) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 1044936275599687736) (lf 286725)) (node (lf 221207) (lf 8264916047727113371672) (lf 221207) (lf 221207)) (node (lf 68723570810909) (lf 138550948364346) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740061028098481635332) (lf 3228009) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7046766631) (lf 9297969746852769595420) (lf 7046766631) (lf 7046766631)) (node (lf 1053962173196812426) (lf 138553498501216) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663541480) (lf 990866690986704904) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 18143082815497) (lf 119859854393384) (lf 18143082815497) (lf 18143082815497)) (node (lf 102816619602099) (lf 12482723880) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134471) (lf 1099000914021089292) (lf 14430134471) (lf 14430134471)) (node (lf 141303956185273) (lf 8560027921910960783380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31338296188949) (lf 79169132494864) (lf 31338296188949) (lf 31338296188949)) (node (lf 828762948696850582) (lf 8043708252224643252268) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827031) (lf 122606955495466) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 8560172045895129923620) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3227975) (lf 1098989367538040892) (lf 1335435)) (node (lf 2214830097) (lf 1080947480969347096) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259950268482) (lf 15033172032) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1117024664621465828) (lf 122609640030288) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 963856087936237596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523106831) (lf 122609640030271) (lf 44535523106831) (lf 44535523106831)) (node (lf 16309182643) (lf 7305649320498383061004) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 123156241842240) (lf 5570453523) (lf 5570453523)) (node (lf 31339638579221) (lf 138546787221544) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278171) (lf 1004418175557320724) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 891794094777925652) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393365) (lf 9150395787665754980368) (lf 12416393365) (lf 12416393365)) (node (lf 35737953542185) (lf 8855274923874838855732) (lf 35737953542185) (lf 35737953542185)) (node (lf 843811) (lf 909824987639660594) (lf 843811) (lf 843811)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 1098986069003206724) (lf 10000343173)) (node (lf 352291) (lf 138548666662936) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 14630469708) (lf 13893165191) (lf 13893165191)) (node (lf 16175161517) (lf 5460866824533992112136) (lf 16175161517) (lf 16175161517))) (node (node (lf 80999653353768227677749252) (lf 734172510832263184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 810742494416699432) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412305) (lf 122604673957896) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135043461982863588) (lf 9002776796880513089548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182836931262867980292) (lf 14362894422) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524299797) (lf 1135039055815114792) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956382669815962) (lf 891802892548751396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 7231871364596804927524) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 113259361976336) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424628740248) (lf 8855364995867386429492) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990851) (lf 1044957721445335096) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 909820588183748650) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3277149) (lf 4764852231) (lf 4764852231)) (node (lf 1026915284114751620) (lf 6715389547731715719196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 138552290541646) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 738665111048454152) (lf 16175194343) (lf 16175194343))) (node (node (lf 774704907479523460) (lf 1134996725959720976) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3020234769) (lf 98961147199528) (lf 3020234769) (lf 3020234769)) (node (lf 12470512451469747699730) (lf 76972189777932) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577650871) (lf 1098955282677465100) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 684626310882066448) (lf 5838675991) (lf 5838675991)) (node (lf 1098977826827436180) (lf 8855274919476792344620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709890977949) (lf 1004400584578973734) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058960071049438) (lf 828752495416639524) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 86322065875085) (lf 702645109048705048) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126002723126591642) (lf 136351656640566) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876133) (lf 1004411581708681284) (lf 1876133) (lf 1876133)) (node (lf 3457325) (lf 1098976173398556722) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 9003056044246666379320) (lf 155659)) (node (lf 1319063) (lf 810731500911099928) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 113254932774976) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 1044957722384859206) (lf 1908841) (lf 1908841))) (node (node (lf 10268778631) (lf 3285391) (lf 10268778631) (lf 10268778631)) (node (lf 3825541157) (lf 102265050841116) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921869) (lf 9150566962934502342742) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679219) (lf 990866690986868744) (lf 7852679219) (lf 7852679219))) (node (node (lf 5435957257) (lf 13087637548) (lf 5435957257) (lf 5435957257)) (node (lf 133603213615283) (lf 113254932676648) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843415) (lf 1004396185324437524) (lf 1843415) (lf 1843415)) (node (lf 2056315) (lf 765693305882492948) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 1008885487810969616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107986125593821334) (lf 131952938975276) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555735073) (lf 909820589593149482) (lf 53332555735073) (lf 53332555735073)) (node (lf 3187075) (lf 8117477209723059650596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3195211) (lf 1044950569250865212) (lf 1089541)) (node (lf 4362346521) (lf 981868287690899480) (lf 4362346521) (lf 4362346521)) (node (lf 11953940561512599404548) (lf 981902372551442496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255266891) (lf 990907373118521426) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 1134992876326453276) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644899552838074382) (lf 1004384089891045384) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867061) (lf 8560027917512914272268) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 136352529055808) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299827) (lf 14362001448) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626072694811) (lf 1044957719029415956) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084797) (lf 1044916484390223892) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416393353) (lf 9297996761853464100880) (lf 12416393353) (lf 12416393353)) (node (lf 66524279119913) (lf 12080119860) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892581) (lf 1004423675128807474) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 882796791798988838) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3293523) (lf 1044946171204337738) (lf 11074117765)) (node (lf 1400995) (lf 9298140881439586730008) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 16912449612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517037) (lf 630578718649188360) (lf 16980517037) (lf 16980517037))) (node (node (lf 86321394720907) (lf 837759150552727568) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234445) (lf 94563100622888) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418129) (lf 1044957718224109576) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135041812513980596) (lf 7453313345080875483148) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626131) (lf 15033720928) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 8043591158634331406380) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555816989) (lf 90165322702884) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 8560036937906308562980) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 117657408552976) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 138550545711156) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 122608834625596) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 1098971775351881770) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 10847144904496058220550) (lf 7600833263271384809500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 58829979639883) (lf 8855446074954330406990) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958123) (lf 747672308961034248) (lf 1958123) (lf 1958123))) (node (node (lf 5301723143) (lf 13087473688) (lf 5301723143) (lf 5301723143)) (node (lf 7583670289) (lf 1080962874132037672) (lf 7583670289) (lf 7583670289)) (node (lf 133605092909203) (lf 891789698409218060) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926621122665) (lf 891789697402585100) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893319) (lf 8855121781696298680336) (lf 10268893319) (lf 10268893319)) (node (lf 30239992635415) (lf 11543248940) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160135155868) (lf 1004411579695415334) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067553) (lf 9002839860469435924516) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 810731499300388888) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 927843783054721082) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 3195187) (lf 101160438956088) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 945863679390810172) (lf 1138821)) (node (lf 1269903) (lf 100065759117336) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 136347495530560) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 945866978798223434) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 684626317392527492) (lf 3506545) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999397) (lf 85767007764508) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132727140421) (lf 9150666047623862812768) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577896691) (lf 666609714691473420) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 13087703092) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 6863008549520194945170) (lf 136347495432232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040033) (lf 882786897200971796) (lf 2040033) (lf 2040033)) (node (lf 8255135803) (lf 8560090972305744085012) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893333) (lf 774698305040252944) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 9150593961442522431532) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450596896) (lf 1044928579018416170) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3285391) (lf 1044925280483409956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 1099005860212703292) (lf 4630585349)) (node (lf 6510092321) (lf 113259898847256) (lf 6510092321) (lf 6510092321)) (node (lf 47834057990151) (lf 1117024657037197376) (lf 47834057990151) (lf 47834057990151)) (node (lf 2056427) (lf 1098993765584724050) (lf 2056427) (lf 2056427))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 1004400582565707784) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936101522781798452) (lf 7231871351402665394188) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161240211) (lf 131954482479180) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 16643981352) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439131) (lf 1004396186398179364) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227422780) (lf 909808493958610964) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6107144219) (lf 1116971880478670864) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023577) (lf 927840484519936052) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 122607895019576) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 8560199068592405823526) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 837755296490520604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1908935) (lf 1080987063388209228) (lf 1908935) (lf 1908935)) (node (lf 131957100675244) (lf 6789068426640514777096) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 95117487743109) (lf 13087408144) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040419495) (lf 981879282806915112) (lf 16040419495) (lf 16040419495)) (node (lf 12396716465226540220432) (lf 1004384090159480844) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986667575) (lf 9002839847275296391180) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 819749694476828716) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057741) (lf 1004418176631062564) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 7453250307880231714852) (lf 2105583) (lf 2105583))) (node (node (lf 51129505521677) (lf 136349106503696) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 9150593965840568942644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 115455096930364) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 9002839868166017318962) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 127005875298439) (lf 9150359765465805717532) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 123159664394326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 765686707470549000) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 13087506460) (lf 13892722831) (lf 13892722831)) (node (lf 7583834129) (lf 12214255656) (lf 7583834129) (lf 7583834129)) (node (lf 1089988771729391762) (lf 122604942393356) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130805) (lf 1044912086343876620) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 702640711002193936) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 1116987273641459756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553499295900) (lf 1004423674323501094) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034753) (lf 90165322678308) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 10200875032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860077) (lf 1135009369000771642) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274535) (lf 1044942872669577284) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 1098979471933276216) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1044943972181000252) (lf 1138823)) (node (lf 1826959) (lf 83567984508952) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 1080977167783411776) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028456) (lf 1044946171204460618) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5033271307) (lf 3309941) (lf 5033271307) (lf 5033271307)) (node (lf 7046766601) (lf 1080949679992602652) (lf 7046766601) (lf 7046766601)) (node (lf 12249052440094493458444) (lf 122606687084582) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577880275) (lf 6567779557548658819084) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 1080971125435793466) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 117653516156968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983000) (lf 909808494965243924) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980598971) (lf 8117396136133673811988) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520954912905) (lf 9150359758868735950864) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023607) (lf 100067638165556) (lf 66524816023607) (lf 66524816023607)) (node (lf 843877) (lf 1004403883919212594) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 9003056033251550101540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 8117477227315245695044) (lf 2483200005)) (node (lf 10805780625) (lf 119856968712216) (lf 10805780625) (lf 10805780625)) (node (lf 12027736546106338197510) (lf 1008919572671742028) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 1098999263142862940) (lf 16846250187) (lf 16846250187))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898341) (lf 8043744272225569259548) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 1004410478170505224) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576181) (lf 6789167508031340363788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29138736029715) (lf 1080977171206242382) (lf 29138736029715) (lf 29138736029715)) (node (lf 64325255864357) (lf 1080987063388209192) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675210) (lf 90166329311268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 8560280123490093989908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 981863889644388368) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297241) (lf 1008905279020564532) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892515) (lf 1004413779926663224) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 801734196187250730) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 1008892084880736284) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613961) (lf 119860592590926) (lf 1613961) (lf 1613961)) (node (lf 1957999) (lf 6272631650169745866760) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 1008913528579162128) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15973302414) (lf 1135001672419213352) (lf 15973302414) (lf 15973302414)) (node (lf 63228026216531) (lf 765688908842614796) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 76971183144972) (lf 16577880279) (lf 16577880279))) (node (node (lf 810731505810817156) (lf 1080987068958376032) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 9297978762848117375020) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492374438441861196) (lf 1044957720103157796) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056415) (lf 7231925407792333471780) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 9298140877041540218896) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816283967642) (lf 12214337590) (lf 102816283967642) (lf 102816283967642)) (node (lf 16443580645) (lf 127558314950716) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 882803388868755506) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 810733699934355484) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 123159932829786) (lf 120410416439435) (lf 120410416439435)) (node (lf 8657969233) (lf 8117396129536604045320) (lf 8657969233) (lf 8657969233))) (node (node (lf 13892706439) (lf 13086752808) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 1135007169977434152) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1004423672578670604) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114409) (lf 738671706776043540) (lf 16712114409) (lf 16712114409))) (node (node (lf 1253401) (lf 774698303698042896) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 1008900880974053420) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1004400584847409194) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 1098968476816998436) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489035404) (lf 1134990677302902808) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738221912093) (lf 8265069188806141919290) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 909835982755938374) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 8560172056890246201400) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p28172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d28bec66b0d0d45ee0c6917990de1efe45387bea2ef09e430282dea2eb0b6c07e80f5012d14de29b8220a2e701042165171828e45be87d842c8fff1ffc42bc87510ad1ff645387fca2db0aa41ef516b81ea45a611f811ca2cf06fc0fa51658d6a458e2169161903e227a8afc123161145763dc889ea2b71824300870ca2b3179421851578c8a192c2e6470583921c1216cc76705b208828aac07d0c16113a8a9c0fd01f200b2216c4150859454636e914f82e20e2a8a6c57b0efa164a86ac4cb21a926d617382e91369452e38e85690e8913de21184f6a29303d484751478496012489285af01cd450e125860121ce005413c47c7902a1f1a50ac71f07c1165e2bd85968ccb199c33285cc870f05c41c348a5914e22924f8ca15228627cc1cf89f0a2870edc1d28af2942b0ee41d183b51429396e72d88eb076e23fa72dc3b9076a23b2723d1431cb607740ef8e469cb7396c0ec8e52a28b180431351439cb2393c0ed8e86a28301c40238096a1f317b487c4b09882a01040a290fb08592bf658b8a6307da2c2227bc6a709ed286657e8a18a27f06f406981f489ef04e427b48f1921a24bc1d988f0a27b108432185cca277013c16880e6804716f40118278a273083410a81b097c30124038809695fb2f841d9839d15f92f8658b83a117c144de109821d036144d602b8430943328644fe839b145144ce6028239042a07e2898c12f09f144be8909124a25b011c0ad912b8042025a894c5870b06147a893c1c707c944960388278a24716142c384f2a24318243028766a23f0aa41f0430384920c0a602c23903612aee55d8c0507da30aa88ec423025e13da5fdc71f07c52ab660b8aad07da2fea85fc781217d446e21184f6a233092c2f380e70c92173288bc8890f4f21a43d351158e3e0f92889c1bf03f5444632180b90569443e11d80d9023544362e9861aa2170b74884c6730cde1732214c4150851441e2e9842ca07f126c24c848f207d4416086810f1c99440e0298158a203091c05382a6903f21a440f50ff8bda015c13447b990d21ee2131c04f04c509ae027826aa1fb105424e81db214a42f487dc8210f77201c3dd50f980ae039a839c60b20e543de2ee860121a112e62c180f7097143d607a811aa1e71dc4209505d81b2034c82e8075005943ae125835f21d543c620f85890b0e113a133c24104cd43be05382a48fdb22b43f650ed84960d64875c05304d1414e82185d720a543a609c84fa86eb103c1ba442b806e10ac04187a18f422062873c5e101cd439601b842aa1c7107c03b8101089d432620f8589219235ca870c37920e5437e2f090dd8596436e02780e6a1b302bc24150d78b0e196401681bb0441435626884c5137507862bd859503c2434e43687c391661f0a868c71b0e321732133c0f50239039e125826681c7038c00b80e6a19f02bc2425073849a41ca866c5df0e02189a844c58902024222865c0af090d432603e844e823303d408c50c7902221ce43a8872a18b0134095802ca1871c5c0dc83d6a1831c9c85fc6650ecd07fe2c287290ecd07f60fe820d03fd42f619a90bb8246051a85cc5d504b942de13f90b584b642ce04290b18faa1e8645787a0a15f1c7c3b350ad8532096a855c78f102d42a614982b904b5429e1218345057e097a416c6e702f60e2a0cfc82d115a205a0cac19f032a0882852c5d7008210ba851c6850d061d9a850c6a50e520c7284fc125028d42762ec834904bd426e115820b0b261f2445e886aa133051c84bc7d90f6f223c3db47cb8a66082c42e88b30f9542560b386d32127064437a90918f8221d4454508f8cd60b82846c40f02ca1b541bb86f50ff622f445147058e3a150a0b1c5e104c905760b1801902b91be637c87050ecd422e210864301721212842c72707c1001e0038005210904ae095812904412136125835904c51f7e42687dea11319d425c50878b1219d425e505d83ce07b406982210252093406f802d03ce07b482e506984a20d5c83450858d1e0c0a841c589097120a64348828904722b4416478f8f1e208a840c007000217dc137507d800e0014197907ca0ff208c426c8ad110520d620e88348fc722b43f147978f2e2132004c009000222162fa843e8f271e4c442507d87a21a3c18247f38f2e1fca412c79310491f8645787e0906b17a4218479b8f3620d283dc8ad0fbd1fc63f887e591421f9283cc24b04d519762fb861a8cb305d40bc802c82ef19742d8865882df05dc0b9802c82db05bc0b6802ca0ef1c740e08542a0eb1774343507380fa09e2838c34f025a0c6a368c2ab05bd1b2e36885b30d9541be83783ab07260e9c57e506fa0de2f841ca8b16a0df0e641d78af2a0db41b483783b107322852837d06d17c20e5c514506d87560e4c1d48a18a0d73b4c0848e7ea0d304b434e831aa0cf083c10a81faa0cb174437886b09faf084410b81fa9eb70de41e3425b8486096a194cf5b06523f5a7e9cfd320ca0c8c19b8f60a0cb3f641928f76a0c73b2475183331dcd0ca61948f7f064a3f6a7adcf5b06760c8c19b8f64a0c31d4c82fc1bf07c50ca6194833f1eb924d62118421083a40748139031206a124429189349faf417c7adcfd7065e0d147ad4fd79ede0cac7eb505f9ece3f441998ff69fa73f4c7b5832b1fdd417603c8220a0b701442185059809a058282bc2370825) (ReplayFast.packedGroup 6 0x204c8d88412a40b48145d951e1847a478290cc4630d0d485e0289154a42b069c28f5213888612da85fd0bf012d483e87b8592a40f085c08e4bdb97b646e45d94bdb97662f6c9038b5297b72f6c908864f17b12f6e5ed8b531766481e1728af097b72a145ed920f1766484c5eb920705a23ddc578828f22ee3fbc0d783cca40f481c1209187a30e2bc2909ca8517b62f0c2ae90290b1615da908cbb305e62bc2907c4031765111e22384ba9ce33a4473382811ce1483642e886ca4171f144085209a3a610b28dcd1b915e1481e5d989a7240b0bc457852038866183c03f8464a403014c134431384e60c4c01650d78552445206ac0d521ad46c657883b3236147fe0dd81bd005947f60e18220a3f706fc88a51f98b2e45e40c951f78dbe1d9a8fac72307c647ce3508766a3e3014c83c51ef8c3647b63c987d4a3c706fc8f151eb8e4e0f928f4c2a92382085c88a51e7836a0fb40f151e58ab61dbc2ca51e3855247043ae83e487b306d438983d8a3c31e242ce51df8e6e227440551dd82a2052c01651db90fe215428251ad8f0646b28ecc59722f206428ebc2db05c219bc15a51d584ba474e3ee8820a3a3086c0d851cf8e2e119c29951cd82de0e328e5c7290a8d472632685cca38f035c068802ca38b013406f51c381e604728e0c2a905bd46fe3e388b8a37b090407b811ca37706e429951b985ca0bc45a989a7236f03d488751b582e20e328d9c09522d146c604a8a12888b11142e651af81ee12ec343845b023943f687e8594a35b08f42b5859ca357179c13251a9838215128d3c217022d469622c811c900f201c45b51a3902221cc2cb51a181ea0b7a8cfc04904d1467686981e2a33703d48c05199a18e16528c4c77d2311465e2ac8bc2a32b02bc072519383c6434c2ca51918e3a15128c7c78d102d4636120859ca1cb0124872518b8f8220428c4c3b31029461e17890f5134d461617982f117b2269c8c1c0f50552460633582dea2ff19d416f517785e2099c4d3512f8f2e2072883c4931f0543f639b90f7913a21b2879c81f0f9d43be02990e58bc209a2864c79d10d542fe036806f044142f63cc87cea173177431350b784162202854c6690975429e00f8096a13b175c8b2509b8bba4512846c6730c4d417633582dca0af04e4353831c9cb7013482e4a198af6426a4f8c24d22ed26d6126912e83c308ac0f0442b882a10aa478c035216d2316126915291870e9484648c185ca26d245fc037220d1c6e38d90be917b396c47848bb93e22862459c24d21ed102e20590f29163161c86448af882a4392456c04121f9229e31890ee910b105c44248a1807e427244ac5d9214d21d612190b890d3010485e48638baa42a212bc24304ad0a9e12382a6854b091c152447b883211ea2cac57b0b2910ee20b843a8883105c2204377881e0dda138c24504e109be122826e88ef106423b4373881e0dca12ec24304b90966121825884bf090c12f430584920c1240ac40b20ad104e2058412884f1054213442f882a10ba273c41b09cd10f620b843c887f105c21f44e38836138a275c41b09d5139620d84e48a6715f429944ab8b0212aa3e6c8150f99204e40a8812900b2054402420b90ea082a3e2c8750f8920ee43a883a900f21d443147c190ea1f02009c80700251fae40387ea8fbb201c3ee47b5900e1ed23d4c8070f511fde40387f68f3321a43cc484590d221123d9c8690f65213e434884e912722544494839912a20e23f3c8950fcd21564538854913b22cc458485d9166217241bc8b3106d200e459880290fb22f443e479d917a1e7242dc8bd10b5214e45e8852900322f440047fb917a1fea447c88f1139219e4478866908722844214831914220c23f4c8a10fd11ebe45087ae908322bc4204879915a21e23c6c8ad0f19212645688488ea323143a8488d917e1d42440c8c30ea121fe460875090fb22ec3a84633911a18ca2d6c87d0b5921ee43d85ac90f321e42d647d1910216b23e7c87f0b59082e3e7820a8f9b1f4410547c98f9a082a3cec7c90415004e3ce80128f331e6400947958f2a004a3c8c79100251e363c68012a2b3015421843d7881a0f5a1ecc40d07b114c62be85308a0315fc28045038afe140a282c57f0a0912be2c084ae895b16042564475883211d223cc41908f111ce20c847289d3106c27445938af6164a2c8c57b0b21455620e91588e0b1614382514d846e4532892c24d2249416e20e905aa26b107489a513d849e44f2898c4232261438630590e084d7092c13542638496098a880c6312201436621090d8a1d31a9c87450cb8842432a852c4152149428612890a0a187103486141638496058a867c421219d41de2b49076909b014c4264269849609a2132c24b04c912f62c484bca2a3108482d453f8b0a14fa218c41d08611226210848889071084241448188421202838c25120e112de2c484b68977162425d44f3884613ca13cc24d04f10ad612782b4862f094418b431b84a20c6a27dc42309f513d621184f48a1b161c286431f84a20c7a18cc25106310c76128831c889f107c227448588421212243c421090d13e621184f88a8f16142a345438b0a150a2a0c5850a8115162c285448b3b160c2ce513b883e45521dfc3bf22a1448e2f3913aa223108c89145cb849e4442011c5cb004543ae2f590eaa1ff092c87f483580aa)) (q (ReplayFast.packedGroup 6 0x10421688210f764c54683834715d14c562f186cb0d9a1d0c34d869d19fe33ec67181dd024a0cb40a352db9a064c5c2e985830b0e4b6c216882110321ea43c993150cba4c86375851ea63b161c2c29320a61704b488152db86be010c01b931c86bf340c67485d30eb21d8c9858043006e010466d8cad19ae4b6c0d2835f26531c34894530b8642340c98b85d326163394216882110321f743c9825d0cba336c37586f11a0e0d7c1aa8cd719c64c9e0918b09264b05fc89453238d364442985c321262e33a42e985830b0e084c10c858525b6336c12e87db0faa207c3c9842f0cba1bac987851f2616069c67f931f83ea15ba98bcce90ba60a74672931f25b64c5a990c12f09e94b6e190835906b60d3466b8d0719c601043478123085a205c410881d0fda1eec96d531f85260a7c98eccdb263232b298dc42321d14c662f3919ea62f0a4c66d5313a62633c298ac5870b1205fc0d28cad252e021c6788061262744ec66e53118bce47c2987c5850b124c3631c84808cbb174c2c3858924be33c489d865d19b94c2e248849d19e94c2655e854d15694c1e39481cb07c9001e2eb8899113e1fb440f800708591a4e3498713060942be3c090ae9427284c30c51a7841a469a97cc06b04dd4ae604f849525710b1e16392f8a60b139c0068440a60313742a493008f6717641a282c70f66097a981c71d0a7d4c0629f8523092a311a97fc523188d4bf631d8656a5f71b8c2e652f98686076484c825ea5ef18e424252f58c86121a979d1ed04b54bc60bf851e835b06b40ce8220a5df15b40e08576a5db07042a352eb8bee018413752e9868a1ada973c5f500c610fa972c37904f14b8e3f08790a5c30de418d522d8dce48b296fc04304bd394601d80351ca1071e15781c707bd4b4e093832b060a4b4c12f521b86ae486a0b0c04d02c2009407252dd8a6a44c296dc88f060a21a41fc86b6a5b3104c96bd2c30de54b5601280e0a5a71fb43e952d1824e1a5427452cf8e864b362f186cea59718e432d52c987de2d32963c7030d994b1638186caa587204c4554065848a02840328012a58341ec13752bf8032009406f52bd8de21ad295dc41116294ae62918478a56f17d40318619010a132421f52b58bea4ace33e8618a56317d430c52af8d36446a945d28b04b94ab63d0842ca557010c904825aa55300dc21687a101094a9e0219292a54b17ac1af9078a54716e432d52a18b72194a94fc5e30d8e1704329529d825a0c7a0c6c167245242440c6529b8cee18625f3c39b17cd4a6631c90cea52b010c94a825ca52f018c043526582fe499288ec69b22394a563ea879324bd4a4e904825ca523018c0c48086a51f0274065528d8f261862945c7db103e10ba944c56d0a6a1432943c85711014a1601a833310e94a0e8f68618a50318c423b527f894626ea8f7c5d523de21d2858d0b1010d49f6858825aa12f00fc19e8189212d49ee31c90caa4f3007c06f47b38fb61ecc0665277a412097a93ac5f5087549ce29a90caa4e317a482d47c18f820632937c1a7079549b634d86c6a4d718e432952698006001415387f1060909ae2f382d104d52eae1f68baaa4cf027406650598bbe1b32543c1f320b129f63a186ca8fff1ffc91d4a7b94fa29ec1f78a86a12f051484b8874a4cb1bac1e352638bea018c2205261828a425c12e525f8bea443292ec5072239496e2f49256a4b3223c3ec5257809610c292acae907362eba929c1a70785494602485eb04d1102e1fe840aa49f1fec404524da3a6096a925c24f049a0b72277c4ef0a1947ce35291f2a4931c4c39b4f1d9e3a40241a48f6a8da300b48a986d0a48f00fc12b41e38182089c0f152458f124632222c47d0889490e36981670a0922a636981670eea08c40c687bd0f82214c45485050dea10cc3078464a483072c3948542a47f03c4079802ca47b152c23384bf209948ee36b816b06ed48e60b386d30a0548de3ee87d0a46b176c2165233a4660a7c1488f6ca4673a041498e60a46305bc016830907154316056824f218946768ce8592a45f0e940b286d506ed48b60bd850ca45708c40c852298da61bca09bc1bb03e904ce09b813304412b062ab85590a962b02913c5570ab22af2912c77523b308c48ec5223802a007c0725221845e0ff43b883a90825325e0df8220888f03fc334844698cb06fc1f247278ea61c8c39390750b99275e63284c713ad31ce6398c96a43f19d408084ba90170d4c8f848039006202a639cc5b097e31ca90ec1bf17f5486e34e86cca42303f413982e0a19315ec0b390c90b2d461633a9184a40b0b6c8dfc21b071d46e63888736a1431d6c850838aa36320e44384317825a0c5a87ec76f21f9465e8a982e0a30f108c2108540a30b0404170517fa112172c5d45177863a0e2a5edc1c504412f663a987570a8a085c8414bd7a37e078a5e4c7bf0f912f0e0d3815c9767174c21740dd809a03725d4c10122fd2d4e2178af181961ed44104a858c36284e3c98818934f2a14578921117b2284c5eb9205134e2ecc172917716a6044433582cf05bd2a1690289a714262f5c12091871765284e5d98a8514262ecc1ff83ed16a62ea48c28af094272ecc5098a85a3722a12509d205134e2ecc8cb8bc3047e284c8a68877102646245784bc3a40a269c5d982370efa2f6c5e184bf1792453407b8877023a) (ReplayFast.packedGroup 6 0x97c62f894918ea13a407784370d221e34052809b00ca4c8c71a85850b0e31d427e814902ce162462f8231195215e43e6883d07b243243a384ab08d6311a1ecc4a50b1a1d42052c1490b0a161c63a8167046232a42bc809b0f9a21dc8a68c24813716142c4809b014a4cd4681425f885a205c2af86931c1e01949918e350872097c29683d884bf05242af85830b0e05fc28f825f094638aa12fc149046221243c78065264638d420d8ca90af238843218d99048e03bc12f84e70b461a2434a84411b6218b434880690f9518b603285870a9215342a78c7d15661b048fd831d025a4cb212fc41b09be097a21cc42d102e157c3498e0f00ca4c8c71a841b0b0a162449c8e2b08721e3404c862d09063882316c065264638d429187b11c7910e603293231c6a16242c38c5d09fa137c0a48167127208c420d8ca90af2019c21c88790c5220143e6820b10ee219431685231c7a164c3b7874318cd18b638a8ca90af2388429986430b1a36643168880900b16142c4852d262901ae03585f9087d1a4e03285830b0e05240bf851f0e06371c10e87630b1244ec22c8d79071a333c7158289031201849548d2f098e41a48aa8be48abf01942c18587029205fc28f87031b8e4c8c71a841b0b0a162463f8c7718c2253427084df04be383c89d84591af2333c1448b3284bf16142c48437086a1e3443c809908e218a42448e2080cb160c2c385851c8a01942af8df9261e175c7108491092638f4681856f0ada073c0f9872b1a5e01048ae86931c6a108c87491111b621a2412f46938d1a291c84f455f9c56019490b8d03091e0f62032c0651bf2485c0328df908be01946fc855f267638822afc55f00ca37e471584a308a2383a2afcccf1a06087c10985891c56045c298c10b13750196032803d0082010c6818d2f1abe4ca46e3835904d5074e0bf934e80cb05240bf934f1c8a019434681d30bae10bc40e888f0d6214c439593431c7914c629183d9a61e3882032c1d31c8a175c217881d111e205c3f68821029232a42c385790b0a38d421190e91b62019498e8d2e80cb1a3c3dd85d7082a0cd443481230d6e1ad411281b70d260c1418185550a620fe40b2885f10ca1ff440287cd245e01941ec41d39c8a175c217881d111e20843dd88170fda10540a48ca90b0e16142af8e35084643a46d882490d1e4c8471e931d1a5e0cd443481230d6a08940e98303269a156c35b534d8b06161c2bc85850b123234636816b247203bc3e4c8550f914c86722881d111e20843dd85d726421cac2c38585084643a46d88583263a15c469781cf10d14c8672285870b0a108c8748db10d1e05240bf858326421ac22afce450bae10bc40e888f102e21240a4817f0d1a138c27481250abe4ca49a686b1269f1bac8945329829205fc3ac876307224ca29a6c1490b06161463f934782ce08c43b7917b0b25157e0a48e450bae10bc40e888f0d1a205c42484e9024a34bc08f886702fe157c0239347064205640e7934d0ac542561dc90948abf175c217868d103a223c2af9347a69a1ada2afc5d7085e205c424868d09d204940a484e3103a4d1c2af934d8e66377a2afc867111e175c212855f11521ac29a5c07321e14d262518c3ca66f0a54997d0eb1abd4a8e2d792a2a2bb0c841a4932e8293161c2c281491c6a108c874931d09ea44449918db11a5e006408f85b31c8a0cd42188df90bae2c2212fc3350b06161490b856d0ade37e439581cf0bae1adc8ae88688293097c68185830b0a4d24722868d266e38f490b856d0ade37e439581cf03e6377c2eb8d2f068e01045238148a6931ec471e9337a61e3884291930f1c42087c2c182130b0a162463f8c5f1c56128c2638e0f234a274212fd30f1c42161412f87b11c7a125499192ff1c6945561b68db09393042c25189c883b702f410982190b0a04f40ed81f70a462ad23d8c7432685097e99b8e450f6238f49a2825f268e4d2a12fd1591bf24c3c71091551abe176401d825f2657124c217425f8076176441087dd0586097a8aad31d1c6a1a349878e21013e4cdc2c1858500a6179c8aa8df9092600f42eb842f104220743da888f0d6e1cac2b881cf26560adc06653478676377a9a2c0bd214b160c10982190b0a4c7a3d8ce45261e388404f8495269242949a38d2f03b603343d887b726894d2e0d38dc6a69300e49a38d2ea14b39148529347a61e4c7471a8e2126031d7c98050a5856e34bc8528df921f20b0c6af50a583b64c3c7108495115a42946d8882126661eec71a812502854d1601c81db02920d1c6ef53438b0616142b646438b0a162405c864309114d0634e831ca67f042c4bc496b8216128c4b5533d824a45be8b78142a67716142c484830902005c2d88430a67312fc2628a32947728ac2658a3a81df03b4077878ca66f4c3c71085850b1228fc5168467146d4cd686c8e20a667161c2c2931a949f12742174a238ebe1d645118744948f457435b4a238b06161c360851e943b16145238a23143a0fbc5274a478b0629042a68a46a6630cdc6ef530b86420ce419183371a5e36c49858d5ea65f09ac6af532d842608640fc52a580a64a92995c15323e145662f29158a62f1d943ac8686a62b120471047af8f5e1e8a93ed27d01154b6e09784fa8cbb179c900435f9a06174c674931706be4b6c66b8041085a20643c9865d0dd6))) (q (q (ReplayFast.packedGroup 6 0x160c2bc85850b1216a40078ca71c3238e404f842f102e207444781071992069422c8e0703ae019c0348e27094630f461f8a2b0a5615342c7879d20ca1ef40c841d7a63a1164703878f1c3222140b4c4a31c4d041e98e8109020d056630d80870dda1bbc9439238820f127401e85d3085e20843da80c903be3762007c5a90b4210dc3168011093a00f403285d30b0e162421788171092041c712800f198a0564274800d02d235c40c6d13b08c905a640b907b02d1056624e803d0ba610bc40b907b0f1e16842c3858902b24b9c700913b1ae2062e0308169851a09ba0accca5093a15e40c686630a4e1c5424e803d0ba610bc40e888f10421ed440b88490f1e16a42a686b10dda1bbc43e888110d620ec0b484af02b213fc0c54169840603b40b4859682b320ec105858f0955003e31681071c4a329421b8011093a00f403285d3085e2074447881710921e3c2d585a90b4210542bc800f0e2a149c22c8e0102b2198c0c584e109fa13fc077818d0a9a1ac437788810416163c70a418d8b0631220c5c5a90b424c120b4c49d007a153c0c6415988b238040d2807f194a160c2bc8589087610fc27f80671c2a30fc515858f1792062a007c49d007a174c217881d111e20843da8817109216142c492d109d236a4007811f187a069402385830b0a05a43788dbf069e38540ac8c53039e063626380c882d31ac43998dd2820f10dc3168011093a00f403285d3085e205c42488230b52168404f86310a461a4c23a84e309d200340b48d9d1b6a1ebc6b1810719a6116470984a31c59041e40c879310421f743d4849d007a174c14c862f10ea186408380870ee60ec40c641698b5218b421b8011093a00f403285d3085e205c424852309d2138c0b4811f001a208c04f847510321e4c40e888f10421ed42d081d70696185c3588733197618be2e982990c35185e2e9842f10421ea4378861702fe069c65c8299010d185e37885830b0a314c4548a2e8697027c2c1858500fe011c0d2834b0dda1bc46298a2f244a063c25187bd10a614121a5c6b5064205640e782c30199075e2d4862d086e004424e803d00ca174c21788171092148c274811f1046027c23a8693103a219c44780bd042608640eb8047034a0d2c35a832103f605621a5c1a50de218bc22c8d490946354a0ebc62d086e00442d4849d007a01942e9842f102e212429184e309d205a4411809f08ea1a4c40c8793103a219c44788210f6a16843ac85830ec616140eb91650d62185c30d87330e621cb4419870d072228fc63f834b04621f043fc48338b06161464a8a4d0ab613141d691d90f370204064472d8a3a32020ebc6930c62019437881d7034e34ec6cf87af1b01075e03286ef0de21bb42d4852309d2047c349862f193a075a317c5850c5e440c0e785630d5e2ef2317c35306b2367a008d31d00ca37ac6fe8df1092a174434685230e5a1bc46dd889b12920044318862f1b1635142f382cd06b247c2008c52308324ae4419879b0f2e1f3c00884e89293161c2c485f70bea24e66b6913b1bcd226e6f585850b1211646f393491bd918be65080650dda1bbc01d868d0ba232fc14c81d710a21f74161825a83af18ac2bc862f1102215c29184e309d205a4282843308c9041e0eb8107014a0322396cdfd263a37c434680650ba232842bc89491a8a090c39685a11272226c3c982930c351cb6291868d0ba2106495c88330f36223c3cb87cf0d62138c27485f10be617d4396873102d2476a4a4c5d1129a368c291868d083232842bc894909c613a40088169148e4ae4419879b111e1f3c35885f10be617d4396873123b5291e31887af1b15253634686931293212444c89398d621ccc6e6485f8b0e16246be913b1c2520f62c3858525b52016096831c886f18b421b803d006200ec6fa8ccb1ab617b492b44379c824c74718868d00ca174470e809f100a45646fa84930b0e16142c48c45188e30ec21784e108de10dc40b48058486091c1248d5b1b2a36bc3d7c5e7059a202a3a8c5870b1217dc2fa87479aee44ec705462d8e8e20d43d787510c5a37d221bc823083210dc23b462d892600f403285d3264638c404f84190b0e16142c48c45188e30ec498842f09be13842378817086f1e3443c805b086e18b23a8c7af092a02f43a847cb8c7619523d7c0bd1c3a37ac24e87518b06084c10c8585188e31242a781fb15491d1e6908d2b26464c0469346938a464b42316c5ef21e2382a2c6c69d025a0d5c18e455f859a4a92252c37920d111ae2ed92de887316142c490d887b3229443f425f84621f341ec41498b0616143a18572814b1ebc042409ba4e2160c10982190b0a20d498f4065813637e403280a5106a34ba052c09b1bf201940a4817f0b06161c92d851f199e1c0c0c48dc681370194052809b0082010c9978d2e814b01942e785db1abe02941ad825f0d3a4b1a12fcddf00ca02941ad826b1a06084c10c8db121da34bc0fa832d03b22a02052c149043a1d8c6e380a50716377c12f83a107662f7a12fc41116210296032814902fe084c10c869d06aa4b3c1358e3d1a06377c0fd81df26162a0204dc065264638d40a4817f0b06161c21688210fba147c3818dc70136047c09281271a5e36c41ab815f008e014c6678d5f266e4cc412e409b885a205c2af86931c1e01942c38849264638d420d85850b12) (ReplayFast.packedGroup 6 0x29c6e783d1057e0a9c93487e30fa622523dec5870b124c4a3c8c7bd0f2214aa3f2d07b0f3d1f86140829919691f061a28d6a8f6717042d9865a8f230d3c1bc925283af161c2c481d68d2714ac2af800f00ca161498e87911aae336c93d88350f6235346a28d5b0ba61244213881710921a4c69c87b320d20de43dec765043e0b823d9c52b20d21634128800f0abe336c02680650ebe087410c87631a760e346a083e5015a0c4c14e841111fd1ebe38181688f23185c138852b001e18ac02683210f221c0c28e815f025a0d7e1af8325066e36823c8c52b0bc608743b1921b02d20e2c837835f9b6e0cac6cf42718a560194138835f0dd6175441a89490526186c44587dd04b21cb61608dcc86bf09c4375800f00ca16141af927b05261cb2398c49125fd1cb602185d504ba1f6c3ea881f0f2610bc30d81590f6212443a8427180ca17542d692a704e118be70e848b1c5109c631785ad0a56019441a85d5263a08743b189491be235b40b4838d1b7641a46d18695024e0db418187ef0fe61f843ec827100020972317c5890b0e44ec295883522520694232462b86be33b230bc8350a5516b614980648a57157c007806519ae342c29585d5242e346402185ad10321e4c41087dd0bc618ac4318d0e8b5b161493d8d21085e12443d88d2a8a5734cc2958585001e335c93d8d21083201942af8d0b0baa090c0838d230b5a34642f2861710f61e4c316c5d505264aca315c5d5020e18ec16782932536195a30bc585001e335c93d8d210eca1d6431486311a1e0b3c34386568b5b161493d8d210baa010c245842f10421f74149825d068a34522d5c5850b1202bc244455fa24611e2295c5870b0a1a343478d2726363442066c0cd08f214a60f985830b0a15ba293c21f0426047223cc00f08f2335a280c1a5225111e61af915919d911a68c58412819b0334007912319ad03362f387650ebe1d64066863b059a157c3a286870ca903363b2821f05bd020e03088f0801f4c3c0078083019a456401d80650baa12bc3ed881f08d210b423c446980ca12bc3ec888f0fb6207c8ac803b0baa4c742c185850f6215bc2b681cf0e56193c234932b1c3238946e9846d8d1a4ba2234c4af0fa60b0c01d85d5048616142c48deb1be225246fe8dcd0832027c34688790f6611b42348b86895f00ec2ea82c30526096a066c00f0106033401e9159095e14a48ac85270a0114a68ac806508f302f410f82131bda046c33e84788a4b17b489a40cd8106033429282c51a81149615b805309ff179c07344af858a3732066c08322b2019427f85d1263a03346f58df11a8a252420c868d0a4a0b346c582470c6216b43f288a6819b033424c84931c29033698e80650ba21d7c10c84af0bce16ac988880b06420f8c295842f102e208440e87ed0f6a223c0668529019514ae04c81df0a5514a60868e271baa36ac3468528895f01942e88d4d013e10bc2578d528b571d9410f82cd05bd163e251806a8a57027c04e8d908a531adc09383f90609149e8ac85830b0a3514292864f0ad914966e686ab00ca1d643b1931106b21c346dd84110de22dda27fc00f0106149427f87b11c49149615b82c51bc64a946a044ff8a4a124c27f4525a2b214063d88dfc89ff027c03285d30f6238b421784af821a2bc2254c10916a5129e05e821f0426385408d8479821a275221bc72b0ae10d2e023912b02bd062e2fb818a84bf175485640cd819a499c04c809f1b22077e31d82b483af17dc2fa819f9a6a44ec6a44083a68a003a008c1f50ae1003e032862d001e34ac69080111a6634ac68c80bd042608640fb80831a5612542c28c468107041c2e8803d149e207444788170f1e106464d85870af2161429185291a4e108c8748d1104921a3c04186ed0dde21e4315846f1102215c0cf85010a0601a421f419f8b06161c2c48c6b0a9e2ac2083c5870b1217dc2fa8d0d22763472041c68f0d621ccc68a401180ca004469385231a4602f410f82130b0a1624228845f1a3a32bc08b89c88023107404f84190b0e16148748d11222213d412485bb0b66047c010925721e232bc68e8d230062128c0318791104a4b9a007c62d017a087c1098589086e003c98e801108a2117c08b80831c4e381c66484a30216271a041c62d086e003c980801180ca3894008810701061bc46df8169834e44a2083d31d1c32329405e821f0eb2160c2c382130af21d8c2c285890e1a069c70a845108be380466281170216271c4b689d313a2273c25381670e2a149c27e825e810702f410f85830b0e084c2c4851f190a38540d2811713ad004698e8e191c4a1a3403285d10836056470a849b12621f3c41487a70bca385465280bd043e160c2c382130af2161492b8451198a045c70080310216273c03192e709fe13f4253808313a62744293852504bd003e21b862d00ca4c7400884150ba600f424e800f020e3864712868d085e205c0ac88790486091c1248d4d1b221ebc6d441598b0e16242fb85f51ae244ec7004107893a00f403285d3082a4c742c385790b12027c0b48ca71c72041c45f8817104220643c7907b10461ea43c9847908ee14a414f81591c0e44ec9758d7482b317d403184a902b211020b4c49d007a4ae40cf842e820f01942e9931d199211642178e07102e208c0b48476801f10dc3168011093a00f403285d3263a)) (q (ReplayFast.packedGroup 6 0x284414934b027e157c29581d70306028c07783330fde1ebc42f41838bde17dc2fa80a110524d2c09f815910c61fba0acd34b113504fe2fb85f5014220a407683210bde35bc09f81d724a20bec42f413f86620cf405188570fdd03be076860f064a0c9c45440a181da17d42fb860f01de217c050855f03ae0d14083c7f31b9d02862fa85f701de217c0c18949006e03b44e485f30b3e168c2c185790b0a0cd421688171042207442487bb0f52223c05193331102028409284e7028613a40e781b7044e184c358872b0aaa15cc3a840a18bee17d4077885f01da0cd405193331102060c4a480370b3e10b440b88490b4604fc27481850bea17dc0c1894901de217c0768347027e02844e481810af217cc2d180370b3e10b440b8849066a028c999888109ce141442c87cd0a5a4c3c0ac40a38b0e162413840a1806e167c21688170b4a169c02e878d0142028c0ac86431b0d03be2fa85f701de1ebc08387030306252401b80ed064227242f9859f0b46160c2c3857926461b2c28f888102fe04942168817104221243dd87a909ce13a40a181b7044e0a64308861303ae32242f5864f04c9089e0458087044e017c02e87c90a0903be2fa85f701da08742c387630b12183c3f785f110be03bc2af852b03ae0c94431913b071a22c68348d6681df17d42fb87ef00fe04f489b81890bea17dc2f8885f0542060c4a480371392167c2d285a70b0616142c49323225222043758125085a290451b8a3f102e208440c80ef0f761ea43c98143010e187c0db854f00be1de450c418381da17d42fb845103061fbc2f8885f0bd2218c19e913503ad218e07685f50c1e157c0eb86ef866e373a2f8c0ed0c1e0cfc1a088a88307060c22880ed064217d42fb85f110be1c0c2f486cd0d3a36941968dce8be303b42fa82fb868e373a153c5830b0e1c0c28f41838c1e0a9a076c5f50bee183c076894908be20a40c1800f242e1ef20c1c5f50bee060c42f80ed1292114420e89c90be617c42cf85a30eca087c2c385790b0a00cc43181d705320dcc3e987db0fb21f5c3f688490f72223c3f486ef110243a427a91111b4a047c01285c1060a0f3c16f8e030cfa043c15a82b705f51bbe09284e7028a13a435a86b702ce1bbc38891da90c703b4431418381da25242fa85f70306167c381932324b644a4440882902fe049401981450f6e1f641b981d710f70d6c87f437385320972076c94d008217d42fb8183139217cc2cf85a30b4a169c2f785870af216241b9885f0e0610b440b882110921eec458913b21e2116402d8829264e359c99983511102049427484e71612051c3c681b702ce14140c2887b01da1f22458c94d0082167c0c185f50bee0dcc42f8703085a205c3f685a30bde35bc43f93271b4a1a741a8831b004209e243fc36b06f23694091830286e72534020893103ae17d42fb81830be617c42cf85a30bde4594377861306e635bc87884591162016c414872f821e4aa21b9c041085a207444786b722ca0e444e485870af2162489d872f10fe1ff44e88da506e60d341bc8ae093a3010421688170fda048c181922f16111cbe2c4858722761cbc6e749c98b0e1624651913b193d24c62cf85a3126125362fa85f70306167c2d1860f0abe14ac0eb87af0086217c498d165085a184c8ea48f1a4b20972454c55f03ad226e6b7885780e24b92419c1f30add09c66d2913b1acd060e2fb85f50fde20cc999818310520a841388857027a062489b8881024a425c508835503ad22062c385891aea44ec703485784e220ee307869284e317dc2fa87ef030620a4150859f0c1e217c138855f03ae00d412e87d9111e215a138c7590ec6183c3868183030f160c2c3813d226e147a0c1c5f70bea1fbc2cf85a304e2041c41d818310be1bc422f91651291060e41985f504e2041c41d85f70fde167c22f894924124ccc2fa84591c0e20ec0928ca30be6167c2d185a50b4e15e42168b09102e20840c3818310921eec27484e7028e14140db88590f9a03bc43d835503ae0a5c12e487b8b122f1243ac5eb06aa467a42bc59f0b464af2138c1a504e120ee020845f129120ce2fb85f50fde20cc08388571ade08743b1838b0bde44942fb85f50fde20cc083882903120a8441d89f690c714944a448578bee167c2c38589227611646b38cb508a2048c0c48b09129120ee10e8763071617d42fb85ef226e11648928d6e906708743b1838b0bee17d43f7859f0bde183c09e80cd03ae0a5c138817f034a20a401a825d0fb61e9c4198d6f010e016c13c4833a1e2016c04348298b0e1624661913b196909c6307813d019a075c138860f0eb2160c2c387630ff31c3428f47f38b0e162489d8d6a8fdf161c2c48dbd227635a23c8c58524f60a9c3c886930ebe08643f9806510be17442af85870b121fbc89d8d491c0236946c6824308321a3c318887b0f2618b470147ef80ca157c42f85d11a6a35c46b78d671aca090c20c868f0c621f443ee87ef08b232d23f7c29925090a9e3c886930a56157c00780650b0a17bc2d385a50bee17d40eb885f0f7a49ec0ac82a71ade359c878805b003e01cc3f08cb5006a4a143e987ef1aca029c3c68127263a35d23f7c75f043218ec16787ee854f01943af85870432162489d82a70fe718ec16780ad0fdf0f8c15a42a78bea3694199858524f605642d185a11b1a) (ReplayFast.packedGroup 6 0x183c0b5852b0abe34d40e985d50f5e35a414b83251ada0f2494943258c1e05ac007921719b90bee307816b0a56157c69a81d30baa090c051841701421d643b18d7d064a1c346b4829705f50c9698e8d751afa1a343af8587043216142c48391034e28f48948a3f146e2844375834f077a1ad46b58d6707c6285c44c8a1b247621e438b83d10ffa11bc331863283a7074c3e08d7c83a708743b187af1ad20e3419288b082d7028c3078411083235b42e983c9085a20843d481d31afa129434484dd16120c840b586eb0d9a17ac69a833d1ad204fc65a87e1252d05ae20884191ada174c05184dd161212940e98d7d0c1e0f2421688190f2605ac6ba85870b0a497c1ca8c7b09be32021cac21d0ec61c0c6b4838d072a147450b44dd82d635d425286951ace074c6be80a3083235b430783c90ba610b440c8793043a1d8c0bf84fb22521bac381925f1ad20e3414b83a11a6a0d545cf44a583a635f420c8d6d0c1e0f242e9842d10421eec40b884902d635d4208821d0b061d8c2c284e909ba2c240a3817f039e12948948d770e0615c46b4838d0d8249545cf44dd883235b430783c90ba610b440b8849082205ac6ba84e910421eec2c1858509f6050c0e784a509ba15c46bb44fb83a635f405184191ada183c1e485d3085a20643c9817f22521bac381925f075a35a226ec4191ada183c1e485d3085a205c424841102d635d427481d31afa12943a18d76894b160c2a785531891074e20c8d6d0c1e0f242e9842d103a223c0b58d7508221a342528b0903a61ad2252c3471ad510660b58d75027a028c2c285891ae64cec6b884a318be148c6bb9217214905ae09e80a3043a161c3b185850b12183c21184dd21d20e3c20c8d6d08be35cc991911109ea03b42e08025072212246b884a318ba2f9436b816b0ffe140a20cc5870b0a108c8748d670822160c30785d307924c8c8888d7d0d120cd48b28b090dd64bc2208c5870b0a04940918d752636359a1e4c0410086157c69a42a786920d0c6f18331067a0c8492d8d6d1b76368c1bc8703035e0f220ebc4c1165504fe2c185870e0606bc28f4023809201c4011411f8bd6092c26e8765043a08643b1804900e209c4011c87501ce0e2c09d80230da1041e2c1821304321614938801081db1d642c185870ec644dc3fc40a3814604fc07685d3054e015c2e7843081db028c09f8525054e10540768829117e20643c980a10b06161c083851f0dd60a7c8864107882a03b441488bf10421eec30780a3027e157c08f803302fe2c240a1832103ae217c1a3810683af183c051813f0abe17ac134804f0f7a0764083419f86b609a209fc5870b12067a051c0ed10521d643b1860f0baa0a640518881027e217c0eb800f0f7a1e443f7870d05f71bc459b41d78d1a00d408f834904ba49843ec817f111e4d3c35a413f81da20a414c860f027e14ac3d787ef16221044083413f81da20a414c811f212e1fbc0eb80ed10520a6408f80350baa49841a181068147028c991885e8147161c2c2842321d2028c0768829006a028419984f5222200842dd90f1027d0a9e2c385891271047e0928123023e220435380a283af05fc153415986f20f12076c4591c0611640ac87650eb2183c343867d1b9e03b46a482710fde0a7495d40ed81da0c8422c8dcf0cfa02842ea829305824a0c12c40ed88b2373c33e87590c1e1d943438d6f02b203b42dc80a124a235242ea81d705260b043de85ab1c020bec295803f06860a9217dc4190486161c2c28589263a220417d8bc717a22f4c12c846f09be48da17dc32b066e028c25287ee854b028407741d781da16ec30785d5001e047c0c1c03f058d047e2c38585023e049427d888082b303b42de885f030611640ac41838b0e1614346868f110243a4051415982b235241218d6f00e2217c2e880ed0b7e16f42dd85b90142183c17d8183001e14ac14987bd008e20f415285ab1102380420d88790c623634056802d025a075c051418382b2352442f8349007e060a17dc5d1102e0bec01f845f085a379a17dc7d31ade174407685bb0c1e14ac14982a504ba010c17d42a586660cfc05187ef06f241c20acc85f0ba203b42d7860f0abe01248cf80e7064205643f7834d01461a3c091845f1b9e379c02082a5102e10b2152c7ed060a0f441668d8c82b3183c42f87590ec60e443868158844f0e2c4f841598de2183c2af813d042608641668159224607d20accdcf0ebe08641f2829d15f903b63ac87630c1e4d2c6b7824d00e203b4051933302b222043f782271a92157c024912510ea217c38683410de21a344d38309061614142e886b51bce226420e85ed21f21f8c01685cd056e02641558629054a3632282c68d0ba601048b2422781da028c0ac87ef26961bbc9a5822705f7117c6f3422781da028c0ac87ef052e17549a5804304ba1f6c40f82270f7a4cac9878e00844f010c9a585850b122ecc86c8e010916380a076d34b1ade01c410e876305fe03b41c5827883af0bfc12480ad0c86380420c875f0432373c1f182c104b21f4c43c8629059e0ad2076d34b1ade449407681d71a9209c442f833504e2217c2e8822684e30d6c92842279ade1a3c43f87f5103e117c8b98de683af03b401f83310307028409fce0301df1754149862d23da0972076c60f001e1e443de40a18c1e17bc2fb85f501da)))) (q (q (q (ReplayFast.packedGroup 6 0x35e230bc043085d184e1068217023518462fa85f71f6517ee16082b91f9117c600d801d0cc917b62e988ae8b5701448ca45a7a4660a3c14e8e6a8b4b2c6c2638b208ae714d42434563808e06940af45558bf617f43b3452f8d3a0d44366452d8daa0dd2282c56723c1140e05680a905bd12b62ca91b1095913f60e0854289f71d843ae86a90cc9137e03b822089bb0a6c91940f3847603cc11044a78bee09ba252c4a506620d247f344a59e7a0ccc78a444188823fa41a48f1688830ccc1988f408823093420f860b21a10f662a7859287932a6c5d7814114410c9633685cc85f71a7436342c7816e14e424342a7815a0ad20edc58517b5074e120811a833f08a48f341818eea48a20acce250c8636720a2c68f0605050e1a483351a71047e16780e08047183c0118692820f00fc84c825c8047008c08f81071a8a00fc05180a11bda480c65f82a701dd041e0a28143006617a492d811f020e4c8c0ac8e271aa604942ea921719ee0b1c6ea41598146087c109905b022e0564251933b0eca1d642c1860f19ea042c4e984c50d0e129a0acc0a10b0616249738c61138e1e3c08584d11106336c2ea8618828b183c30b41438c1e185c991925b199217a42188051195a026c99d8ccb03b6331208fc21f0b06084c2c4860f0abe04f408f925b10f644dc98b8143028a331c08e867d13aa318c2638c82828b183c2af81891b82087c109811d0cfa043c4ea4143843e084c521811d14420bdc4b6411f8c1e157c09e810700464c8c0b580a31be2049408f8cbf0066050c6dd818925221e943db8145067237320a1c55f033e013c676813d042608646e681f503b22972083c023264605ac0a190eb020e37c408f829f197d041e875860f0abe1d7c10e85830b0e084c10c876324b643fc43d8355226e0e2c1f1851f0d82041c0fc8159054232ec6658a1d03ba0e8454441598b0616146db8dc503ba4c2455b41438046050c0ac860f001e14ac3d781d319c905660118159052649c46a2415982b2175414c803f2646060492d8df11b9a33b409282c683033324092841082b3084c10c813d03ea087c6a28d4119b6496c0ec8cb3022e4cfc6a94143852e0a846a2925b1965008e30785d305f60f240a18023052e05646a08cdb001e00e40ec8125067245c20acc2a10ba6183c2af8041024a10b440b88210fda1eec0ac832524a221d41908da10882338a011c14307220f2417d85d3264605ac1268765043a08643b1860f07b2157c2f5813d008204940c0842d10421eec011832599760c9465643d982860f2417d860f0d26174c0208125085a20843dd87dd0832350466d8325867211020c0c0370146174c956929082b3049434a832716120e8418141438792183c0c087af0a560494381815905f605ac19280410ba610b441087bb05260f64138835b079a05fc5848143094a0a7c65d44a583b20cb4671441199760b1c65643d999b635041138440830305641e482fb0ba6183c672800f0072049421688210f76060469d8db703b2051c1909251053e32e20c0c29302b30bec2e9818100860564672842d10421f7425741598302010c17d85d302d6183c38187af0a5610b441087dd04ba0c8419884af02b2338a0c0c2fb0146174c307818119b633942af8271008232b4216882110321ea43c9841083030f242e9860f001e00e4092842d10421eec0c08d3b07b232e492883211b6e11060ec814687b302842e9860f001e00e421688190f26186c375813d00fe44dc8944181814602842e9860f001e00e421688190f26186c30c877310421ea440b88490f1e0f2409286ab0af20f6464e813f1966018c973929708824aa43308181030a13f491480eb114622ac3e6887d0a5e1a4427443d9814602842e9860f001e00e421688190f26186c30c88210f52205c1e481250d56105c1388411193212943b985870af216245948b2f0cc213f41ec9228894b212434884e90e2a240c43c44118142186c3759325252d0f2617d80a30ba64c8c35580a10c1e33ec0078039085a205c41088190f1e1ea43ee87930792370c208861b0c321dcc2578d5704e233240319297088248e4914846f90a6228a208d32308220a4c6ab441184e20a7c66443c98c1e003c01c80a30ba610b441087dd0f521eec20882970542355c1e48cc8882300e49488cc90832355c1e4d25110ea0c846ec8dad03b242ea17dc0a326460bec41d804108220f2220cc33d04b910462e9842d10321e4c14e92b51c4d0f2605182fb107601042e9842d10321e4c99180a11b860f2466482711aae18b471343c98ba610b440c879310421ea440b878f053e4adc71342fb8c1e1a4c89182fb07921ec46ad43c98b0a49ec1cac7311a990bee8918395052601042e9842d10321e4c40e886710421f743dd816b0142161430d86eb24f6178c1e482270d3a1b24395874305f60cf41a181591b6d0bee6a68d5b05f6148c2488562879304940a3825d039e052417d43958c1e1a4c19091230ba60104092842d10421eec3ee8147039e05241ca825d05f5067e2f5819e872b0a4c17d432586f20d441e242fb9ab607746a04227844e34e41a18da0844f0cc41968d4083a705ac10f821d0ec60a7c1498cb91a7617ac038887521ba089a0b5c60f02d614ac0078cdd0abe34d40e9931d1aea17541928d7d05f61a340bf92171ada0f249a79164864b) (ReplayFast.packedGroup 6 0xfa41fd83fd1529303e1078ca4974f28941128a9c945f28bc5d38c1d0982304a5d3c4c50996303a43ec3fd10f92a0e6be8a8307da2e9a6bec3fb07d22a4a6bcc63d090935d63b28d73815602a411045a58b4a262c25f89889ae31194289844e9adf08349034d6d804a056a2fdc5fb1eee0aec7ac4d6b922a0d9a651c3b70ab2240a2b5c56b248928661078ca2836f153c0db8a189ad315648c94d678d3604bc1b341e18ab207826b2c30f20bd357e35f86a89a5f0ba417688fe9a4f093c12682512409347628f866f8ec205ec337922d083e44241268251071d19be33786730ec2108c48a9109049a0e3a686c7430cb52f5e1dd8bd69a0708d4263859699f7118c08c485d8b021e9438b885c999f0ea44d34cc7a4360e2a65ac75d0eae1d12654d0db01ce012408c4ca7905a147a652c21b0239328e10d811a99430edc91086af25ad327e8bc8592993706fc64cc30707c5322612682510711217642e888c864b19c41924c85861e0f8a640c76518cf04ac0ad4c5f809a056a61ec30b0711129e253879e922b094421186a70b99244e48989150b9930e6185838a97b703d48d94bd78616453a5e2c66b17292ef63378656973f093c126887e8deb1b4c37a4b958cde169e0c9865689bb13742d340c5818a067a5c7c23707f62f125c5c547042a14325bfc23b01c92df69079248929b0edc4a64b71852609ec73a4b6d82ce1dbc8ec4b4b880629ca57ccaf91f2e09ec7dd4af985260a1c7a54adb853e0a141488f4e949b15a48d441e58282079250ecb7f0a1e2df20c9c66b032525260bd838e83cb101c0f245a58b1613342d248c39272475a458cab902822f3244dc16715f1225e2208b9f112e3e7a252c4a51f323c0c19a8f60912f0cd41a48f628327225c0c98b8f05ca2cd244bc193185122062ad84031205064e5eb87ff0cea064c44b85dd0bc61d5c32f876116da02544a4888111621c3428b851107222dcc2628bbc91032b341dc86150cbe229c5b9889b0a1e13045b886d31101229e262887b84622d2a340c39f114d064e3ff826717b61a043ff80f50cea064c1728b2d05ca2cfc11b85dd0bc645a408e823b14c20ffc43d8a1d118521ee3ab876107222934386887a83271a0433a8b8b172a064c56d4c37860e2fea0c9c5e70bba064c5e44bdb8ffe099c3408675145e1a0458a85e70bba2f225e9c30717a62fea5e4cbc9053e0a4c73346818d022f5e17682f315a52f4e10a838e97a305942964681912e1ffc13385dd0bc61d843ab86810e1a0e4433a8b6d0cbe2dcc26285110a3a2ef65668b7316e225243bc81670462476414f8b4a912f0ba458846818ffe099c33a85e30cbe2b344588b6d16e618543b984c50d02225c43981770cea2db4262875d0eae2ef42a4874497933e5c1488e90978b15648cc86b0977b1de42c84b9f88823c1a440c77311012d7e2b2854494cf299c2018b5e970f17d48f74b8180c622fc9584b5387b608825a5c77910e2165a5a2c03524f92cbe3be91d888d308bc0a083fb08d2063a594c13504412bf60e581c309f11bbe377825a8323064484886f2933b05ec1c6471580861c52377c6ef0fa517e62fc92f8912708fc04a88a88e2b493430b4201836e2f5c8dc4193897e2e020c7c1930402063a0f2c55b0e2a434c0f247ff9142224c56d87ff13392bc689d90e305b52ace04a88ba85070a741418f4e894f41ec2534ab19322262c544c4c5131d293e5968a1d167d29364fd83b71629291e03c8278947f28fc74082871cd928fe14f82851f4d230614d82831cb921ee43d82e505d230da450c8a111820bb41778986945f305461984bf183d28ae0e583e6943b12fc5914a1b9cba0a1c73547a18f42022a4cbc079132d24e607c8938831717dc0c587df0c3122ae3bb822f115527864e689e1097e270a461cb3f11862c52450c8a1118226424ebc76b0d5e1bca4e8c07100de0e3a4e4c4bf1299271e0b291d8932f0dfc13c48aba45e493c2094377914622ac3fd881306ee0804209494d845e230a4a4c9ed05e6280a49cc0ad05b524c68bd85968fc708dc46146ef8fc61bba481d14d218e1ac2461c77d23461ac245fd117010922c65bb82f315b922a607a8114914f1b5437a4891806e2242450c2eb05ce2c52449c893132e0bcc4bf489b96d60bcc567489385ea0bdc5664891810a1e8445748818d021bd4452889090ff03d416d487190e2224c340487d8d5e0eac7fb487b968a0bb458b485f90be21ec1fe83e916d121ee5b083f316f121e607080e501ea21d611d811c90c702b4070416183e605823fcc6d50ff61fe242fcb5525922d2a3f2c03700c2062c3f2808490b301140704857847607d2429c2e5182920f62fb86191106222483d881f210210ba41dc83b05ca30e42048a9e90772d1c2008b149053284c21748159632102452c4145824605123ffc2f116e91fe645186f28feb018496088168fe7093472d47ef8d2a4b4a368d24b0da11f8611891f88e4f1d74393431384a20c4a3e6c04312611f26020932a8f83174c94a43d984560f621b9c5d506e5106601f84188f7b00f499547b78ba645ca3d2c1b9239d1e463ba88c28c2f176c30b425f806a097a3a8c0431ca113be36f84ee8e2b08ac8f24415882a22fa377c247114d090e12188a08d631df440a46918092439a066c13d0199198e07b90a88c67161483b416b82d6)) (q (ReplayFast.packedGroup 6 0xb6445e4a4f82722f141b48363025a2b6c0488095236e056a4a6c4631fd1250624e84971da124de1d98a34925f012427f41398cd604e2496ca2f05ca075a486c90d14b5248660a8bf907da2aaa486cb0307da2c32362c6c10eba1d943ab86c5136924067dc91088333066411042d9945e075c16c82f3126d0b6616c81d691f7177432b48eb89223bc2453c5530ab231fa0e6c5db00864a2a09cc1cd02721ae612090f48a6f3aac2458ea883cf010c93b413995b606bc3b081e702721b04486437b8bae01048b186b882730dec28881e715b607343098091035e18d43ae875722ea19cc33a80f5023608ec29b8651059a1d1484581388a6f19d48ba875d0eae13fc3a2908b1b1615ba1bdc1e715b6073450c861308c606bc3b083cb071e0d341a78857061609443b08bd30cbe19cc33a8bc51c5614dc33788a715f20b661798941097e257a0f3cadb039a28643098459012206bc3ae87650eae1d844da8379077a0b64362823b03ce19441bd87448cdf23ac0eb88fa8a6f24dc48082f312410dee28f90910ade13b433741e789fe0d9c6c0909083af293c58d84cb03ad073656d91230226044402281af0eae079c28b859d235a15941e58743190207341b3837b1ae9079e56d808d224606bc29b86c10a220ef40f3817d02522d920f3cadb0222044c4968045035e079c1edc2cf22e9079e56d8113022214dc360892d224606bc56d811302221d94110804522ea230c1ed81e68a6f2b6c088811308b224b40d783cb0a6e05ec28f45378ec20f2c486875d0eae0e3c18585370e8924b68918045035e1d743b28757136a18144cb8379077a08846ba892d0b3a46b42b28743039924b61de91230d8a079e1b381e719011b1636286bf1a391eb642087ac923f0e7c57b48f99abe30ec14c827f1f7922f645e865f0ec20e2c47f8353114e215c17988f912bd229e49788a70c2a24b247cc2f30fc6247c1f688f88a6f0f2c3b0907b2122147c29b8e0e921b0d4483d48ff8ec223fa45ec761117622f447fcc39071a181488c48fb921a23fc48488f5129a23ea84bd1311c1e0d82438c77910e21652848c3cb210348b428f507b8796252428f4e558baa018c5f94e4b9caa0a2c7254b25959a2b741cf8ac895eb2c94586839f15e93a4e56689ed076e2b7258dcb21098a2c6a539c507027527ae53989ea95f72c4c57d839f16812dd6053928096c7474c23548ed91da2dd2538cb6f14e20fb45b14e5d87a21fba382c70525ed357e7398e6905023a4a56dcadb023130ee7cd828d1e992dc66258c49098a30ea56dc66b1abd286e56d8b711435357e5ca8651059e357c90b8e5d10fd357e5ca91231abe0da41b1812d01b2035c8b5815aa0ef11ac2ed80432411357e90b8d5e84af0a4412b4d5f972a0b3c328887f0c0a357c38586269e9f27d459283b7161939d61da83a316ad2c260928b089cbb1b0484686bf049a1814715841f08c92a461b48a9106c50a5e1b4837906cd09f67a7827d1cd639741458e6084fb41dc14b827d1ce941de83b8e809e9f41ec1508289052a3d3a6afcd5f08c941ee83d8f43051a3db283dc29904fe3e9a83bc2811cd9419614091ee9f7700dc84e4d5f8cea1814126875d0ec2107c57890732212141c1858d5e8fcb0a343f24e1984fe38626ccc50d0a3d35ae34686b682731d0c2b781390a8e056c6b541398e8615bc2a3812f02720d9a0e6c76519020d9c1b48d9907960c1c1bd81cc9e97401c7d2828d1cf919b633690cb186539c67388fbb051a0a647a54fbb9f2e09fc7dd4e1980c22fce01a90b304b91e8645780370f412e9e1288e1896cf010484e4a938d4e383a53ac035011527ae53a8a9c925327ac4944a7597e60fd45b949e78a9e311a494c9e7174d14de3b2817b0a6e48b2491c765026613d2476cb6714ea0fac54948a7924623b449688a71251417e3ae87611abd415e2ed871496cb04c41b34a91825a056a539cb6515220fac5394fe98eae1d847f3c6c10e192d9e1ff83ed16cd2d961ff83ed16c907360e68220981b303424b848d20253036811848b203127ae4f3822f045227aa562cac507de100c5484ac5981a0fb45624fb985520c3c50a4fb3863e0d9a7b1c6730d7e38aa7a0c12f0d513c5e1548c649d23124c8014e5ba5da15b2296c97513710f5e2968207840e0f5a6b4c2351ad1201e3b883ef0f4a201c9244d69818235a24a6c3ed129939468828ed1021239f2722c24f04960b4a4d0c9b9080e268271ed057245925d64ba897707f226aa71ac6bf06cd2a861f883f31541275e2b391a892eb0fbc20189748817130c63742338d5e1dac11983ab08164b0c91448a39146275a4e4c3b7139138ae31a8e218ca2173270ccd9900592e3e3be8b8e9c1f04e427c4e0782a630124d4c19f241636324b9c9a907fa100c4b949a992fa0fec4d44df9841a16726efc01b004e037a6eac01524f1371e0a781f497171d743b08b8a8403100c1004b7d8ab62df26e1c307038d36fe2f186529b631afc18583629b331d940988b289b1b1ddc2094c35953a2fcc1fc8c3497fb2ff455783ef15192ff644083ed17f9362e3ae85470a8a13dc3a183671b0304bc0ad4d7d8a0e1192652c603089d30ce07b908695072a0c5d88bf507e22a7a60ec7750eee30ca609ce8f1f2a020c7dc4257806a42cc12b49e7846e08ac11889e6822b08ec06c8114952b) (ReplayFast.packedGroup 6 0x65667c819519a9090e68f92731a49065696e8cf2825f173c666812f1c76125c0878690825f173c01b883f1c66026405bc5810afa15ec29a8e1f091622bc40b88191046210423a84d509a6027c05381030cee34046cb82cf01c615a40bb405b80b6001204cc57d0afe15ec63a850f18fd016e2e784e5008620fc41587a302c217742728617102e1e3c41087dd0b0215fc1218d2d0132016c039843d1c1902662e78043107e38cc09780470c2e20744338817104616dc2da85810afa15e42bd8875005a38ec04c84751c3e02dc0598561032a073c6c0424385de090a43ac5b70b6a16cc2c0857d008e04bc898802d0a6a026423a8e1e9057125c41544e58bba1392415c499091620aa41fc42d225e138a415c5b10bba340471d8e1f24e638ca271c57d0afe1a3427146918b0215ec26a85399036109a272c5e71ab910ee02290cb096602bc29c82210226037a002c43b000a34c42be857f105637ec0208499092e122c6828e3f1c4618e486780af24e638dc09284e50f2e207421685d30bb6390c6b082d1009e1a44070887501c920ae22e845f19a2390c2288c671c2220ac2f280630f5210c429280511ac2341414c810b1f7117b631c8572887710ec2f688871c8510ee2f68e43107e1e3c70c8e11087611446fd4847810a1ea442345ed9af633442c0857b0bda209c421810f09a917b66bd8cd1087637ec2c0857f0bd935ee21d8dfb1af611847214d7b9af620fc3c7843b1bf6386422a8e109c3316042bf92749af7221c2318e42910f15ec2c08d7a8877001469880410b0215fc2bd88870c2e10bc6b0859f0ba6390c22b84631c223344891843b1a0a209c085884309a9221e2c0857f0af6205c40c878f1082134c33e8e4308ae118c4434de1885e20646d9c8411af5366e04f84748bdb114c2f64d7b8cfa134a633c57f08be114466892631c2130d6097802c910f33442f6ce1100c610f2002c00522b237ea041c843110d00162c0857f000a35842ed85ed19a2020c7088063087a1e3c40b88af0932125c2458d051c7e388c02681f3015e0a447d34083800a35842f68cd10106043c3d14083800a35842f68cd1010635ec03e841f049a010c2ed8499092e122c6828e3f1c4601340f980af24f646540168535056e0b3c0968e371bc2366c72e8db28f4716042bd87a28bdb00146b085810af617b46828499021a1e8e30b881b09a917b60028d610bb616042bd85ed0c2e058440c884109aa0bbc17a87148bdb011c2bc8497091638fc71181f324f618e405790cf0a72037c07b8113032a319a275c4d910861f5a0b0c5810af630d2002c5810afa15fc2bd824b00a61e8c68281611c32390c2e985ed19a219f4269883f10821e3c4118849103210bc0018005001211d47088e23083e01cc057802d025e04b471b8db30d2a13aa2f6ce191c860a7c2f64e198f46341402982d121cd1e8e029810d007a12642c0857b09aa211c3da84ff056e0b349478d9a8bdb014c01b85810af6043c3d180850016448c682849909aa211c42087b51032032c2f682b721ce390a0b0c053092e122c0b047a380a616042bd87a31086135424c8497091634140b0ce3f1c460b440f991948107176c13f8061021e3864041889106420adc16184971a0a058471f43038d2a0c0a7dcc03101093e9e01a80e501be0adc08190b49ebf1de42ca4f4f8dba1d9a439c26d05c108b632391c8810308b404090948cdf1e248cd86b910e641d413385030cde3c4e31d865a9c5702e497a4e218f1219a42ce82110975383e0c990749b17006496a4d759aea0d241998f129aeb3c0419a8f5e987319ac8478c3905b935964ab89550d5e245a07cc01f01f209e48474c3ba11630ec2424d5f8d461a7c3b34d1d8dbe1d9c351850c9a07313c5dc86af1899320697b908b187703e416f4c3981f20ad261ac6171036134a610c60104f1206e421881a983b1a6434b876697f3053c0ab915297df0f8c09d87290e4613ca439d19b059e1ae236dc80d1022215443992431a064ac483f88848db31b6c36c85cc97c719247104bdd8f0a455c36c86bb0e192f5e221921e90eb03dc43a471b8f021c6c3b3871d219513c63348781047646ba045c4f10a8d02260458001011111a61d4846897a7181c3b34bd182a2052c8a98221037a47725b2d24b005a454c03882e096bf09ec1478fa685c709341714b1b82a607f242bc69b09e520262d785b90ca90dd6108821701b2215c6e38157247d081e40688090ffa200410383749607008c0324af5979a2ebc17b89a494af0fbc52b4a9995322fbc1fc8c2095b7296458c83f91601293e5628c34855f0abc8934a4d8ee63072522c71d16bd26761d28bd086e700d41b9494d8dc22f5a49bc7231ac923fe38e8a4c89df1b9c4ce417582ea13ba45ecaf511fe22f460b48ff87360ed45f148bd87462f72337c0450cdd1b163a183688cdf46b407243db87660ed452242d99e9e0b6449b8c1685b30ed41dc8a1e82732b6c04a82d90eae1d0c8c686c501222f1409c82cd22e904e656d809505b204e44a687570e86463428f86c508b21afc5e286510eba1d841ed82d31c8a184c50c850d0846425c192908b0a890f6e5e28adb012202541ed42d9978a293c1668adb012202548ba813915b6024404a894d224628643ae8bc5059a184c1f2864f0eca1d5c4da90f511fe19d48db82410cde))) (q (q (ReplayFast.packedGroup 6 0x79e283921e81df01cc001857f0af606540778c51243e115c2288e3b092e37da077c19500b603bc3c487830afa15fc63a847d0ca503be28c851700e6000c2bf918d18f6308c51e89cf076e043c077409981ee12ea039c073013206562c0857f18b902660028003013214d490f816188a2116422b8ccd1bee38cc01b85d7107d04be31c848681df1d3c10282090e92424a063c76109621432059c3a5105a2faa041c0171ad901ce28785810af62f5c630405780a6039a00dc57d0afe31d2001c01b0005012e31c85cc8037016c002801b0862005c02880550096015c03984510106138c05985f51c321e3c441862d19b235546ac848f0bda352a059ce0919de381424785ed1bfd020e428884b0fba209470c84e51a3604bc6a3401b80b610c4002805100aa012c02b801b00e6126c66c8cab02c204ba00dccd5093601ca001c083000a174400d8003016603bc24c8497018e0b44057819505a20adc15f8d5903ce376a15fc2d10c720adc93985611aaa079e1a281e6832b17442c0857b107e138c01780430082212c6ac8d09108207cc33e84eb01bd031e00180b30ba233f40ca8cf9107e138c01b80c71095065629a809881df00142e885810af619f40ca40038ba216042bd848b1bc2122c2c0857d0af6000c23a8db3105d031e25c88251c3102ce2e880b319e6126401e80c7103610ba059c2b705a2352c6e8834520ed006e00285d100b603bc24c8497091602cc00d84f90c7637442e88d8f057e385c239847b085a205c3c784f71c32141c6ff447b808601046a5880b1a3d11ce6c78da7210a0f442bf857b1806143c60042bf907e138c021804110a2352c68f87f7101641f46d3401b8ba215e4210863924f6433c32b865b0cd21e0426c801b005e20fc38d84f3057e357c2e68607243d0afe2bf857b08f638ba059c57919e633f431c86570cb61e04395873b19ce02cc15f847309ab19ac3b344738d121a7c3508cf919c20cbc27186b7109e227a059c7810af215fc2bd86670ece181c3718473097602cc243847b8aca31da239c5810afe15ec240856518d50afe210913d0b9a337c013824b04a215cc66c8ce119f2010c15f8e5c81df016c00285810afe15ec077847b0a72135426981030cee195c5de86290c721a440718473017e2a8c9098aa68d2315f42bd91ad11fe314a239c5d10b0215f467984731046205c21345398ba214e226cd195015e433c27880e0897333bc22c8caa88f700142e885810af605dc33b81958a72134a041c60f00b60654675808308f603bc1628dca88f7123c6f48639087b195c12cc65b0f02090e5e286868107065467580831bca38644138843018f16042bd867d021a1362041c19519d600142e8805b08b232f433e82430106350c37880c71b7243b468b4195800a174423d82b705a2350c6e583450cfa0a4c21e8259032a32f223dc05b097211ec27cc6570cb61e04307917c88f716042be857b0c5218dc31c863b1bd23624053847b105e20944208e191bca1a4427c80e28d231b7c47f86908dbf16042be857f0af632342218c6c8d2316042bd8dcb18ca1a442218b8918e20fdc5ff46918afe15ec6058b9307ee324a25cc05b0b0215f434886290b7218dc31a86390c7637a46c480a708f620bc4128e191bca12e44eb80988973038c91184b90a1e113a348c5810afa15fc32b865b235a038c922850f0aca31a493d8669097113ce32b865b0cd21e0438e87670dbe4bea063c0390b0215ec15b82cd1b12372c33e810d013a076426c87ad018d13ae08184d8810716042bd810f053e1364041861e89cb1144660443d8b0215ec08784eb04bd10ee010815a82c31f4c3c78e1908a233ba02dc5e5000a016c0b042438b0215ec33e84af021a13aa0b0cdcb0bce350c1a28161197a17746fb85cf05260b0412c81958fa61e3c70c84591bc9058608785dd1bee179c6a183730fb621142c0857b09c903be2bf857b143901ce2bd81290a1e312202dc00500b601cc2d985b10b9e179c0b08499092e122c6ac8e1b19fa010c867883f1c5e487c92e8d29069203ba0b0c5cf084e205c3c78e190bce06540b08d46832b173c2f3843d02c23554271912f084d04be1a48372825315fc622407380b600142d985cf032a01cc24c803d107e10bc40b878f1046386409785e71aaa351c6a585350a0e13ca039c19500b600142e782430d2220fc271802f006e01044258797104a207470c84270916179c2db85b50b6215e46588d091a8e352c03981f3015e433c016812908751a4602d8195048616c42e785810afa179c6aa92731a96122c21e8d471c32209c3c78831102e11d4001842e887b15fc2838c448487179c66c419580b600142d985b10b9e010c41f843d02c2122c1218345069206542b0cdd124e6375a121c243056e173c0f344f98206139633e84d88487058424585cf008620fc2d884e502ee158427c80e303e6090c1a4804301df1f3407744f98b9e010c41f85b30b6233e467985730a6a009427c45618cee173c02185810af6040c2b044e582c2122c02185cf0b0215ec27281030cfa158626c8841103210b2272c5cf008620fc2d984e519e6385c0718d8b0ad213e2272c5cf008620fc2d884e519f2339c29a83451c56337c15f81e689cb49cc865863301c5058633e8160887b126408687a2825f16042be8d9a80b7001402d85dd025d) (ReplayFast.packedGroup 6 0x1b6a0c1caa5189e156c6244001830600046ad81a3125e332a0c1c0011ab6060c066855f00ca38a43b2821f0eb2084c10c86870cfa0b4408d8cff03ee377408681d912f5068e0008d5b0306157c019844500fe0c940328e290eca087c3ac82130b0a1624343811d0cfa0a7c08789cd11c2239404289dd0f3e1e34238844c830738a41eb8cff021a0dd46fa803d0346114c41087b503060b146ee445386ea37d41eb8cff007a068c21443d78002448c6ad41a39c5212640d18cfe86eb4c3c70e921708a6382c71484a3043e084c2c48cff091e046c23085311995097e3b2821f10e5029616684fe80d7091c04e878c800301ac03285d50b5a000433e8e2880d701ac22e8df4800302940358df5087238741ba80a10c32220c445878f0fba096c12f8001199611547058885094638a2035c0a500d6068c714406b80d6332c2ed837505221c520d1c5850b12122c0d1406b8bb6010c05283750b0a162403585ad04b61f6c40f842f21b218ba035c45b1c16176c02183751c5201ac08183d71c3a122c251842f0e2a208440c828f04f61f744208dc51aee11ac26b80710c0219dc97290cd08e50f5e21c80a480d71624052858500d6068e86c8e1c80d738a422d8e0b014a01142ed804306ea122c251842f0e2a205c410878f0fba01ac2358d7700e2180404b828f1b8a068c97283d71a55029667f803b06ea38a40528df50932176c21688210f6a04340c144739c820ccc6d7418381964a3c04f8d950c863872052c0a51996060c23085ac8307029466584731bea060c2ec925b1c81060e67f80a5199611cc6fa818308c2003a0c1c32503063772239ccff00760dd42ed825b0fb6207c3de844da61e3872052ccff00760dd41488109261e387404f80a5089a032a052c445014911362478e28888b161c2c4806100c61d1a1ebc3311b5d0e963de91611ad50e662ec88f11ad50dd61608ddc864b04940918daf266638c215fc1c5027508264fd8a6102822bba102c39906021b5438988a30ff620041eb41c98ce61d9a0c8c23b01b207ea0bcc6650d0d04a6115919c81670dd488740038166000c2c0857f0a1e3172059c003016502de0e4847a816715ec2c08c6080371e143c086c68007000c00d86fd025202cc3c084ec8167000c00d86fd016e02cc39f878a818f031c28f40b38166006c0018bd90bc61cf493540b78166006c00187890f0616645ec847d1b7d02ce15f801b02f206442be857b0afe32341c887570eaa110c28980b714962a4c059419182f2006c3ab80030d561d3c2be820504121d242bf857b057e323422185130976292c07b8191021e276a15fc17900361e0c375812909da000a0bcc01b02f215f42bf857b191a1e1c64741798a1e006c001857d0af61bf464a412980361d5c3aa80030d561a7434d812902f21e1c3c180c70eaa1d3c2be82050e9215fc6488c2f191e0afc96c857f0afa30bc1c884f3073e453c5f442bf8afa15fc20183ef157e418460441798af604a42be801b0eaa1d5c001869b0afe031c646412982f2006c3a9875700061a6c0948543042e12ec2bf857b088631da0bcc01b0ea61d5c001869b02c216cc3c4878324d504a62bf857b025231dc2cc801a82c312dc23990828253006c001869b0eae1d54063c443016f058425d401b800602dc094869b0036110c0ca401b803615f42bd8c7f08fe000c094869b0b92171c05b801b0af631242728669096212d40638c8302ea083c0bc8659099e274c0488117238e2f12094c0b7003615ec09482bf129e121c19283a508fa173437184e308990afe2118421083e0afa094c01b0afa15ec63f40b7816e006e287801b0a92000c355874f0e9a15f43a4857f18ea159463e8735116a146428b88a5147a31ec37983b71845006e287801b231a13e4222812889f315fc4e744458b3a08348c38211000615e42bf84cf128a31e43348e210bc63074222908289e715f42bf8c2f076e2922276c5e30d8d13ae0e5872907c513962bc8c1c89c7086c2bc87670886143429e84b689b3083c0fa44b9931e133c59f44b38bbe1b1a226c671089a12ea025c4210bc6012a243c5e3000511ee0e2802c88e7085c259854688db477c2094195896e421c3b0816184361432039c71d0a8d016e0e591ca8007000c039805b02c216042be857b18c2253c63f895108860e945c584ed0649058600180b78afe15ec63b40038a2e143c00d850f0afe000c62240058f0611b2001c073000a000c05b8de9092e386a05bc48b091a37ca001c0730006016c05b40058a1e159400240b7a0b61174680848f1c3d0016002819500e615fc63e8c7b0d5a058422880b682c312dc6198669139e133c63c40b78006001422b845902c237dc05b8ccc88db15946fc8a44874b12dc8418507089a085c0f38546857f2e2c25b41e78e421c942e640ef8cd2420a039c0ef0a1e01cc001857b03ce38ec15f8df7092e312215fc1e70006016c15f91511a010afe039800303ce38ec2bd849b1891079e2bd8c4901de016c00282bf092e126c1d280af08ba4bdc0f380af25ee49ec31c84210af215ec6f784e3109222644a784f305a2350c6e585d90e6611b21d2c45d19d50afe22e807301de108402d80051be6126467e863924f6433c1d2807301de0afc71743a58af215ec271894f10a213cc3ee82d1059e376c6ac8d930086225215fc639219e)) (q (ReplayFast.packedGroup 6 0x6440ca43eb8472054c0fc419591ae461c4a58181074a065409e81f90422478c014801d01c106462da85c30322196a0cac54d268e251c20f842108460fac263819487d7107c211854d268e251c916891902ca08dc3b78930874b0ecc48241818056245c8c3894b20ce07f40fd813d02a608ec11e88ef124a235c4a88181123a0e941f589570a9a1004487851507220edc1ce895512320c1c1374515883e108c9a389470a1a1d6c78b43eb97f61c7c1ab87450f020efe17b8952874b245c8c3894b0b8e10742108423072e255c61b8bfb077e2464838839d1fee3fac7f88fed1d96175c1d24397883a10841f5418183f608f44a891871296107421083970302255c1f5c54d1dc640648118493126506060fd823d12a224943be823b11ae088c7eb9187129606041e3c2eb121d06560ca893a877f108421186c106ba25541db89031fe2148c7f6439783f608f44a889250efa088c7eb918712960fac1f7890f0302255a103c919245a251a0c0c7170372107c210864f1266057e4a984cb0976421c49d402b80560074190815f03fa26dc0fd415f8302255c0af83fd1249057e2e383210b6a06043679187005600741038951047a07e40af851b1aca24d2103c5c7064216d40c086cf12ae461c4a5854d206a1dbc2a68711064209ac39b8f7b11720cfc40986b11249060619085c70b6a170c10386cd03021c7c63289cd06031d1416787810cad060619085b50b8e081c366802b063a060411c81f903f609ac0d3832883030c842da85c7040e1b344aa802b003a107c21188ef02be0ec40fe81f904d6088c11d823d128a0ca449288d712a20f1c6c6922d0302251a103c321230e252c2e3802b003a0efc48c831b243a247438b8301040e23bc0af839703f208f4492895107d21ac440190c2840f0c0428a89250a36251c1c983e912a21b5c10386b0877f0c842e3802b124a0efc18e871f18ca2734167890f139f0b9448249cd8056007488981fd136f08e40af43bf924a00ac00e83bf02be07e4482823b05e2235a470c8e1164126c68399184933f2b3456f8add10fb21f456349839736220453b497b8472325a4b7c4030a6525a62998a951755253e5918b0d05da2b3a44fc89f164525264c782f7162525164a28345066125164a28f09065e3bea4a2c32d068e3d92480c7410e761d9a478c5e310cd23967be82871e89238652d8881164d22d618383cc8fdf0fbc92447338a96156455a47158ab608ac87e42838e2a0a0c39947d38fde1f4c24987cd916a09ec3e648b59d760a4c74d42539aea094a31ac6350c6e1d9a457c3b115c922962d792a09147176c955489f8cee1eb417b898891331ffc417cbc50c0d1c96335872485eb20bc17a82f312d1225616a91fd03bd221e56782eb161922161ff897c90eb1afc94f487385e626ca433d1090b9a18ec16f4861936e264c172899e87070e0c5a948558bc61a6c00d4831906227ea428cab91852320c4408c8a909f0bcc517484b86ba0f32067d1ff0476088408d80cf02dd211631a863b234111061498440907346146bc8838907f0bcc17889c28f5b26c43d68b0c907b2cb42638b3e9073422c16e483192de0bc4513482f92ce27cc17b89fa904f27544138b3490574614845482785e230a2412c2f505ee2c4240dc40717ed202e15b80e09003126401e842e895f18b48f684ae8ff71e140bc47f7857a00f4086928e8fdf1fbc7a382871f0d1fbe149827b1f611f4e3e9829304f63eda3e9cf91050e3d223e6c2871d5d1ef649582f511a11eb617a8c148f47140c070479789862caa3c3c0f701e212123a7c68f06091d362e9883c8e93401c24c8ed48e8f3a8424c8f6a8e7f00f439ac5d30bee20a2399c7151e860a1c7b647258f021a1a38dcacf16d60bc44cc471585262d7a379c50301c907464c3839f130504860e88121028d1b7e3aa87610d0d1b6e0ef80b105c11a7e0e6861705d22d8a348c50316c9195631d82cf0ca919c614786598bb64a9a317c7431b7d18a63348ca48c0f03d417045ed8c760b3c15345c98f0a18948be45ad87462e722cac6e71291094e1298f888aff110c04c435586b60d5441645798bd6039a03ac27900ea0b7a2b9c84909d11586199834506923c42198c56106620d0c7ed45619e620cac78c453d8e52326229cce3d105914d629a899505ee2c6229ac2f305ea26e2299ca7b152a2a84545453186023f4227cc58723ed13ce8f9831e896316cc32944ab8ca22402101c4670e2e06e43d284b110c2080c41c84aa89cb0f3441644e3808e30d226ac4d514a228c42608a3889ab4ce451d44bb8a96119c25844b58dc20e341c7830b079912c62ca920d0a65121e3918c8488fb13346b443f38eda49220a1cd0b0286358a102c3f3040911ee1a783cc88e711cc6678a3488e70eac1db8a0e8607049c181447188e2441c7c64471891e12647c044618eb60f8a22ac455091e124c80a90411fbe11847c1445588aa3e048098fdd207a118601d87ee88ab00f424c8f8d209640843f78fe288a7114c7668ed109163b3a229c4531ff6123c7fc445389323a42129c2531aea3f841988f34889b177432985b90b62189a222c5c50b6e194a1ebc5c30b6a194a171c24f05c50dd63c484d4864b05cc594826f8dba0e2a0d1d2e304dd060640688a510aa1efc1db82f70eea490c0b386f503020bc491585d100c6) (ReplayFast.packedGroup 6 0x2f3c2018a8083c72ccc52e8b1111022ce20e0c827104a21cc4c641b98f5a20fc44f41b385ea20c20cfc5dd0ca50076482892505e600720c8c5d70859059613c8e7082bf470410b916c81d709e48a440c58f0a45f200ec01d12a501ce16691808057155c09440298efe3f9a00ec5c9126600744a9892505e6241200ec01d12ae193c48789cf124900764928423084201cc48e805b129603144aa85c70b6a1cac363801d005613840af893b08ce23dc2b088d709860bac487905120961abc356802903e60b4479b8f8d024a0bc4083402992aa10842118073123a016c4a580c50b8e16d439586c7003a13840af893b08ce23dc2b088d709860bac82886ad1aca08f420e91671de2054c477869520060d3c1ac8454803b0314039891d0e56108c210805b12961544014801d039e15d40d981b901be49144a9820112490316039891d12aa1dac39584230842016c4a5855112a215b401583d910da227433791b880e724cc0b280c5032201cc47b80eb129615442da85c30ca6057c4928807127506460b289550ed624cc4a8855712a22494094c7ef21ee4532062c93302ca0fe403981cf018a15d40948029003a252c0c881b30372037c0cf9245038106e621083d71de6057c1df41b381820f5c92288d6832305941fc89550ed625441158b7c818b0314389816580e6255a094c9330aba255a062c0c5083e108421181b302521d6c3b085470a7e085c2a4819102ca12f40dc86128367108421187530b3214fa094c0c50842108c09491870a8e1d740c8854902ca164c03981b3037302f42b081b9033e07063e288b707e6254a0dcc073081a25542b3894312ca16043b98661111a1f0c0cfc19f124906ce1eb92190231064649988d70a9206d4039895502ca078c3e288b712ae1dac0e04129818a08342ce80c50b0a01cc29d837507ad03160e780730aee1c448c3875b018a107c10a84230a1a06e428f40c582ca01cc4aa893312a206d43ba822b08fa2df4474407392aa03141808549040601cc0948207032104a605e892504520fb41da89a880e7080c06283010a9201cc0d9851b12aa0e5c05e89250eee0fb40948908872f064406282078c2601ca101c0c5084618cc47b41b9842e46ca0c8c1910846031431988c9124a0bc447a4191818a01cc0d9851b12aa254449988d70eea11f40b2c3ed124903164a581650f0600a400e841f084246b4062859d231a084406f9087126623dc2a988d7127603042618ef4818b06442a48165235a252c4a9893311ee057c49d87a510ca1f1c492864f018a243a0c8c5491296255420f84210ee606e40c8865f0cc212dc49d41b992aa107c2118202832324cc206885d032105960dc8165040e193c4884207840e1c5c46d4207879e00a42e182b7056a466a0b2c1b9040e24940b2914d10d6216c49987a502be24ea103c1b9124a0f3c2e385b50052170c2de864f12260ad4175919b11bd080e36986d5040d06e625d8933037206460c8893a837324941cb81b90406256c17b88da897724cc492856512760e5c0dc820312b624941798906840725442a584bf040506e63a5866112be256c11b84bf037212ea38bc2eb12491c4621084230a8e4bbc29f44e18e560f5a21ac43509c242f236bc5d30f6e17d48794593883e10842c943d98eea0f62367c23b01b222a22b3c41f08461b4c2b346b1875a0ee44d346ab876a22022b3c6d50acd1a561db89248cdf100c492420184521dec10043058d2a0c122c9c0f709790f46262866110e10c1609383d1060a1fc4880459192de25a20dbc76f036d15f609c91a08ad7176c12d4567923648b44ac4565883e108461940738842108c039415f883e10840af45618cd619ba0adc15b052d146e2b28300866315841984515870209e21e3c76105b90efe233893a874b1dd42c84397872e25843bc8962872f1dcc3ba895e860310842119302841f152c10140eb8ace03aa0e0c3f92491064633a8190832b0b3482e4191883e108425b4181842a083c0fc415f8cd212da075c1c1230d00ae47b802b12a203ac92288d7124a0bac0c0864f121d03ae0158951235a0f5a015c9250056057c46b80eb0382252c0df891d032a0f1c4ab864f077d057e075802b0382252c0df891d0e2e085c0d9841f084206444878933124a08dc3be819512ae193c0af419587de0e5a0c8c02b037e00a42e182b7056a0adc8cd819081d700ac0e0894b037e247410b81b30b6a00a42e180eb12a224940ca88d701b20ad48c08656832b1df411b8717032a24ec26384bb1265065620f8421210d03ae075924501b206464a98d2f121d03ae46b892505e22412015c92500562544075819111ae47841df4181a3c20f5a075c02b12a206042da85c301d6254c32b80d905ee235a075c029003a15ac32780e0805700ac48b83eb11de06040ca80eb123a30dc5fd8919124a0e94180877d0a290c068fd871f0b6a170c18045158d561b044aa87f90a2903ae4929187129603ac0b2c54b126503ae3be918712961c5c0dc83cf081a00ac48b83eb11de06541188165030215f42c9886b10b61e748dd851b0272235c2f680eb175224ea0b2c41f084605940b382068a37107c21080e9097a24ec2338932832b00ac48b83eb11de461c4a589570a9a065448e892507de0e944814195832a249228ac2ff060e267448c419592ae00ac48b83eb11de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe66998d630ff203323fdc14300020c9c3808a7c864f050c00085830b0a157c295800f1066336a113c2ff06420c9c19a82270ff6378a253c4a7010d1fee0a180010bd604f42c1821304321614134804f263d0c9e17f83268ff337243688d6286670c8c190847302b90c9e1918db71a2a0c9c1998d410da2157a193cd1506461ebc6db432384260e443fc832306420c9c872821d0ec61fec0d888070716200a403c7f906460c9c2f083210eca087c1328269003247049a048038dfe41b23fdc7f921d60c8a3fcc32306420c9c3fc8341067643bc68a47f986460c9c19090ef0ff234ca193c3230abe0d0419c83271606378a193c3230abe0d0419387f98672378a193c3230abe0c9c19c832104da0e446d085eb0ec608741c6869d06361fde00c82688fe71b3434e8da086bf1bfc90d432386be1fcc1c8821d0ec62c0c2ef86ff072a331c19147f38fe60e443e347f387221d8c10e826d071a0c8c1afc35f1ac60cec6a0435f867e0cdc6f14323872241a41af8d39064635023f8c33522bd1fbe3f78041006e32ba3f7cd19006632fa3e3c7c70fde344c19b8d148fdf0cf41a18db68f8f34ec68583391a811f0e2c385890bfe113a199c3331bc60cac6da47a58da20332214c041028e43ec214474b8e1649ba199c333068a36822a6cb4f16a215345aa46f58d1a1a3c6ab93331a711b561da8be68b1b00fc8324395843a084c37f912908c606c20fdc6890d1a1a3c8888dac82871b542a48213043207e43af87590f4a1d140a181fb059e44542c688350b0e44743a5826b0b0a162498686f50f5e2ee41af83948f5b4c346e9474b8a9208643d286d507d61d2a239c7ad1a15050e0a186d484ab11cc60b8a1f07622eb20a1c7a5028615243af8759042608643a281f90d2644a20fbc9c50a9a26fa0a1c54904321b541f586f517721b542a482550f8607dc0a1930f0729050e2c38585263a4ccc42b814283ef084c10c816304c603340fb47c38daa15243e1425596f6095458e47c5827a003a3e1c2130432485c8ac81f68f7b4a8c13c47ad834e34ea3d2c6f50b0616142ad8c488f3b2dec625876b85da30421cac5851aae0e546a24693827a1bfc349474b8a92288a2adcc4f0a9a311a2a7c54f155e1534554454f8a9e156c62a46d58dea161436a873793ce2a92393c5c10b66195a37ad30f0dea12342488ded261e1bd424a848d242e33da37ac6f51c2a126c90b8cf48e2f179432b471180c2018c05146f59bd6125c70a46d98d1a1a3c6f893331b451b562c18ab70b0616144538c4883530fbc4814199802e007c05a809703520662369cb83182e0bb462d46c38d861af423e46d18bc243b2273c12509cd1ab638090588c37186c932808689bf01ec26f453d839614f234ac1cb0e52490427b83e28d2308e489c81f4883b10747bf40ff81fe00b22d5c4c91511047e056811e89e3018c08788bf256913a6057805101c216ac2f286390cb613c432b4377824a13a217bc77705ee0e7c36a83768d031d643ab82210a0605b2337c76d2371187e3b087570e19187633e810f01121ea4445859f8c3e167c30e46038c062f4a336c3a7171d007600e87fa8ccb007443340cf803a033a319c01d11e1173600e91968b8f00747b144e3803a138a2e2c01d17c5079e00e81e6816f007405b4179803a05e22e1c01d16c9035600e80d48b7f00748ff45bd803a2f722dbc01d0db116d600e8bf88b2700745e84581803a4732116c01d045915ee00e8ba689f7007427d456b803a1b422b3c01d2461159600e91dc8a8f00748624541803a442229dc01d0e4d0c4e00e83128a6300748e3451b803a2312270c01d22ad130e00e8664897b007488544bb803a1fca25bc01d116512ae00e90d082df00740b7416d803a05b2016c01d005911f600e85cc88df007404886910235059e0b38b2e88ab16541e544458eba1a1a1eac771025108ae11583d4884712643fb4375808615aa0e2c58306e9022e0e2808a8007000c6a8440f803a03a48a943d58ede2df21e9c66d013108963b88ca083cb08940f24393853239521b8c3e9154106ee0dd8dc686df0e7445542f78eee1a02171cba915e108de2df85172171083e1f483930a6100f6249803d24cd03a61b880e9173e11141e984c708fa238a074c37105ee0b8c128824d049e2e7c925905d05b61d8432f875d11c603a410b8d2707ce1de4468820f05da232a107c8d1046e233c466857b041e103c128824d049e3f647e4836f1f51083e46888cf11aa11541f78e4511ce4a6446988ff041e236217bc2f708de23f217bc46f05ee11f448543d385c60934127905d127d0dc6211847d12ba2e7c46e82f7124d0dbe1e983d506de0dc485b447d849a093c82e446f849a093c82e8b9f08de238c178892a88df2e7c17987bc888b108c171846f088a2372237c42305c61344264893c88ab234446783ed118d111626288d485c7040433a82e288472e7c126824f20ba108c6ef824b0b6e171412782d30cad108e8d6844488433a8c15e8f50883f0ae41618ec0883b0cd47ae440d84a2093c50a43f3803a12aa1ecc82b10fd02ce00e80b287af316462184c518e50f3e3009124800f1a3c00386b4877f1bd42379242872f1bdc37e8766850317dc2ea82810c350c06020916e85eb010499e420787f22ed2101c5470a821c742bb420184020ff41fd8abc8403) (ReplayFast.packedGroup 6 0x4c8c9998d6300c234e2113cd53242e37b42ed870b02d2348c99281a380262c247139323266638b40308daa82b310e490b8023002605646628deb1a9a176c0d1806501421c4414c8373039a2fcc3ea84cf2519068e0ac8439198a008c6a6801308ae3804031810f04ae0b046e94159a42e008c3b287590b06161c2c481590d0e119489d8a1b03ad056690b802308ae056465f8d451bce018c009810f0e5a095a0acc4570046004c24581591966330c2ed816b8086128c21781cd104220643ee884108d61a7c17384d682b3008c293810f0916115c2c4815924fe35220acc48b00260a440e6403d804632cc65f80430079029e1b583ca813b16cc313409b9aae4c7468540879972008c69d80871b76004c1488658810f004c22e8451242e01946de8dc119ca042c1c9403380ca028414c91ee8047008c04390ef0199008e04e821d0b06161c1098023006600e60d8851e8067008c0a180010b06161401991288047021c1a98759013a050c000931d0ec6008c3af86a90e1a014c12585830b0a188c87385c50ad900ce0a9856e8047008c032809d21d60e52011c09d0c1e157c066803902860004011809b1b75008e053860f0abe0624011828d0e2200cc25340a7813a183c2af80cd0072050c17a80008073084c10e81b1004602842c185870082174c0538cb9051600e428f40a7842608740d880a10b06161c146851f0dd64434444881f082902763d28087a24601ae0a190a5000101862eb87f0807b004c65f909d19a500e63758a850859004e1958039027e00e4009832b044e0c840a18001007a32ec6598cb706861a74657812d150e32b4356800e807b00f401c8b0300ca0cac04380610f5e14aa030c0390656089c19085830b0e0d0c381851f0fe605fc2f4806100d63732043c06500722c0c146871100260cac11385830b0e34e419380330e06147c297817f0bd2021c6a2806b8f52208420a403d8072004c19582270e02177c01e852f1a7100f601c85df06561c0411383210fe614bc1a187af1a2100e600980391ac6378c1a182271b6a34cc096832b0642050c00081a7150e44a4683870b001d00e6009832b0b06161c01c8d410692345401e870b2429018601a806104fe021a01ec0131a820d2468a832b0642050c000800f19d207cc5e140398026050c0008345068e342c01c800f19b607cc199403980260d141a3832b0646160c2c384730e16147a009c227002600e499193331b6900e6009832b044e050c00080391b6a36b46d082710bd632dc01e8065160601ac04d8da280d70a34050832c807b0cac3d282271a2200cc092841b064243fc0b182691b460adc00a804f0f86338c6d281d900c600f41668d7e807b16142c4806b0f564c3401e8da88073004c19587a506421d7c10c85850b12068c05383e5007243942f090ff02c609a43f782b7002a005c00c804f0f860c749a08e130b8234cc71c8d071b3a334c6fe841700c6122409281d900d638943d5803c80731d7c10c80a707ca004c0b585250abe00e4122806502b238e46ce8cd31bfa106c0928247013a1c448c78414848b0c8498c416b8ebe086405383e500260c840ac826b1a0d056619085eb02d5029e0d1801306561e941098219014e07d412280650abe097c0ac432d8fea105217ac09b197d097e12f8b0282b3029c151832102b2341c17a931919a50bd60ec83210e2200e404f8e39024a106c87f8dfd0ba6124c20a881710420bd43c687b50f3623ca122c321059a058a0d1c01306561e941908dd91a2a378c20d81250d3a1ab419680a719d2190c6e9809f06561e9468a80131bc609c465d803300ca2c0c0508711051a09140d1432d8026378c2f583210ebe08641f2816b8fee4d02009c32b0f4a161c2c2835f26360cb42af834702d633a40538d87048e004a053c3210596098a009c5850b0e0cac3d2835f26360cb42af834702d633a46ec81250d1a106c03285d1014210d43e88377197600cc3888013014e10e46e943778b0a161c19587a506be4c6c196855f068e3764346841b00ca0c8487f919f1b9a16bc36b934b1b9d05ae2c2858706561e941af931b065a157c1a38dd9024a1a3420d80650ba20284190803902d6361c123809d086a1f3c3cc871106ed10d62c285890c621eb20b5c5850b0e0cac3d2835f26360cb42af8347064205ac87f8dcc82d716142c3832b0f4a0d7c98d832d0abe0d1c3218dd3013e00e403285d106421f240b58377a63232ea0b5c5850b0e0cac3d2835f26360cb4032871110321e4c41087a9102e16142c3832b0f4a0d7c98d832d0abe0d1c6ec8125083601942e880a106421e34122816b06f20a7c30d435f844e36841a38d10865b0c842f0832b04d200543e1804f02c643943d290ff0fde0cb41a38dd9197637346748dcf0d1a175c031842d102e208c42484e706ee106c2c28589261a0b346e98d870c62029c2498b75048e10d2196c3210bc20cac134804f02c60adc87287a521fe1fbc2c28589195e346466b85d7261a0b346908d0f014e124c254432b86460c841958dc91b6e0d141a3880286570c8c1138d9f043a1d8c1958b0304da0e3483487c70646089c6cf869d06421d8c10e832b160609b41c6831b00320c642f590790ebe086416683e486570e542ef8323044e0d7c6cf42278642089c196832b06460cbc3fc87fb100734ec2af90ef1a25)) (q (ReplayFast.packedGroup 6 0xcc420e8efe84af0eec70341458ba210b2053c7ed014e0512125c0490af1091e19a8144848b21a487d8190844f18041e78685044314ec23e86e10045087e08090a8843b0d2483b4219a0de2b844d3839f15c9000600084de8427000485f41fb8002180a0ccc001033107ce00083968393000444a41b7800218d20d8c00112f506b60008900834700041c140cf8002033a0c3c0010df105ae00081ac82d300042794159800207220a4c0010649050e0008d1c827f00042c94133800235ca095c0011abd045e0008c1c81e700047a740ed800203ca066c0010aa9032e00090ae815f00048f940a38002325a050c0010a8d026e0008132810f00048fa406b80024482034c0011369019e00084ba80cb0004851403d80024302019c0010255008e0008766802700041104011815e13a497b400f8946018c42384d6800f2b042a7400180ce0004011800e8003001c0118065000200cc01e801300860a92000c067006600442eb80012246342a000c143000207cc8918143000205246b140118872019c01e80330022004c04d80650a56157c0438d4d084e205c40e878f1046223c03480a31606128c6b1806b01961ad2034c033007a026c033855f010e109c40b878f08723534008858f00d1026e008845b08720114033803d0066004c3b280a1079e0dac06680871a923534685809b084e128c40b87ed10460c0c5ba8d391a6e04b405685c2819b1d9410f90df05bd0286008845b019a02848918d48819b448c69a40a18872448c01e8033010e353421390ab0b1d001e03380330022004c10e876319ae028466d80cd0da2439467290eb06a6341c1c58ce30bae0f3c66e836d000e032e37585008143019c01e80330022004c2c285890bb64c3423c8cf508b6122c0b58cf080d716a42d18477001610fa033c023261e019a034c4591a91019e01e8033008201940768bb310421ed42128011027e019c891892f0c560adc04f810d0195019e08b806500d60a1c64e803d0066010403280ed17662064420881d111e205c411878f0ba60284035801301462c0c2518d63087e1bd4005800d00d2019c5b386b708ea10a430a81b709a504fe019804100ca03b45d988210f6a04fc08b8d4c827f00f401984250022012489180a50c56108c6c8411780ca00f4019804101da2ecc40c8793014218b2076c03300ca174c0508041007a1264245842d10321e4c9878cf5224618b4043406b80660104035802300ca174c2164087807a00cc24585850b124c346a6406b804620643c9803d0066019405085d3256500f60198013007a1bac0438e2726464c749998e2d00d6348a043c03d0dd6004423180650142116470180330026021c716813f1606370414587c1221a354c444855f103e1eda043c03d0dd60044231803300261a345b3909d0abe010c6a9403d8066004423180650ba6160c2c385011a464bc40d140338066117c008403989a22caa019c033002211646f38ded261e37ac25185830b1200e401e8c6e807337b400884591bce4c3c6f584a3006600e467680870b12132c2318b2d224601941498d44810f16240088c41007b19f42318064807300440a18001017a118c1238478806700443b287592431008e2318011804600441478033007232fc01180130cb100e601c803300220e4490b9129195a11743e29136807300f43498038807b1bac01980110722004c3ac876319a61c3422e8cbf007a4c749998caf00d707ec5b3403d8066334c664868d007900ce0198011072201ac22e915901d901ae03580130022008c14a865880d716142c18143000215b439580330022008c14a80350026161c6fe86d90bb209743ed87d90f4e223c35986eb0de2147c032817f08ae4a5c6f340398426087400883910362008c009839522520194581852b0dd602842c6403382861ec40004023804632cc0088391043e08741098589007200cc09e8189036201ac22892172676352466d81171a9a25ac6a9406b8dd6004c6a2824500ca1bfc6b186f516cd00ce01c86eb004632cc0098d0b0066019437f845d1ac605a46a24039804632cc00883910286000410e85830b0a00e403284571a92018c0358d0b013644a422e817f1a8a354c0438d630e8629f47038570810f00dc00981430002160c2c285d7032209c440e8cdb111e07cc21b8d6a80d700441c88186807300441c8821d0b06161c10980390067008c307813d001e092c66d4011804600cc0088d4508ba056466d806b001d004601180331966021c00980110dd61c0c6b181698dea3eea008c159004600cc66d8cb3010e050c0008583042608642c28169044e019422b8d4900c609fc2eb8d630e860042113c1691a161094122817f04ad00ce0ac808702860004113803302d2429213fd12902fe09c40d18d2284e3042c24c842a806700d400986eb0e1600ca035c13d00d5097e5a6890316a1089e0ac81430002089c123c13d2149089e0ac8cad010e32bc00781a70e1644a20acc159242e32fc0118cb3002632ec11387db058211aa113c043103e48d20acc023010e056411380650142485c00985830b0e091c12587ef0a56095c14c851f0dd647ba12bcd450026050c00085830b0e161428f856d0dd61c0c395837b1ac5092e0a185290001091e0328711010e008c009817f034e1fbc2958245053242c41b94245802635142e98b091aae) (ReplayFast.packedGroup 6 0x6648a780968193003c1cb8009801e00c41628eab001239240878eaf053e19f44c8809f8e4a265420089868013003c01882c508b23a9c7578eab06ee18ec15b81cd1d4a174c0048e9b0f9a17e43ef92b48013003c1bb82d700620b1475784591d4e487c75585d311421c9434387530f0a002416282e505ce0a744dc8ea107ee10240d783cd079626ac64d897680134ad444188890f1e207c004908b1d5100c600780c90bba0ddc31d82b70062195c042c5dd01d219ac84786851872188410b831c8063003c0e58e630192082c0078f771d4600c408483771ee6487c03181d5010a1e7c3c78823031616848458f750726027c247847683173dcc0c5843e83ab003c7b98063082e3a8c018810906ee18ec2ee80e90c0211f416b82e905363d9c0ea80af02563d747bc908b0492049c7ba8393013e123c26b88430f29082e22b80c883ab177438386852289072e23180c9801e0ddc751863b056e072c0ff8e631efa34fc69e8f770017174c0188109053e19f424c88010f42224441088190016017c02e87b50fd61e4c42080c905fa167c26d8229076e3634481881103aa082a0e5c00f06ee18ec15b81cb03ff3dc40e6c5e50879072e0078f7d06ee3a8c7bb85d30cfa043424c88011032210426b84a108b2062e8458392820f15ec1f140d583160bbc3f2400f81d20adc112863b057219ac0ff85ed001e177434280d5211e085c1ee40d58d0a17742f6866b0c7603a4300822708fa021c6b781bf01c5016e2f18d0c801f08940ff80ad0bda0ae4335863b056e1c943438789001e45248479185083a085c10892990cb6038c43185b3009a07e443180451b1615b402d8d7d2235003e15c866b0d0e1e243c287530e4a08940ff80ad0bda19dc31d82c1056e0b541ca865b0b9e178c2f282c301aa041c744901b205640dc01a810f001e4a6493d84a10a42072c1f181cd092e40cc939902f0d1a10b43978817001a15ca007ce89006a40ac80d90250662122c007901e820f1c9431d865b0bca17b4335868705aa0e5406a80ad0586178c2e787890f0a095480a8e83006a13c48088399202a3a0c0878bd70636407474180e310c6073c0268f250692041c0068bf28733405494c913b2026141c02d90170ada303480c855b0a4631fa12ac7250c76196c2f285ed0cd61a1c16a80d508ca1c9431d865b0bca17b4335868705aa0e5406a80ad0586178c2d985cf0f121e143a9867706624a6493d81cb07c60b5425081cd17ae095418dd1690a3d0a967fb83491e35095602180e31b16218c0268659085a0c8441092e106361f740d181f10549073630b81cd10320c844208399020645a426b82551eb63fba1ccc88713110cc6844913b0a0e016c2b6817d039a0c846819031206a1cc4813417d981a107a06ac0ad01d201140388863005a039408981c301aa033c83080a30d0205f2161c28f0526106c7fa804500e24b9483080e483ff0ae433582250c760b0c16080e9056e0e648a48c39211e461475a82b3042e09ec20c85dd0d0a021c23e85fd0bfe07fc241833113160bac5874399857219ac112863b05860b0407482b708321774342860108fa045c057812b1dce418c770865b0e5612dc03286e1079e393c01a82910731106620c811905820b0c76f82b90e4a3b942ea8293044a18ec15b8459243e3b6c95a888311121e3c40f865b2116179476e80091db1106615c872505820b0c7728293057219ac112863b056e1a1c76f87850f121064727810f132a261c4c9898f0cb626242f185571dce1bc4481441985820b0c76f8293044a116490f85a521160cc459542b9914203d4112863b056e0ae42d382e08573089431d82b711f6089415c88a105820adc05685ed05ae03d431d91b3064e35bc08e823b083605dc5fd84190cae039491185af0bc6179402692e5203640541b48f250cfa082220ccd6f17f61c7c20d80f504ce46cc212846520e60e140d680230efe253c210857f0a3d0a9620c8497054a40b220ccf2d08323fca210d29903ae107e81484912041106e14982911d110c9e05685ed05ae03d40748045022611bc0e181c902de04c45238bfb10110ae645082c305823b9414980f51dbe074c08c8459243e075a112c2b90582107c5d492991f8e0adc112841b0cee19ac312919b0a0617ec20e8fc30bb6122c30b88210fd6216473b8291021e0c9c17e88610f420c841db817f079a3f0220dc2250bba0adc45088450cad0896160841f17524a6415c82b7083619ac8cd8503083a3f0c15c82c1044a17ea20ec05101c10896392919b0cee3f341498fc700860c9c24586170706208440c85f30bea1ea43f587931f8a167c22c8e77021e29d417e822513b1106e15b88a1108a169c8d043dd810e11f42fe80cb0cb50e5e2ee82b725fa0dda1cac5af0b7209621c9cf7509463dca1c1c5d310510dde21082bb058a3a721b9c4a31d510db67b882bb1ea50d7e7be82c51d5d062e14f85d303150d06245874c8667174c509880086633b7476d84a31dbd0cb61a08f7e86571bc4773432789160732192c13301c100262e9848b0946002421743238f0a1c7c32585b70046019433385bc863b021c23e430392da26940a08978816f02dc2a1417d826205f217ac33d06823e62152c3491e550a561ee82b4850f070c016427f83120a6c3d040ed81da488a09dc173027509c610891d084bb))) (q (q (ReplayFast.packedGroup 6 0x196c0d680cb03be3f3c7df8fc31e1a22b47e5400b8c763f0c73b8d831f9a36140058fc8817f0bac17380bf14b1029e7728e4f1db23a5c7738ec900c21a3c20a817f213a205c37580a6824f228415b82bb058a017c0d680cb03be3a547638ec31d7a3b140ee8244820f182428a405d80ba041a090c32b1dc90406232851105c5022604482bb058a3afa070c00d00060adc02790db0173064c3d1409f815e0e14007c1b708f9003600182b7001e0032044cecb057a3f02028ce7703123c32018c507040615ba010cc0d02fa4052006c003056e003400182b7125e0462006c021009e03d407490f91952098c2d881930a0646841538031228e044c2e1816f001900c60748d6f08ca01f48398567060e1182010c04f01ea32a42d785b10326265c28191a1054e00841068d6f038611ba010c0f516fe004a007c5e1195100360e18012801300842e1400380120adc001866b0a0600348a4841d001a02e415b800320ba18ec0428a1b0012423c3358503001e1c9434384650ea61e24018818b10f20e540268120806300c47be400d800602e400482b7001a0144335850310f1017e0c582e505ce041a006c009000602e400782b7001a1774300868500be038c044810105aa4a642fd836d08ae003c04f82bb1eae397c7aa848b021e49fa04fce631eea0e4c087848b1375022633580e9230219942f681bf010d017e07480f500be1992006c2b70012022407181cf000619ac28180e1009a00bc33b80b9017a003c1ca87250d0e11943b487530f1204848c0809f054618ec7318f711eee3df41648eff04b2043c2e9829f0fce178c4078f7f03224aa44108819001a1eec3f58793028e0c0417e859f076206142094121842e084408090e303f24a642838e5a813f000c33586870f121e143a980b908ca0adc1ca80090112038c28180e1009a46042f681bf20c2049c04f82eb024207c400981a3148d04860c081b10a3e2f5c283929925da309c6088c1b247a3092044c009000619ac2818677017202f400780e9056e040c07a919b108a35bc08e82a30bda0e54343846504b2088c11d853b0ed2178c07283e3005e013409381211cc63dc41648f7f1dfe1f9c0c8880f10421ea43f5808905fa06242094127a1c21372090c0030e4a049c20083ff1579017e335919b1ade021c2f6405d88022212001c003056e2262001c2b71142000c42287168007228407a81030172002405e800f056e21145ca81770cae140c16f85af0b9e17742f182a30bda1c7c0018e631ee23df41648037053e1f9c407805d17023dcc8d28d6f1eee088c11d8bfb01ca013477f805f0e8a3dec3bf84970da6305413f8d8c80bb003c33e8f768007002445080f5056e2e5416f85ed108a195c2ee85af02ee02e40078d6f023a11945fd823b0006017402f81211cd2399424b8e6682430adc0048b9502ee228442286570b5e177405c846501ea0b7c2f68d6f17f6047411d850301ca013402f8003001e04847c28f871e020a7c0cc4121856e228442286570bc6002407a8b950172047411d805d0a060394026802f0bba173c081800f0242125c5e48f030333077453041219f363e74782829f068e10549548821001a1eec3f5814707fe0bf202fc07d035a0e1413c405d95560ffc60a400380120adc5ca8503114202e407a811d04760394026802f108a195c2ee84650866088c8d982670bc6173c0bb872b001e1dac02e80031cd619f4733405d9f0619f47c3400385d2000c08181991a9e3e5c7818f990cf619e41a3819106f64aa4410881d0dda017c02e87bb111e048435b868b216d06661768a2f099619fc33e857f153a28947838f9f186210140c483bf06f5049e61684091535041e4bb8409137102e600482b7008a041c05c905d2292218a05cc0b92336044c3358503008a170c07485ed0392070c0b78131079e0f8c3a98686820f002402280e9056e049c49c81070012049c49c8198824f002415b88a1064e228422c921f056e17ec8d08845024e064c21e41cb85ea3c0a083c0f50226023446182e1005a070c3ae81068333011440541278bba18043138517125902e6335850310b100c67bb867d0c1e46144728f4512724a647ba83411ee2179420e8845087900260188cfb001100c6007835f001203d408d823b006219ac3928687229217243a980b91d46049c0c5c81507fe10045324127801e002408c84591d4e3aac751921f01ea046c11f823b0c260ddc15b82e5053a3a841e5837907c6172c1b98a98817300c433586870ea600242e491490cee046422c800f06be03d408d823f0c26040c1bb863b056e0b147bb81ff1ee617d42e984990666200414e88191ece21041e584d706f20e4c1f185ca8063002408c8459243e0234048800f06be03d408d823b0c260ddc0188ea31d563a9c33e883b01720ffc1728a6081733a8c0748c1f153e128c1fa84051d522fd45d880b917f60326186802c8063003c1af83770c760adc16281ff001e002408c8459058a3dcc2fa8f770cfa126442983328013003c01882c50012032422e8ea48193003c01882c5001217741bb863b01d2062c7248037019219ac342862108fa1a2408b812b015e3ac47568e9f0bae049c1978191102e20743f6888f0e9e0fdc35b418b801e00242ee83770c7603a415b80c90cd61a143108085044e11f489282d500e20ad405786e1002e) (ReplayFast.packedGroup 6 0xff459340078b92006c10c801b263200bc17b837305a619342e4845f08b20774309866321160b142bb84530506151489285bb06321b241948baf177e16440034205962e2bcc5808b19040a2b921b9d1b7005d006e017801b06e30b348cd432b97fa0caa00dc01b023101a61b9837080370ddc017864d0b920bdc449845f08b2023455986df03ba286433182c505060934892806923360aac2dd819100360da2162c2c508a60e1684582d286f70b247fe42c5917a0b121bbc02f01d202ca1b9cadb08060fb4585437194ca295c52c436f8aba321a1afc77108d90d56167919a840f081c5d0434186e2206a195cbed152e0fe460c43138b16489c0c142f797b617241e5427b853e0a447cd420b865640fc105426d8aae30b2017c02f04ab000c569417d82fa008a115c78104a9077e0ef8b7914d62d84113c3f90455077e4c181df170a29e45c68b6907da27220efc88114da29bc53483ef1391039608d80cf01c903e67b08f931f1a3d641828f76809f03b473082851e8500be027916b005d03b613d8291051e39b2027c095005f00bc027866b0f021a1c31080e904a900be335802e816b089c739827b1cd100be05a85dd005d02d605a81192246286c1b78003066248cc02783791ade07748cd850307c6077a05ac1dd009e02448a4919b108a02d418985ed2336013c0ee8091108a02d418980e9011a03d4067836f087a16cc2f18a190dbe077c01280ed079a45da076c091125e056a027c04f01d7000c5b740a38f0a090a027c04f0e4a188423181191ade303c07680ea809f158407c80a300060dbc8a4826d009e183c5c882f706821e4453342f797220bdc5ac404f80060db41b783cb2292013c9198395224903e61b780a300060d541af40a3a54608ec8cd80f5229203e452380a303bd0dbe3c2862504850db61d9839b14010d7e0018a07172e2d6c1b7826d22910d565a58b988683282c20189e485170a2c74482891f550a2e150828b1cdd0cce73a8b7707362d72198c33116ee0ecc5044331876a0ee4501432f959a27b41ce8ac880572b645668acf15961dbc015432ba08640fc776431387c60acc18942999ef63a1c14c9032864f085405d816e85d3155c174432382de00b40098135071d022e01692f701150c7e1e5831f06c10b9623882e51d490c765838b33162206a459c401d8f0a1b7c00e85e30e190c6e588839d15ed0c3658784bf16250c0624d848d092e3ba217ecc4905eb1ccc39b42ef88ca07ec6b842ed967a154c52f42eb803e113a174c55d14bd03de07b844e85cf1ac417383a7075e28a2173c9a707720ed450642e588e214da164c941200a126476942c591c22c32161cc4f03c630445528c4d0d56312210cd06f0431073600081cc8583298c52a839f14b10af61c6838f069a0f3215dc38d116a0e3a15cc16f02da0f2a153c5af0b761b1a0bdc6e702f60e341a68594854727bc4f983ab13f9086610c89a7076a16b213fcaff16320e7c5a4426582f61b9c183838e816b02d415a81c30cd6170a131c117015e0d9a12ac6450c9612ac0ea4249871609243aa876120e9072e0e582f5067e3cf2124c0e107150916070914e847f177432d4229a37e423a113c291050a3d32112c0cd2199083604691c28303177c08b86c8807b008c01e81808417122c77941ff8e5228aa072c13301c907c6095911a83bb1d4c22241d581c2008a004c01f001107362328511194900a636e83bd005103ce3bf80f2836303a401182e101c2182413c41a38cd603a43c285b7004506665328b1913fe2d245a18ca3164d064e03582788323138c6cc4189984a30442a58c26830b18dc0c0c72308f9002600a800882fb13e4371847c82c725e44d989d311022762093d17f227504863c48686800f001c48140e783f6438a070c6e50dc211f206ac509227502fe86a80be819718fc01140bf899a278205cc6db05b902c631d847c814f32042294089842e086c2078a7321c5021637d87090045013e2f3802f908a196a006c23903e9002e0cb81a10025000e00182b72356000c15b800d0016013c04488a120ba18ec042400d856e000c497800b056e000c02780891142417484780b1042e43e407485e709fe00bc0ef863b00a6121c23e800d069a0c1c138865b064622ec05382c5017e3fd47d08e790fca3faa053ce4d1d663b5406a8ecc811303a407a82e10326150407380170092475c8d38486809f000c15b804f21b6002c0c982e101ea02e202fc50b08c901460288ede801b2fec951400b8006002c30082b70bc2039c02981632286003407488a10d061894342809f00be0d9408b84e10d8d017e001800b0bc20adc00688a10d0a039c00a810700ca06dc25b865a8017000c15b800b01c200342f384ff005e099400a801700a607f4450918100be1c940ef875b19361ef202fc66b230206b47894051821a0424742402f81d2085c10881f50b6a4c42005c02f001a228400182b721f2038407485e709fe24bc13280150032014c392805f0f7a09d405382bd017e002c1b2865b0b8218ec319808900a23f34138829d12cd002e074830b001611f2053c3211dca3b2c7278ed91d2e174c0c48b091dc2029c1aa92ae814f3b2c74b81891dca0a7c090861d1dbd00be00182b7109a0034450866b21f203842f384ff125e099400a8017005e0c841ad834d020e049c05382bd0016)) (q (ReplayFast.packedGroup 6 0x116400183cb0722029403f8bc50ffe226400480f523420244083837904ea026430981d3019e422c3938177028a06b461b83670602082c01089eb11da04f42ac87790fc22792197c36d065d10a626a8a2f0766075a1d0d21f21150db61b68b570742280a213ca33143e0bcc4fa403b807600fc74c43b58bea0ed220fc9c1187e132462b43ef87ea0d5404b85c30ec2274204ec5bb01390c6e1f78b110fc62cca18cc31b06322f7c1d08a2087df2c1c58883ef167110665888b3908062972204c6c107f90296052801b08121bdc360841e8813102420c801b01d2101c059809108362a42211c61f06d2011c20e44218dee107e37e81b71b7d10761aa83f50b85106605285170a22106220dc5e7059a0b5a20cc3910036116403f921f07bb2dc41ee43cf836600e41e785350eda25248ec89c7113510565478abd07de2a6a204c463014a056e5e2815b0c0e0fce00d87fe82b70fcc0ad86c100521dfc8ad912482b701c412683f3003620243ff8a190122056a1f9cbc500360ef43ff8607224a20243bf8071020e44940db85af0879056e497912504de211407a83090d86033c0ad4039956200e441e43cf96762d1c59f8b6d13f500e655885ab00710e662a082e083232c8c4c484d1164102960c885e700920294203801b05af21148d081390ca506460c886b9080d06462048191080e006c16b88bb01d20b4c22c84150272181c15483cf224a17bc1cc80b3243e0fcc4868921109e401a20ac19108120b5c00d82d30c760ff4329836306d216cc154929c85af10240c8840701d20b4c31d82d70ca236c407085c504ea105216bc4070322102416982d700360ff41b183690612011c20bd2110ad50b5e3b082d7082b28641c6419188120b4c31d80e90796101c07a82ab032204e43288607242203841bc8275075e12ac35f8e3509c61aa20c8c40905a60aac07483cb080e06443038761081b02340488a19005a0c241c7419187960e041bf81908813006c3ce42bb860e0f8c3ad82ba83231164169807101d2006c1fe829701ea0aac0e98190880f006c0dc44058b2a147a1ffc07101ea27c21fec1771b7e18ec16943f78b8212c21fac01922550fce55689210c2a24321f3c60b05c50f766088c49188a059c51643b5852647ba1c4c0af07110e4e8a0839287632eb45dd8bbf02ce283a1c9c355008e025c1c9847b13a10ebe0748664828b03a4319413f847204fa020c04102890eae2a8866e874710341f9436fa4961732187c0e90b8d0be607484bc84d3000c17c405380a609a212bc723061d08a60b8825683bf192c32280e908f903160e18bee809732242b3401b8036001c1aa885908be118c062801b178a012c1b783cb079a118c36f801b04520c1c05c404b80960dbc1e5846303ba006c4978007228219ac1bc81210d0e1e043d992a321120e8c8c0821704220f9c1a28391000628140fa857703be00845628b72805700ac56f43a387960f3407482d50c660a5a025c00700360d5497b836f08c619a43438781254603a43d9804b230a001c2238097008e0f2c1e6801b125e0a5a1b7c45f06dd0dc62d28b2086df19ac00d84630d0e1e14003835508b2087c97b8313068b000c38d434396de2b4c178899a86633ebc7d6848f1d6d0c4e229806d80060cc200dc00700360114167809700da460215ec64d01d208b4261860c8037006c15cc625038b193432381dd0345006e23181dd0dbe0714003801b08c61b7c15c83cb079a001c23186df08b219ac3438009012e011c18942b987960d54074804917c20ae415e43138a3e1934323922d10aa0a5c1b3860d12290b16189836e8037117c003801b050701241668be122e904a63a48ffe8037001c23181dd0dbe116432686470c9e07140d1866b043e1a1c0048769012e011c00d908f05ba0a0c10b821104360aa40fa838d02520b1200dc2d3000e19ac0048097008e0064231864708b2087c61d81dd0c9a068c36f81c50c9e0aa400d851e863f0d0c1a28f22803711641b89125117616ec2f78453063e1b241cc8d030036403c1498f6e86e314e441682fb06d10d5600b90a686630cc474941cb8daa2f7c1d18c2a805f072c78e40078ac217240178355000d0ab674782911f29066607485650019001e08c82ad005e1934323800703320dc412681af070d0dc60d78244855b00bc1b882ac874f126c24b8ed8873f3ddc149902a8603082c8268ef50926410a105c30104150ab667d8199000e00bc5cf919b22920ab43358275055602443098a190dbe0774124822d0b860f346b386a9109604ea134c353100a16cc134430d9cfa0a447b542d9966e2c441db89f6833300bc1aa830c825301a40cc82d905d204a42bb902887333fbc7b38ff5095e3b2a186c399005e193400382510c8e038450c8119071a19ac03880910ad603d413a83150cc904a6186839f097e04a4582439f96820edc4fc439d8e8e3da21cdcf6b11463fea1ccc00706f245221cbcc2d080e2a6a1cace87053e40ca1c9cc890b010dee164837b09363b321b7c36f156d0dde59b891f1621001e003864f005d001e0179183000e17b48cd43739ece0a4473c432b8656293a187c30f07c1001e0038118855b00bc156919a86370c6c4fb431987660e6c50b42f7828608b2003c463000d081673f829f2015001e0039183005d001e0178355000e046200dc20515ce) (ReplayFast.packedGroup 6 0x240228071012e044c0888025013600cc5e285030e06008409d83c3228e0d9a025cbfb0ca9010609e80410096009e00482cf004d01be16783fe809704f400380090222044c0208899178a0ffc892846f0a0616bc2dc8025056a070c5fd87ca8083012c0378041011a0024167800901a204440898045079a03a4298816f004a0e2c3b082de8083012c1e6804080df01bc00480410222044c0038bc511324684237850302e60722037c3cd0097012c004813d0222044c046803300de03a4298406f8012012c09e8111022602340508bc505bd012e09e808d0122012c03740a5804a0d82037c0090222044c02280e9004e02b4016802500de0b2c1b0404b812204f40468009009604f40468009008a044407480cf178a1bca048c009027a001c04891230226044404680e90a6200941b385e3059e0b5a048c13d011a00240888113008a0f2c00380911131012e074853101a2011402583090ec20d8416591a0812309341bf80e480df0d9412583608087079c01140418012011404b807100de05141c64039a11e1ffa017cbaf15d20bcc5e64021978a021401082de8053000c021402787fe21fa012c1350262004a004c45f0011006e00180248013006c00493188037118c00d4025851e415a00dc02f0c720024013803b0722006c22c80030052184c50c921f0f0e1214845848103a6046c2888025047600e4169832e80731b7413790a109ee150c31785770efe1c32013c463004d00a61aa819f25ed009e22c8027005e002400d863901220f341e186eb06d61c0c0e08787023608ec0148f831f2e3e647c58bc31e06010440b88190fda1e4c123925f00723d82014c01b0012009c22c802f0c7202440e08787023608ec0e9807f079a1c0c3758511178600a405290452072411c79983490769029600180a520aa087479d40a5879a1bac1e1800305260dd405287d5094a1e4c1bc86112219024600190071ff63dac021c293114500e61bc8af8804f117c2318009004e010c22c921f004e006c2144027816600e4013802f0012006c03f837b0a924c6431c839d0f0e074c08d823b025219f414989fb162a2cfc104877d012102ce0cf80ca8087145c01d403988b2487c203801b0072006c03f80430a2e041a021c407005e18e4078802f0c72101c004801b00fe075c3c3804309aa28bc3ce83d7221e0bcc3bb80b281e31e1c0e940cb805e0d5497b402788b2487c00483cd0a2e00bc1e186fb0e12032c1c8801b00fe28bc0eb908b09aa12142408017003e009c1aa80f1019e0bcc1ec88b106f2063c0ff87bf150620348c48c82833f116490f40cb8c7a032a09cc139083d059e18a838e82b73bac24a903a827343544e184c71881012625c84cd09962642021cbb7178213145df402f88c600ba01cc6b9085100be004804900364c6401c8139263200ec1c88ae9008600bc2b1812d1fa5010e37e86f70bc606dc021865282730a741478f9680730024024803b0a2e006c22c8039186610a201cc1b315ea42241d68038820f14441ee404988be002498c804908a6041c0018ffb200e3dac1499056820f0124229801b08b201fc08385110a2e070461983dc820f012400d81070d72114c0dc41078092114c004801b08b201fc0dc879d084e30cc8db83d7145e075c52682f3178202ce2348aaa8093002407483c30092011c1a5815d011a03d40674091831e08c464f404980120f3428b85110e064c6400d845900fe024402440a595d62bb44f7816715c901261e686eb0786000c05284a506f22be405982e50272012401482810baa4bca059c42716422c340b38b1e814b0ec4172802900920ed481c8eef09264122024d0450092413a048c009079a145c28887032632006c22c807f014a30cc1e18a2f03ae0bcc1ee809117aa12fc5e340a5879a0f0c381931915ea422401c81b901231f4c17283790881010e2f186bb0e7203a42a081f280770b9c151803b076e333a01dc8af162d002622f80088053010c01d40218c820a52004c01b0012179c49782cd05ae0a0a004c0210052116400483a105a50026010802901d2029405980910012006c2048a90814b02940048453003603a401080290166024455982d30c76041c548402988b20024052801b02ee2f14422860711f6195c2d7912500520c4c04c8c8080430fcc1aa8009014a116490f92f708a60b4c31d802102b61b04231842282b7006c1fe819f08450086169863b003603a445d815b00420da20adc047072605163b0841c8093124c77b4009828a012400483bd125e0b3414183ff22e9051600d80e900120ef41c880a50812080c023834f0e161c24288851702b60b4c1768613016636040a242ed808e006c0748459014a01fc1aa83f5225a450420e921f081e20e43ae86730fa60f3c2e287452296417c0f789228407006c0528009081203a41de870b0a22145c0ad836705a613dc09e8613016605160a2827521150516101856f06021ccc45382ed028a309a13ac9b1243d002600483cb069a09d2155cbc5234109d600d804907de106c497400981d2002409e80b3012211641e5827505561ae428f42ab9b0248b213ac01b01d2002409e83cb05a618ec0838367052e0df4155840c828b0bcc561413d8036070209cc3311d72124c7da41078bc60ff439e873901c204e401140218bc60ff439e8739061e0752004c01b01d2)))) (q (q (q (ReplayFast.packedGroup 6 0xfb44d6411f93662764201897882270d3c0a984548217142428384490d521712066c0cd217103c6074865109561d12072c16f071d033e79f81d91df1032e03780b30189017602e83a7093a4052062c2991ef6228c80c404b85ea012c17e40a18eaa0282061d30715260f841ef86a315f9030620283ca81670b140c140a7802a10ea051c1fb0b8902863ad876102f9015e1398171027e301201ccae314a60fb45724037806e147401b8057014e00e402b803701d201b603686908073001c01b80570472028c0608151007202cc9888197064a09f4074864b0c8a030c0509113062e000c07240a1806e015c05080c1806e015c348803902160952059c0a300ae00dc0a991330d22192c86d86c4814700dc0518057014f05440a58112814700dc02b913300ae00e401b80c502a64c4453e827d0006267a050c14b02a207a4207800a810f072c1bb405d9db23b7c24b8ee280af00dc02e864f00ae03a432586450186021a02bc05d00ae0284003864f02a9028601c8a3e80bb00dc28c805d007200dc02b80070dbe46d405088bd019e09fc57d82c105d2133406085771de9017602e8039032a09f202ec0370a3200e401b8057000e1b7c05091b500b9021e00180f080bb22f4078805d05160dda02ec18b0166017202bc0370252001c09991c4809f021c098804e80a3029c051404d80a204340878e4e807301340ca804d0bc200dc00380570071029e0a9806c809b00dc00380cb029201340b68219023e39444c4899313021a0c342864f0302265435780a682db03a48da86e10bfa08b208fc1b30099030e07091b4809b05240658037000e03a402680c3042e09c40aa8219070e46d437087550ec217f44029075023e013a0aace51000625fa026c0071b1603140268112807309c401c4149806e04a40a68155022504ce0d08197026504a601b8271211d031601b82710187001c01c40a382a61a42036c0db01a605b4602404f810e030a01bc0a30a2e01b4326804f006e028c3c480e90dbe05e445d8c3d007501b6051851700da00de027803701461e2406284530d0e199c3348d790a1e0bac23240c5809e028c3c480070d0e199c334850f08ca113c6ea823d018a4782053d0091dae12648004037809e029c51f8036814f06cc027810b0146001c33b80e3235a05cc0a4404f8c4a013c05185dd0d061e2431088bb01d204a4323822d01c20e22027c0a30d061e2400380e90c4206a4053804f0459029e1a29185014d06a605181a903670b3c82e41a98bba001c07191ad0cb6041e31d905c8147041c0d481c50352028c08341a98c4a041a027c04f20b9064642f854d04bd041e08388bb09de147a094c8bb20ba047e074863b04421b6a083c191020e028651f800703ba00dc72880a108a6263c2a48639058e000c094897f0c9e0b344ca83e50352261a083d05d0322448c05e8a3f000e18ec167811f0bda038c0269185211e06fc088821100060d144bf8ad915ba2b4456682350eea165c436883703f2152402d849f020e119c56f856915ad0646310819120b906a60d48984833f263c4b88995044e26120c8c6850bba1a0c074863b08fa067c027ce51000e0644166804f131220ac229419f8d0a1a0c16781918db6021c10b908e82b725cc4d08976825309f433b803702520e742ea81910ea2096a01bc0070cee056c01b8988831f086c193410ba24609f201bc19f006e042c73d873f1cd900de7268ecd006e063c759419f9d02042c76a41918fb61f5440f87930c3217dc7d18fa510023aca0c7c5f71daa0e0c7664173959e2c342008b2682b73d2c8038ffb1f4a1cfc76841499fea39e47f58fa1006e1cd2088c11106e1032615780c907c1037e09980de828b0b641ed8a21077230aa09ec117096504d6335841682630ac423e4067829e019a08dc28f0536399a089c66b06dd04462d28797131d041e1b4887c81e30ccc59240ed836e1b9c22740e5959a2b24563820f159501260248190819f07444c940cb809e03b446040c583d60002061d1eb08f902ce06180b31c960a841448eba80eb180403a40b39daa39341468eb2815b17848a240a5854a3d9a050c37b05923fea04dcab7184e0fb460140979b860a1c1ef409184020e5c5d74081989a30444de8b1d145a31143bb808080ff21d403f406f80de105461683f917e1023607482b3005a05bc062407f8bc615043638649005101c6267840a80df105420183ed180d009e1058301004e056a021c599008615d2023c04703de07a4109404b914e2ada022c4c118c1010674b848f1e5100ce4a2825c805f0c2c71a40298e7a1ce40ea4027893a23aa012c21509b10086844913a8013118c09e800901d20234010882f0a620344020811102260114019802500520524013882e80531bec19183c2804b0024074882f0a620444089802500520292012c009105e1c0c0128029859621fa012c00901d220bc2988111022600941b34021808200240228071012e145c0888113049a0084298845f0a221164014814900dd00a6004804500e2025c0898111049a14c4012803301a2036403f870300520f0c1ff82cb06cd00a61c880250066001c1de837f03b604bc2b783d307ba00bc89184a504a6225c24b848b00523e3a010c009008a01c404b81110226001c0208bc508de140c16f80250042052489285af0b720ad40e1804a8043) (ReplayFast.packedGroup 6 0x360d3800d03f9007e00f8125079903de31084570d060bda00fc1c1024a00ec004864d003e0b34891920101ee01e60b69180803f0704092803b0012191c0748133006e04c43c481290c42115c341822d015e0ca409b801f00f2111c124848502160b3c03a41378d0600dc323864d01d23084070838b043e320410d9181059e394422989a282630024098851e8267485c8ac845d1ca2029426e89808263193432380e901420adc01b80bb00ca188434284570d0608b40c28539148e050a05dc4dd08ca110c088839a804b07f40129289017504b6090850f0c5104a6335812082130424771412585720702080c10102472f2c5dc8557179d04060808bca8217114c5dc40bb82da02ea082c421253d04065e78ba507aa2eba058c24f0161027e128809e81ff01a4026819e81b3038406c40fd8172085c5fd40f98896141c2df802d0612053c09d40f79ca20c0c0ad8f1a80bf043c0868e52808f011c02f813081b3063c1c540d58106147c22192f6807f03e406a803f248e1f6c3dc8147024a048c7f240a5814a036407b832d1dfd03de19d83391e110296052831f1ede0d1c77e406d847201b489f81370126023c01640f182e21192073c00909b9036619e8337067e3cc206bc52d12ea26bc1f6897c80ab006402a8fb2817706f405d40cd86fa06da05ac2a904ae0b4c2a0834d02bd0246048804d02c5025e12b809704ee11f204cc09913b1001604a8004813b009c71582d2812b06bc004406b812a0022002c00500d61c2c226409986be26ca035c00500d608dc2ee870b2172426c846809d0bfa1e0c1cc81ad04221672035c0050e16001422681c10d9e070408180050bba0adc03582d1019a1c2c84d90b9211a17fc6b780992532464402580b50e721cf411240b5816a075c8298c12819b1d0439d80050e16033206acf2b1e1e3c5479b83051e71033e1ca8e47053e033a05fd073054e1b1c28f926d148e1a5c28640a3853e0a4c734407f9d1a41dc73440719dea0424747402fa1c60b82002c02f0a32001401781c1114a090410684650a1e03dc08e406b82320702002c02f000a145c1e64039874647a2002c0e9005e1e0c28b83cb08ca00e4232850f0a2e03a4328918500fe099c0b882cf2116001409c80e90c921944070850f0f061cec0d6815901ce1504185806a807319243288039082219d40ea406b8a1e03a43c18651030203c42cd8922805f00bc0e08067859e0462024d2ef033215da01cc651082244ec03590e1021500c609880a6805f00bc05f803101b20b4415b8d6f23421d742bb83e5019500c60178039017e0b440188a1b009222941c882db01fa040410b821b07960aec18d4031805e00e405f803108ca182c0808ba90f1603540db8dbf05a243841b34031817e00e403380d6805f00bc43f80bf05a200bc328803901d200c406d846500e2028c1b382db05f20c44207407186ba04b2018c0bf005e194401c8dd508ca2ea494c80310e061ce439e835105de0302018c2db05ba05c410b8031196900be328803905ae02fc074803900d60b4401780d301b6019c1b384650c1601f42e28311005901ae39c873d0d7e01aa017c0390ca20c8405f80e905a20adc6ea80d708ca10cc30584110b8a2ea40b9810104ae38d401786a70d424a640388d7105fe059407f8549035a197c494809b0252054455d83a5020a293443784ad0ffa28dc4ce8be481ff14fc025813e81af4afc0d38c5e807302fc01c80db01a603a407f8133114a03f41e683c30df605bc06b838e81fb2ea416d80fd1ae104ce05f803901b603fc328813302aa0f0a099c51d02aa0f1201cc0bf05a20e4401c80ff01a3286c0f1408b8722078a01cc0bf05a2022c06880ff079a1c0c50d8bc30072035e09981c0807328544a2803881a3022c05f82d101a2286c5888a5d07f62ba2068c51317520632045c0bf02fa035c0688ba910fe46848b5865101d215041e683c30e0609cc045417d817e0b4415b8173975201c494c839f1eee3f24742902b204200d42ea86ee817f046405f413387860de443f40bf817e05f405f870314fa1b2c2f186cd0d362ea40998139804e06e207fc46517524384305913b20e6040428984e4817f0b4c2f380bf069a0d6407f813882e30f9c0d04139837222941fb926b004e0ebc0b6857681ff2ea407481b902e61cec3a08465021607ec171408b8e3232d4045856e817f0b4c2f380bf08ca2ea4870846505f20b6c16e85bb042e084407e81cd1ae20f3205fc0bf05a6062c2f388a507ee194c0cb908502e203fa05fc18305a501c609c80bf00e1060e32484650bce03a45d481830a220b8c89d85bb05f1068617c85bb05c5065e0268197175204e403884cb13c1065e8168fd91e560cd44d2418b8bce43b20c1c3cd078a067428980e107ce0e3a0c0c5c509561aa20bec35b05a505ce65a8c81004d03960e380e482e30ebc0b6c217042207d20aac3c702a904b616e82f905b61d843ae840f025a3d020b3c40f05bd055617c82db0436059c20740ff81fe14cc2c8834082a3399c83b8e8a81ff1644103853280e301c44e584c113c103ee07d80fe82972eb454b83f117d905262658a82827f410c4518f9481471cf439c86bf014504ce382930c80d701ac2e240298bc61654916869b24da17143248605005100362bb92ef034e0032098c1ef03d2004a094c9b312f2)) (q (ReplayFast.packedGroup 6 0xb63c48029819a383c32d401f86ce15dc053812c80331ecc23284ff0bce00642f8865b0c7218dc2bb85750f12143c00e81f102c1007695184ff0bce0054076865a802f000c00b873b0e3a1c7c0fe804b133629c400f4017832603f40d8400d82360c32005c00d002e041400540178016005c31286850d0604f200bc6470016178c00b86cb259a1a640d14017802e002c074801d005a00a487581a500ad00a6074800b002e007401685e30a3a1b1c4a682fb054e00a41b09125032900762f1852522b20d8434e801d05f500b600b800b01d200c41ab802d001200dc2f181290a3e20b405f40318012005c00580e9005200b635e801c8053178c15382fb06c2119416682610112460200bc00b002e0d749624017802e4b140054017801603a400b86210d0a1a0c08b822c802f025400b402580d204448144017825200940ee81cf00160d441ad83210c8e178c15b80e90e0649b400b81fd09fa0b3c069921701b604bc232802d143600a41f5821701de044401f402da0e603e41f3401783ba1b7c2b692ef25da005c223866908fe031c0cc816b033a036c15f80fa804b002c1a8802503ba447a012c00b06b60e442f1802507760f0415380d120e609e42328015086100960058351004a00a638180c0804b15dc005835106b60e442f182b701d21c0c05f851f016600a422880c501ae01a4527832b099a0ab200bd0cf0709002e005800d8c9e0702005c00b038200342318128801b002c00b800d001206940d78368801b0704005846303ba005c07482cd2246098400481a5035e023c03680c90aee02cc037805f1dc60434814400b802e0704323864d024a03a400582cd22460984006860f0c421a1422b845d0d0608b412b80250a32143c01881d506161c3c390802d22460e441ac804323c2167403782230102013402e8098808701e42ba403180ea0f2c01b402581d207040068621045a1a0c22b8685002e002c1668125004a25340959080805b036410f930c804b01d482e400d802e002c0e0864722460b34326812501d20094094800d04ae4c1c11680c30ada00b44c680311636012c045808720d500c628f88bb07960284224850d20d6419c025402d824a07040058017004a04a4166800d260e19342b69123006200b458d804b0086021c102404381d202d2016c02d05e20622018c56d00620e540168b1b023d00b645d83cb040900360059123001a15dc07f80b30085003600b81c1004a002c891812501d2149400683cb006e41cc232400d801a0142012c0170016098416681c10c8e193407480e1004a0c1c04b80e4804b005c0e0800b04c2191c89182cd0c9a0494012802c80870e5402780d6805b03a4292802d0f121464287812108ca05e43348ca500f60f9c25a402d81d215dc0168043072202cc18e80cf082a0e52021c0e906ca0c2c18484c302cd00b61ac8353105a091428f4025802e0704074800b024a08a4326864701c2098489182cd0a4a010c1a6805306160c2401b822d098609dc3058121005a009428f4043a2461934021850f024208f428284fb037613d2021c22922460b34653835900f100c602189db00622702021c04903ed00c62a889e28017005c00581c101d200c431086850d06098c1164031838204a400b800b06d20e4419081c10c9a049415b80e90086144c1dd80610aee00c434a804b00aa485c05a405583c609ec03f403186ce0da401892170862005402a80ff0b764b9450d4061802e002c07481250382010c28983690c9a003490b82cf01e1017e4d689d313660f544ec404386ce0da4323864d0a3e0f2c05082970616017c15e40318aee032a005c0e90382002c310822d0d061a143079159002e191c326812500c200c428c850f0106471405783630e9603840ea804303ce0274040403181d207040058621045a005c01882a904ad00c60e0800b0d061a143109159002e193403281a7029a00c2032c0e90382002c310822d0d06115c3429159002e1934092851f02ea02bc07b8031132e0302030c0e90382002c310822d0d061a148ac80170c9a055c0a78937006204d43a5403186c600dc04f8168801707048ac800b0a32143c09084650c52029c03b807b00624782005c06100ca4afc8e280ab0152002c62f406580c2456416982a90aee0adc0654061a2b2005c09282b702a6147c03083cb117602ea030c1c1002e055c0a7813480bf1124116404f80be01c2024c5570a96277a00fc1091d0d005e0e0801f0a321934027921722b21494218845f08ba005400b804903fa01841c8809080c3029426e8ae8809f007c28981c10a3205fc323864d024a03a40278463034a024c0d7808f233e0774052812300ca0b3c036857700e613dc12282191faa3c7c80680611ff901ce05b809d177101960d281af233e066c0d582d301be31940528100809f007c28c804f07220194891807280cb03a40e0864d0c8e013c092801f078a03840d3851902161884342868300ca08b401e86a500660402085c1c10c9a013c00f83910a2614642328171059e01ce0068090809f007c0e0810b04e201cc0e0801f0a3203a408591390c9a029402b86210d0a1a0c02781008217070401b801f0a32191c32680e90cba015c31086850d0608b40578329048a01d416a91c10201015e01b85130a3203a423284dd20e60f9c305866b21c6470402b82cf01fd) (ReplayFast.packedGroup 5 0x3c6c796805b004619c48918efe80470c8413580a4800b2f1474b8f2b005a126424d8f251e5a008c013845d0dbe06b2000c001000e0012017c3a907660edc01784510cb23c92017c0351e4e018c5c38f2f08ba3cac79285db021e2fca009c01316e100b60208f2a803f00ac00f4005800a00a2015d123002d00a61558019800e0062009c0130996011200ac24100290066016806b17b600a46b78119178a17b438f802b010a0062015c02d00d604642f6871f01ea00a45e282e12246000c5ed802b01ce2b4a016c06b00ce05da015c187213500a61678016804f1794965402580060d0a00ac0f5002900860a48020804718e438b40218296008454683e914fd00861f683fb1745007e000800b21f1007638983f90e2900661e68c370795005e5ed8009023100565ed80090239004e63184bf1905003e613826d18210006000870b00161ffc00580010e12090a000c1c10cd6000400580e9001e004c2f187b30d91003e000800f0f021afc343862103bd003e000800b0f6613b2000c00b178a003c00080e900271e04343862104560f12007c09500021e0407480130c421a0c0ef822b0e960f2c289800f2246098a007c00101d208ac1e585190c9619143c0800b001e13fc1a68015002d004e000864b0c8a002c12c4001812a00040d380190c42004c28c800b01d20f1400e86830d0a17748d5839107020de4011803d0066079c00181908033004c000800b08ca069c28991ab078a006450d8003158e2b544bf8acd15be08cc56e401986f201f401083e7024e0234275927b00b1003e07482630dd2003a009c0e9001600041dd80190c421a1434181a70026007c34186850c42177482e82630161007e074800b00020eec00c86210d0a1a0c0d38013069a423c05c82170a760f8a009c5dd0026450c131847c8033000428983bb08ca41cc00592a300321d5c01740198016090a000c0190002002c00ec107047d006600086850d06004c005823e802718ec0db838100e900061e68465001603a41e58001003a478400f834f02ae030428f837f00fa110c33585b50b7e004c0f68c810031007e00e800b0796007c14b8a1b04a9007600084650722002c00e8083014e0374096846501aa009c161401d80020f2c232800b01c600ac01287890b3a084400e802906cd00762f3801d0cb618e407740258166147c221826502f623e4012402b852e179c32d86390033009c1a24001879611940058019003e00041b38297060e00b40058a1b000600aa000c14f02ae0004089851b008d00060f781e9000204b428f401f8f664a8c27f85e7224643b42f880b102da0b7a00cc00b0796119400c801f0aee))) (q (q (ReplayFast.packedGroup 4 0xa4001800f002a2cca007cb1d01ea2f6c0048115001e29744fb822f000e2cd43bd84cb0ab23d7c4368877113a204c209831907522ba40028b3907560074598853d160d003e52e83fb08320fb45748039160d000e0078bdb0022000c0ae83c900d630ac5ed803b000e30a458883cd0c2a395c790828505223c2c0568efc8007000c8db8b6e802303ac28b80071852309c3bc80f5175e2f6c510910f15360f2403581191ade304405e84cb03ca078461681b521ae2fc2007c0191856145c00880051836001c614806b17b628846138231001e0f440018b6f0d9e2c442bb80a3053e0a7400f8e7e80331bac5ed806b0036308c0a28b110032099c613401997b628840038c290ee618541df84330b16487c00c401b97ae2c442878019800e30a430a8c1b0cc22f6c5108a2f10f6309a008c0191751001600c857c80030004002806b242e0462002c0011e560014008845f1cb100460058003021e2662000c0051e4a000478d801b1dfe00440058023125e3962011c0110016000478d8f2b00060a6c087897e80233c9400280011e36006c0158efe800b0014005806b02320014005810300d6396416880231dfe0a44001842506ea176c00087d7168a3c6c3f4802f04d100160028f2b00223ca42458023a42e3c92008c0050c7200447928001092e) (ReplayFast.packedGroup 2 0xb2c715871d01e605141e683730042026a000cbdb0012001c133801300522f6c0048003001e099c07a8115000e0064000801115722f343368c4a80032f6c0ae8ab7179605041fd80008033290450889e90cda28b200ac0030052003c07a8bdb0012045400a80070022290c1d988508023003c1798002801f)) (q (ReplayFast.packedGroup 1 0x1400a8029001e00040018ba90cea2f6c0048017211209d41658e2b001a1c7407983cc800703d433a91c117522f6c00491bd022a001c00b908904ea) (ReplayFast.packedGroup 0 0x1001600a40124001802a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28172 : (runProg 6 (evenMask 217) (s28172,get4 s28172 0) p28172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h24 h42 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s28172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z7651,(R u1 Z3 1)⟩,⟨(R u15 Z727 15),Z4939,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1515,(R (R Z5687 u42 42) u106 106),Z1515,Z1515⟩,⟨(R u113 Z2624 113),Z6572,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z158,Z3774,Z158,Z158⟩,⟨Z974,(R (R Z5108 u42 42) u106 106),Z974,Z974⟩,⟨(R Z1918 u102 102),(R (R Z5845 u42 42) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2880 u54 54),Z6826,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z4220 u84 84) u102 102),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1236,(R (R Z5247 u84 84) u96 96),Z1236,Z1236⟩,⟨(R Z2210 u44 44),Z6091,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3112,Z7043,Z3112,Z3112⟩⟩,⟨⟨Z567,(R Z4770 u84 84),Z567,Z567⟩,⟨Z1376,(R Z5387 u102 102),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6304,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),Z7249,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R (R Z7705 u94 94) u104 104),(R u65 Z25 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R (R Z5005 u42 42) u96 96) u106 106),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5731 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2679 100),Z6620,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z990,(R Z5147 u96 96),Z990,Z990⟩,⟨Z1977,Z5914,Z1977,Z1977⟩,⟨(R u113 Z2953 113),Z6905,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4520 u96 96) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1288,(R (R Z5281 u84 84) u102 102),Z1288,Z1288⟩,⟨Z2295,Z6140,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7115,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4815 u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1402,(R Z5521 u96 96),Z1402,Z1402⟩,⟨(R u49 Z2514 49),(R Z6408 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7332 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R Z7748 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),(R (R Z5038 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1789 u36 36),(R Z5793 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6700,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,Z3883,Z262,Z262⟩,⟨(R u24 Z1087 24),Z5186,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2033,Z5995,Z2033,Z2033⟩,⟨Z3004,(R Z6935 u94 94),Z3004,Z3004⟩⟩,⟨⟨Z471,Z4640,Z471,Z471⟩,⟨Z1304,(R Z5308 u84 84),Z1304,Z1304⟩,⟨Z2343,(R Z6192 u94 94),Z2343,Z2343⟩,⟨(R u118 Z3217 118),Z7171,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4872 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1436,(R Z5556 u102 102),Z1436,Z1436⟩,⟨(R u113 Z2534 113),(R Z6468 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R Z7423 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z907,(R Z5070 u84 84),Z907,Z907⟩,⟨(R u100 Z1860 100),(R (R Z5819 u42 42) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2814 63),Z6752,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4037,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5222 u84 84),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2096,Z6051,Z2096,Z2096⟩,⟨(R u127 Z3057 127),(R Z6986 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4716,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1335 u94 94),(R Z5352 u96 96),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2370 u42 42),Z6231,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3257 127),(R Z7220 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,Z4898,Z693,Z693⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5606 u96 96),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2571 113),(R Z6531 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3500,Z7596,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z7672 u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z737 15),Z4950,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1520,Z5693,Z1520,Z1520⟩,⟨(R u113 Z2635 113),Z6587,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3799,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z978,(R (R Z5120 u42 42) u106 106),Z978,Z978⟩,⟨Z1923,(R (R Z5850 u42 42) u106 106),Z1923,Z1923⟩,⟨Z2912,(R Z6836 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u24 Z365 24),(R Z4240 u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1264,(R Z5256 u84 84),Z1264,Z1264⟩,⟨(R u108 Z2223 108),Z6103,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3116 108),Z7052,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z579,(R (R Z4775 u84 84) u102 102),Z579,Z579⟩,⟨(R Z1389 u95 95),Z5393,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6311,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),Z7256,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R Z7714 u94 94) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),(R Z5010 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5735 u42 42) u96 96) u106 106),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2700,(R Z6640 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1051 87),(R Z5160 u102 102),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1989,Z5942,Z1989,Z1989⟩,⟨Z2961,Z6909,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),(R Z4540 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1292,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1292,Z1292⟩,⟨Z2303,Z6155,Z2303,Z2303⟩,⟨(R u127 Z3166 127),(R Z7120 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z608,Z4825,Z608,Z608⟩,⟨Z1406,Z5530,Z1406,Z1406⟩,⟨(R u49 Z2518 49),Z6420,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,(R (R Z7346 u94 94) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,(R Z7769 u104 104),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5042,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1799 100),(R (R (R Z5798 u42 42) u102 102) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u118 Z2788 118),Z6714,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z269,Z3980,Z269,Z269⟩,⟨(R Z1101 u54 54),(R Z5195 u84 84),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2040,Z6008,Z2040,Z2040⟩,⟨Z3013,(R Z6960 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4653 u42 42) u106 106),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1308,(R Z5312 u84 84),Z1308,Z1308⟩,⟨Z2348,Z6200,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z7180,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4878,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1444 u84 84),Z5564,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2538 113),Z6492,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R (R Z7437 u94 94) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z914 u84 84),Z5076,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1874,Z5823,Z1874,Z1874⟩,⟨(R u127 Z2840 127),Z6760,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z4048,Z300,Z300⟩,⟨(R u24 Z1195 24),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2108 u42 42),(R Z6060 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3068,Z6993,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),(R Z4740 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1340 u94 94),Z5362,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2384,Z6248,Z2384,Z2384⟩,⟨Z3264,Z7228,Z3264,Z3264⟩⟩,⟨⟨Z704,(R (R Z4914 u42 42) u106 106),Z704,Z704⟩,⟨Z1501,Z5638,Z1501,Z1501⟩,⟨(R u113 Z2575 113),Z6539,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3547,Z7631,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R Z7688 u94 94),(R u1 Z15 1)⟩,⟨(R u79 Z744 79),(R (R Z4972 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u24 Z1617 24),(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2654,Z6599,Z2654,Z2654⟩⟩,⟨⟨(R u100 Z180 100),Z3828,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z982 24),Z5134,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1929,Z5856,Z1929,Z1929⟩,⟨(R u49 Z2929 49),(R Z6866 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z380,Z4296,Z380,Z380⟩,⟨Z1271,(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),Z1271,Z1271⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6120,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3127 63),(R Z7096 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4781 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1394,(R (R Z5401 u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2475 u44 44),Z6320,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3319,Z7269,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7722 u94 94),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R Z5025 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5739 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2719 49),Z6660,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1058,Z5166,Z1058,Z1058⟩,⟨Z2015,Z5963,Z2015,Z2015⟩,⟨(R Z2986 u42 42),Z6916,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4593 u42 42) u102 102) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1296,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1296,Z1296⟩,⟨Z2318,Z6167,Z2318,Z2318⟩,⟨Z3189,(R Z7127 u94 94),Z3189,Z3189⟩⟩,⟨⟨Z612,(R (R Z4850 u96 96) u102 102),Z612,Z612⟩,⟨Z1410,(R Z5539 u96 96),Z1410,Z1410⟩,⟨(R u113 Z2526 113),Z6440,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3376,Z7359,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R Z7802 u104 104),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5051,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5803 u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u118 Z2797 118),Z6721,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z276,(R Z4006 u96 96),Z276,Z276⟩,⟨(R u118 Z1121 118),(R Z5200 u84 84),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2050,Z6027,Z2050,Z2050⟩,⟨(R Z3017 u106 106),(R Z6975 u104 104),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z496,(R (R Z4660 u42 42) u106 106),Z496,Z496⟩,⟨Z1318,Z5336,Z1318,Z1318⟩,⟨Z2356,(R Z6207 u104 104),Z2356,Z2356⟩,⟨(R u63 Z3247 63),(R Z7191 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z677,(R (R Z4884 u42 42) u106 106),Z677,Z677⟩,⟨Z1452,Z5574,Z1452,Z1452⟩,⟨(R u49 Z2543 49),(R Z6503 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,(R Z7567 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,(R (R Z5081 u42 42) u106 106),Z941,Z941⟩,⟨Z1886,Z5834,Z1886,Z1886⟩,⟨(R u127 Z2849 127),(R Z6772 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4116,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1199 24),(R Z5233 u84 84),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2128,Z6068,Z2128,Z2128⟩,⟨Z3086,(R Z7009 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z544 79),(R Z4751 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1356,(R Z5367 u96 96),Z1356,Z1356⟩,⟨(R Z2397 u106 106),Z6264,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3268 63),(R Z7238 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z712,(R Z4924 u84 84),Z712,Z712⟩,⟨Z1506,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1506,Z1506⟩,⟨(R u49 Z2595 49),Z6548,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3557,(R Z7637 u94 94),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7693 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),Z4989,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5724 u96 96) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),Z6608,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z194,Z3842,Z194,Z194⟩,⟨Z986,(R Z5140 u96 96),Z986,Z986⟩,⟨Z1937,Z5874,Z1937,Z1937⟩,⟨(R u113 Z2943 113),Z6891,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4444 u42 42) u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1283,(R (R Z5267 u84 84) u96 96),Z1283,Z1283⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6132,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3151 127),Z7106,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z599,(R Z4790 u102 102),Z599,Z599⟩,⟨Z1398,Z5414,Z1398,Z1398⟩,⟨(R u108 Z2492 108),Z6340,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3325,(R Z7277 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7734 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),Z5032,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1785,(R Z5751 u96 96),Z1785,Z1785⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6672,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1077 24),(R (R Z5175 u42 42) u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2027 u104 104),Z5984,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2991 u42 42),(R Z6925 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4621 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1300,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1300,Z1300⟩,⟨Z2330,Z6184,Z2330,Z2330⟩,⟨(R u118 Z3208 118),(R Z7152 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4858 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1414,(R (R (R Z5552 u42 42) u102 102) u106 106),Z1414,Z1414⟩,⟨(R u113 Z2530 113),Z6455,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R Z7379 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z87,Z3724,Z87,Z87⟩,⟨Z886,(R (R Z5062 u84 84) u96 96),Z886,Z886⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5812 u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u118 (R Z2803 u102 102) 118),(R Z6737 u94 94),(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨Z287,Z4030,Z287,Z287⟩,⟨(R u87 Z1174 87),(R Z5204 u84 84),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2055 u36 36),Z6035,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3045 127),(R Z6982 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z506,Z4692,Z506,Z506⟩,⟨Z1328,(R (R Z5345 u42 42) u106 106),Z1328,Z1328⟩,⟨Z2363,Z6219,Z2363,Z2363⟩,⟨(R u127 Z3251 127),(R Z7195 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R (R Z4888 u42 42) u106 106),Z688,Z688⟩,⟨Z1471,Z5584,Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z6512 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R (R Z7581 u94 94) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z967 u84 84),Z5087,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1896,(R (R Z5840 u42 42) u106 106),Z1896,Z1896⟩,⟨(R u24 Z2866 24),(R Z6818 u94 94),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4180,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 (R Z1203 u23 23) 24),(R Z5241 u84 84),(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨(R Z2134 u106 106),Z6079,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3105 108),Z7031,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4761 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1369,(R Z5372 u96 96),Z1369,Z1369⟩,⟨Z2401,Z6284,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7242 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4933 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1510,(R Z5677 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2610 49),Z6560,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3569,Z7644,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7660 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z728 15),(R Z4941 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1516,(R (R Z5689 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R Z6576 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3793,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z975 24),Z5112,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1919 u102 102),(R (R Z5847 u42 42) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 Z2886 118),(R Z6829 u94 94),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z353,(R (R (R Z4225 u42 42) u84 84) u106 106),Z353,Z353⟩,⟨Z1259,(R (R Z5249 u84 84) u102 102),Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z6092,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3113 108),(R Z7046 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z568,(R Z4771 u84 84),Z568,Z568⟩,⟨Z1381,(R Z5388 u102 102),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6305 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7250 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7708 u94 94),(R u65 Z27 65)⟩,⟨Z758,(R Z5007 u96 96),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2681 100),Z6627,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3858,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1023,(R Z5157 u102 102),Z1023,Z1023⟩,⟨Z1978,Z5918,Z1978,Z1978⟩,⟨(R u113 Z2955 113),(R Z6906 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4524 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1289,(R (R Z5282 u84 84) u102 102),Z1289,Z1289⟩,⟨Z2300,(R Z6144 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z7117,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z605,(R Z4817 u102 102),Z605,Z605⟩,⟨Z1403,(R Z5523 u102 102),Z1403,Z1403⟩,⟨(R u49 Z2515 49),Z6412,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,Z7333,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R Z7750 u104 104),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5039 u42 42) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5794 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2745 113),Z6707,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z263,Z3885,Z263,Z263⟩,⟨(R u24 Z1088 24),Z5187,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2034,Z5996,Z2034,Z2034⟩,⟨Z3006,Z6936,Z3006,Z3006⟩⟩,⟨⟨(R Z481 u42 42),Z4648,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1305,(R Z5309 u84 84),Z1305,Z1305⟩,⟨Z2344,Z6195,Z2344,Z2344⟩,⟨(R u118 Z3220 118),Z7176,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4873 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5557 u102 102),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2535 113),Z6472,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z7434 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z911 u84 84),(R Z5071 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5820 u42 42) u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2820 63),(R Z6753 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z297 u102 102),Z4038,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5223 u84 84),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R Z2104 u42 42),Z6052,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),(R Z6988 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z511 u106 106),Z4724,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1336 u94 94),(R (R Z5356 u42 42) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2373 u42 42),Z6232,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3258 127),Z7224,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,Z4900,Z695,Z695⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5623 u102 102),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6532 u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3517,(R Z7605 u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z7682,(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4951,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5694,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6588,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3800,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z979,(R Z5127 u96 96),Z979,Z979⟩,⟨Z1925,(R (R Z5851 u42 42) u106 106),Z1925,Z1925⟩,⟨(R u49 Z2917 49),(R Z6841 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z366,(R Z4242 u84 84),Z366,Z366⟩,⟨Z1265,(R Z5257 u84 84),Z1265,Z1265⟩,⟨(R u108 Z2224 108),Z6104,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3117 108),Z7056,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4776 u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1390 u95 95),Z5394,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2454,Z6312,Z2454,Z2454⟩,⟨(R Z3316 u96 96),(R Z7258 u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z7715 u94 94) u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),(R Z5021 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1735 u36 36),(R (R (R Z5736 u42 42) u96 96) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2712 49),(R Z6644 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1052 87),(R Z5162 u102 102),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2001,Z5955,Z2001,Z2001⟩,⟨Z2965,(R Z6910 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R Z4542 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1293,(R Z5288 u84 84),Z1293,Z1293⟩,⟨Z2304,Z6156,Z2304,Z2304⟩,⟨Z3177,(R (R Z7121 u94 94) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z609 108),(R Z4838 u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1407,Z5531,Z1407,Z1407⟩,⟨(R u49 Z2520 49),(R Z6424 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3372,(R Z7350 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R Z7797 u104 104),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5047,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1800 100),(R (R (R Z5799 u42 42) u102 102) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u118 Z2790 118),Z6715,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z270,Z3986,Z270,Z270⟩,⟨Z1108,(R Z5196 u84 84),Z1108,Z1108⟩,⟨Z2044,Z6016,Z2044,Z2044⟩,⟨(R Z3014 u106 106),(R Z6971 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z486,(R (R Z4656 u42 42) u106 106),Z486,Z486⟩,⟨Z1309,Z5328,Z1309,Z1309⟩,⟨Z2350,Z6203,Z2350,Z2350⟩,⟨(R u63 Z3238 63),(R Z7181 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4879,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5568 u42 42) u106 106),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2539 113),(R Z6495 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3462,(R Z7440 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z915,(R Z5077 u96 96),Z915,Z915⟩,⟨Z1875,Z5824,Z1875,Z1875⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6761,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4056 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1196 24),(R Z5229 u84 84),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2109,Z6063,Z2109,Z2109⟩,⟨Z3071,(R Z6994 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4743,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1341,(R (R Z5364 u96 96) u102 102),Z1341,Z1341⟩,⟨Z2390,(R Z6252 u94 94),Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R Z7231 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z706,Z4917,Z706,Z706⟩,⟨Z1502,Z5643,Z1502,Z1502⟩,⟨(R u113 Z2576 113),Z6540,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3551,(R Z7633 u94 94),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7689 u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z746 79),Z4977,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1629,(R (R Z5721 u96 96) u102 102),Z1629,Z1629⟩,⟨Z2656,Z6600,Z2656,Z2656⟩⟩,⟨⟨(R u100 Z182 100),Z3829,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z983 24),Z5135,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1931,Z5859,Z1931,Z1931⟩,⟨(R u49 Z2930 49),Z6878,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z390,Z4298,Z390,Z390⟩,⟨Z1273,(R (R Z5264 u84 84) u96 96),Z1273,Z1273⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6124,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3128 63),Z7097,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4782 u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1395,Z5404,Z1395,Z1395⟩,⟨(R Z2477 u44 44),Z6335,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,(R Z7272 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R Z7727 u94 94),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z5026 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,(R Z5747 u96 96),Z1765,Z1765⟩,⟨(R Z2724 u54 54),Z6663,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1063 87),(R (R Z5172 u42 42) u106 106),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2016,Z5964,Z2016,Z2016⟩,⟨Z2987,Z6920,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4596 u42 42) u102 102) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1297,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1297,Z1297⟩,⟨Z2319,Z6168,Z2319,Z2319⟩,⟨Z3196,(R Z7130 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z618,(R (R (R Z4852 u42 42) u96 96) u106 106),Z618,Z618⟩,⟨Z1411,(R Z5540 u96 96),Z1411,Z1411⟩,⟨(R u113 Z2527 113),Z6447,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z7363 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R Z7829 u104 104),(R u65 Z69 65)⟩,⟨Z864,(R Z5059 u84 84),Z864,Z864⟩,⟨(R u100 Z1847 100),(R Z5807 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6727,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z281,(R Z4014 u102 102),Z281,Z281⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z5201 u42 42) u84 84) u106 106),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2051 u36 36),Z6028,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z3024 63),Z6978,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z497,(R (R Z4664 u42 42) u106 106),Z497,Z497⟩,⟨Z1322,Z5338,Z1322,Z1322⟩,⟨Z2357,(R Z6208 u104 104),Z2357,Z2357⟩,⟨(R u127 Z3248 127),Z7192,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z678,(R (R Z4885 u42 42) u106 106),Z678,Z678⟩,⟨Z1464,Z5578,Z1464,Z1464⟩,⟨(R u49 Z2544 49),(R Z6504 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,(R Z7571 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z960 87),Z5084,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1892,Z5835,Z1892,Z1892⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6775,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4121 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1200 24),(R (R Z5236 u84 84) u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2130 u106 106),Z6071,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3094 u44 44),Z7012,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4754,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1363,(R Z5369 u96 96),Z1363,Z1363⟩,⟨(R Z2398 u102 102),(R Z6268 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3269 63),(R Z7239 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R (R Z4926 u84 84) u96 96),Z715,Z715⟩,⟨Z1507,(R Z5659 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2596 49),Z6555,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3559,(R Z7639 u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7694 u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R (R Z4995 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),Z6615,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3843,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z987 24),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1939,Z5882,Z1939,Z1939⟩,⟨(R u113 Z2946 113),Z6901,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4468,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1285,(R (R Z5277 u84 84) u102 102),Z1285,Z1285⟩,⟨(R u108 Z2287 108),Z6135,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3152 127),(R Z7107 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4792 u42 42) u106 106),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1399,Z5417,Z1399,Z1399⟩,⟨(R u108 Z2493 108),Z6347,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R Z7741 u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z786 79),Z5033,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5789 u42 42) u102 102) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6691,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R u24 Z1078 24),(R (R Z5176 u42 42) u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2028 u104 104),(R Z5988 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2992,Z6929,Z2992,Z2992⟩⟩,⟨⟨Z455,(R (R Z4624 u42 42) u106 106),Z455,Z455⟩,⟨Z1301,(R Z5300 u84 84),Z1301,Z1301⟩,⟨Z2331,Z6188,Z2331,Z2331⟩,⟨(R u118 Z3211 118),(R Z7155 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4868 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1423,(R Z5553 u102 102),Z1423,Z1423⟩,⟨(R u113 Z2531 113),Z6456,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7380 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z887,(R (R Z5064 u84 84) u102 102),Z887,Z887⟩,⟨(R u100 Z1854 100),(R Z5814 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6744,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z290,Z4032,Z290,Z290⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5205 u84 84),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R Z2056 u36 36),Z6036,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u127 Z3049 127),(R Z6983 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4700,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1329,Z5348,Z1329,Z1329⟩,⟨Z2364,Z6220,Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z7215,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,Z4894,Z689,Z689⟩,⟨Z1490,Z5586,Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R Z6519 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R Z7587 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z971 24),Z5103,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1897,(R (R Z5841 u42 42) u106 106),Z1897,Z1897⟩,⟨(R u24 Z2877 24),Z6819,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4208 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5243 u84 84),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2135,Z6080,Z2135,Z2135⟩,⟨(R u108 Z3107 108),Z7040,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4765,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1370,(R (R (R Z5383 u42 42) u102 102) u106 106),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6291,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7244 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4934 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1512,(R Z5678 u102 102),Z1512,Z1512⟩,⟨(R u113 Z2621 113),Z6567,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,(R Z7645 u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z7669 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R (R Z4945 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1517,(R (R Z5691 u42 42) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2633 113),Z6579,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3794,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z976 24),Z5113,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1920 u102 102),(R (R Z5848 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 Z2896 118),(R (R Z6832 u94 94) u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4228 u42 42) u84 84) u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1260,(R Z5250 u84 84),Z1260,Z1260⟩,⟨(R Z2214 u44 44),Z6099,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3114 108),Z7049,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z576,(R Z4772 u84 84),Z576,Z576⟩,⟨Z1382,(R Z5389 u102 102),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6307 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),Z7253,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7709 u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z5008 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1712,Z1712⟩,⟨(R u100 Z2690 100),Z6628,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3860,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1046 u23 23),(R (R (R Z5158 u42 42) u102 102) u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1983,Z5922,Z1983,Z1983⟩,⟨(R u113 Z2956 113),Z6907,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1290,(R (R Z5283 u84 84) u102 102),Z1290,Z1290⟩,⟨Z2301,Z6147,Z2301,Z2301⟩,⟨(R u127 Z3164 127),(R Z7118 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4819 u42 42) u106 106),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1404,(R (R Z5525 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2516 49),Z6416,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3355,(R Z7336 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R Z7751 u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5040 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1797 100),(R (R (R Z5796 u42 42) u102 102) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u118 Z2781 118),Z6708,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z267,Z3886,Z267,Z267⟩,⟨(R u24 Z1090 24),Z5189,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2038,Z6000,Z2038,Z2038⟩,⟨Z3009,Z6942,Z3009,Z3009⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4650 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1306,(R Z5310 u84 84),Z1306,Z1306⟩,⟨Z2345,Z6196,Z2345,Z2345⟩,⟨(R Z3226 u94 94),(R Z7177 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4875 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5559 u42 42) u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2536 113),Z6480,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,(R Z7435 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z912 u84 84),(R Z5072 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5821 u42 42) u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2834 127),Z6754,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4039,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1193 24),(R (R Z5224 u84 84) u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2105 u42 42),Z6056,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6989 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4728,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1337 u94 94),Z5359,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2377,Z6236,Z2377,Z2377⟩,⟨(R u127 Z3260 127),Z7226,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,Z4905,Z697,Z697⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5625 u42 42) u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6535,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3521,(R Z7612 u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,Z7684,(R u1 Z9 1)⟩,⟨(R u79 Z742 79),(R Z4968 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5704,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,Z6591,Z2645,Z2645⟩⟩,⟨⟨(R u100 Z174 100),Z3805,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z980,(R Z5129 u102 102),Z980,Z980⟩,⟨Z1926,Z5853,Z1926,Z1926⟩,⟨(R u49 Z2920 49),Z6844,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4248 u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1267,(R (R (R Z5259 u84 84) u96 96) u102 102),Z1267,Z1267⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨Z3119,(R Z7071 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4777 u42 42) u84 84) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1392 u95 95),Z5396,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2468,Z6316,Z2468,Z2468⟩,⟨Z3317,(R Z7265 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R (R Z7717 u94 94) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5022 u42 42) u102 102) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5737 u42 42) u96 96) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2713 49),(R Z6652 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1053 87),(R Z5163 u102 102),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2002,Z5956,Z2002,Z2002⟩,⟨Z2976,Z6911,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z440 65),(R Z4544 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1294,(R Z5289 u84 84),Z1294,Z1294⟩,⟨Z2313,Z6159,Z2313,Z2313⟩,⟨Z3183,(R Z7124 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4842 u42 42) u106 106),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1408,(R (R Z5533 u96 96) u102 102),Z1408,Z1408⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,Z7354,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R Z7799 u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5049,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,(R (R (R Z5800 u42 42) u102 102) u106 106),Z1808,Z1808⟩,⟨(R u118 Z2792 118),Z6719,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z272,Z3998,Z272,Z272⟩,⟨(R u118 Z1109 118),(R (R Z5197 u84 84) u96 96),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2045,Z6019,Z2045,Z2045⟩,⟨(R Z3015 u106 106),Z6972,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z488,(R (R Z4657 u42 42) u106 106),Z488,Z488⟩,⟨Z1316,(R Z5329 u96 96),Z1316,Z1316⟩,⟨Z2351,Z6204,Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z7184,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,Z4880,Z669,Z669⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5569 u42 42) u106 106),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6496 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z7441 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z917,(R Z5079 u102 102),Z917,Z917⟩,⟨Z1879,Z5828,Z1879,Z1879⟩,⟨(R u127 Z2846 127),Z6767,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4080 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1197 24),(R Z5231 u84 84),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2121,Z6064,Z2121,Z2121⟩,⟨Z3073,Z6997,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4744 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1343,(R Z5365 u96 96),Z1343,Z1343⟩,⟨(R (R Z2395 u102 102) u106 106),Z6256,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),Z7235,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R Z4921 u84 84),Z708,Z708⟩,⟨Z1503,(R (R Z5654 u96 96) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2577 113),(R Z6544 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3553,(R Z7635 u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R (R Z7690 u94 94) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R Z4980 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5722 u96 96) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,(R Z6604 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u100 Z185 100),Z3830,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z984,Z5137,Z984,Z984⟩,⟨Z1933,Z5864,Z1933,Z1933⟩,⟨(R u49 Z2932 49),Z6886,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4300,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1277,(R (R Z5265 u84 84) u96 96),Z1277,Z1277⟩,⟨(R u108 Z2278 108),(R Z6128 u94 94),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3138 63),(R Z7100 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z593,(R Z4783 u84 84),Z593,Z593⟩,⟨Z1396,Z5412,Z1396,Z1396⟩,⟨Z2478,Z6336,Z2478,Z2478⟩,⟨Z3321,(R Z7274 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R Z7729 u94 94),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R Z5027 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1782,(R Z5749 u96 96),Z1782,Z1782⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6664,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1074,(R (R Z5173 u42 42) u106 106),Z1074,Z1074⟩,⟨Z2019,Z5968,Z2019,Z2019⟩,⟨(R Z2989 u42 42),(R Z6921 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4604 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1298,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1298,Z1298⟩,⟨Z2326,Z6172,Z2326,Z2326⟩,⟨(R Z3198 u54 54),Z7136,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4856 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1412,(R Z5541 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2528 113),Z6448,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R Z7370 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7831 u104 104),(R u65 Z70 65)⟩,⟨Z875,(R Z5060 u84 84),Z875,Z875⟩,⟨(R u100 Z1848 100),(R Z5810 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u118 Z2801 118),Z6728,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z284,Z4018,Z284,Z284⟩,⟨(R u87 Z1167 87),(R Z5202 u84 84),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2052 u36 36),Z6031,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3025 63),Z6979,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z499,(R (R Z4668 u42 42) u106 106),Z499,Z499⟩,⟨Z1323,Z5339,Z1323,Z1323⟩,⟨Z2358,Z6211,Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7193,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z680,(R (R Z4886 u42 42) u106 106),Z680,Z680⟩,⟨Z1465,Z5581,Z1465,Z1465⟩,⟨(R u49 Z2545 49),(R (R Z6508 u94 94) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z7574,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z961 87),Z5085,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1893,(R (R Z5838 u42 42) u106 106),Z1893,Z1893⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6776,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z4124 u84 84),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1201 24),(R (R Z5238 u84 84) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2131 u106 106),Z6072,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3096 u44 44),(R Z7018 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4756,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1364,(R Z5370 u96 96),Z1364,Z1364⟩,⟨(R (R Z2399 u102 102) u106 106),Z6272,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),(R Z7240 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4928 u84 84) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1508,(R Z5660 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2597 49),Z6556,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R Z7640 u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7696 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4997,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5728 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u36 36),Z6616,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z988 24),(R Z5144 u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1942,Z5886,Z1942,Z1942⟩,⟨(R u113 Z2947 113),Z6902,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4488 u42 42) u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1286,(R (R (R (R Z5278 u42 42) u84 84) u102 102) u106 106),Z1286,Z1286⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6136,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3153 127),(R Z7111 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4796,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1400,(R Z5510 u96 96),Z1400,Z1400⟩,⟨(R Z2504 u104 104),Z6348,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3327,Z7289,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,Z7742,(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R (R Z5036 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1787 u36 36),(R Z5791 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),Z6692,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u24 Z1079 24),(R (R Z5177 u42 42) u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2029,Z5991,Z2029,Z2029⟩,⟨Z2995,Z6933,Z2995,Z2995⟩⟩,⟨⟨Z459,Z4634,Z459,Z459⟩,⟨Z1302,(R Z5303 u84 84),Z1302,Z1302⟩,⟨Z2338,(R Z6189 u94 94),Z2338,Z2338⟩,⟨(R u118 Z3214 118),(R Z7157 u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4869 u42 42) u102 102) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1424,(R Z5554 u102 102),Z1424,Z1424⟩,⟨(R u113 Z2532 113),Z6460,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,Z7392,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z888,(R (R (R Z5066 u42 42) u84 84) u106 106),Z888,Z888⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5817 u42 42) u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6748,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z294,Z4034,Z294,Z294⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5206 u84 84),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2083,Z6040,Z2083,Z2083⟩,⟨(R u127 Z3051 127),(R Z6984 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z508 u106 106),Z4710,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1330,Z5350,Z1330,Z1330⟩,⟨Z2368,Z6223,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R Z7216 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,Z4895,Z690,Z690⟩,⟨Z1493,(R (R Z5599 u96 96) u102 102),Z1493,Z1493⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6520 u94 94),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3496,Z7589,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,(R Z5104 u96 96),Z972,Z972⟩,⟨Z1911,(R (R Z5842 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u24 Z2878 24),(R Z6822 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4210 u84 84) u96 96),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 (R Z1207 u23 23) 24),(R Z5245 u84 84),(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨Z2203,Z6087,Z2203,Z2203⟩,⟨(R u108 Z3109 108),Z7041,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z562,Z4767,Z562,Z562⟩,⟨Z1371,(R Z5384 u102 102),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6292,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7245 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4935 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1513,(R Z5679 u102 102),Z1513,Z1513⟩,⟨(R u113 Z2622 113),Z6568,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,Z7648,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7670 u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z731 15),Z4948,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1519,(R (R Z5692 u42 42) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3795,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z977 24),Z5114,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1922 u102 102),(R (R Z5849 u42 42) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6835 u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z364,(R Z4236 u84 84),Z364,Z364⟩,⟨Z1262,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1262,Z1262⟩,⟨(R u108 Z2217 108),Z6100,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3115,Z7050,Z3115,Z3115⟩⟩,⟨⟨Z577,(R (R Z4773 u84 84) u96 96),Z577,Z577⟩,⟨(R Z1388 u95 95),Z5392,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6308 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),Z7254,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7711 u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R Z5009 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R Z5734 u42 42) u96 96) u106 106),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R Z2695 u84 84),(R Z6632 u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1048,(R Z5159 u102 102),Z1048,Z1048⟩,⟨Z1984,Z5930,Z1984,Z1984⟩,⟨(R u113 Z2958 113),Z6908,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4538 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1291,(R (R Z5284 u84 84) u102 102),Z1291,Z1291⟩,⟨Z2302,Z6148,Z2302,Z2302⟩,⟨(R u127 Z3165 127),(R Z7119 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4824,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1405,Z5529,Z1405,Z1405⟩,⟨(R u49 Z2517 49),Z6419,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3357,Z7340,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R Z7753 u104 104),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5041 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1798 100),(R (R (R Z5797 u42 42) u102 102) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u118 Z2783 118),Z6713,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z268,Z3978,Z268,Z268⟩,⟨Z1093,(R Z5194 u84 84),Z1093,Z1093⟩,⟨Z2039,(R Z6004 u104 104),Z2039,Z2039⟩,⟨(R Z3012 u106 106),Z6945,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4652 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1307,(R Z5311 u84 84),Z1307,Z1307⟩,⟨Z2347,Z6199,Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z7178,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4876 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1443 u96 96),Z5563,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2537 113),Z6484,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,(R Z7436 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z913 u84 84),Z5075,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1873,(R (R Z5822 u42 42) u106 106),Z1873,Z1873⟩,⟨(R u127 Z2837 127),(R Z6757 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4046,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1194 24),(R (R Z5226 u84 84) u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2107 u42 42),(R Z6059 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3063 127),(R Z6991 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4734 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1339 u94 94),Z5360,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2378,Z6244,Z2378,Z2378⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7227 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z702,(R Z4910 u96 96),Z702,Z702⟩,⟨(R Z1499 u95 95),(R (R Z5636 u42 42) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6536,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3531,(R Z7617 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,Z7686,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R Z4970 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5717 u96 96) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,Z6592,Z2647,Z2647⟩⟩,⟨⟨(R u100 Z176 100),Z3823,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z981 24),(R (R Z5131 u42 42) u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1928,Z5855,Z1928,Z1928⟩,⟨(R u49 Z2921 49),(R Z6865 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4288 u42 42) u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1268,(R (R Z5260 u84 84) u96 96),Z1268,Z1268⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6112,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3124,(R Z7075 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z589 u44 44),(R Z4780 u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1393 u95 95),(R (R Z5400 u42 42) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2469,Z6319,Z2469,Z2469⟩,⟨Z3318,Z7268,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7720 u94 94),Z35⟩,⟨(R u15 Z764 15),(R Z5024 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1737 u42 42),(R Z5738 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2717 49),Z6659,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1057,(R Z5164 u102 102),Z1057,Z1057⟩,⟨Z2003,Z5960,Z2003,Z2003⟩,⟨Z2978,Z6914,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R Z4548 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1295,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1295,Z1295⟩,⟨Z2314,Z6160,Z2314,Z2314⟩,⟨Z3184,(R Z7125 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R u108 Z611 108),Z4848,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1409,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2525 113),Z6436,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R Z7355 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3704,(R Z7800 u104 104),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5050,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R (R (R Z5801 u42 42) u102 102) u106 106),Z1817,Z1817⟩,⟨(R u118 Z2794 118),(R Z6720 u94 94),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z275,Z4002,Z275,Z275⟩,⟨(R u118 Z1112 118),(R (R Z5199 u84 84) u102 102),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2046,Z6020,Z2046,Z2046⟩,⟨(R Z3016 u106 106),Z6974,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z491,(R (R Z4658 u42 42) u106 106),Z491,Z491⟩,⟨Z1317,Z5335,Z1317,Z1317⟩,⟨Z2352,(R Z6205 u104 104),Z2352,Z2352⟩,⟨(R u63 Z3242 63),Z7185,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,(R (R Z4883 u42 42) u106 106),Z671,Z671⟩,⟨Z1447,(R (R Z5571 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2541,(R Z6500 u94 94),Z2541,Z2541⟩,⟨Z3465,(R Z7443 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z940 u23 23),Z5080,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1885,Z5832,Z1885,Z1885⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6768 u94 94),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4096 u42 42) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1198 24),(R Z5232 u84 84),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2125,Z6067,Z2125,Z2125⟩,⟨Z3082,(R Z7002 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z543 79),Z4748,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1355,(R (R (R Z5366 u42 42) u96 96) u106 106),Z1355,Z1355⟩,⟨(R (R Z2396 u102 102) u106 106),Z6260,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),Z7237,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,(R Z4923 u84 84),Z710,Z710⟩,⟨Z1504,(R Z5655 u96 96),Z1504,Z1504⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨Z3555,(R (R Z7636 u94 94) u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7691 u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R (R Z4984 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5723 u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2668 u36 36),Z6607,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z188 u84 84),Z3831,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z985,(R (R Z5139 u96 96) u102 102),Z985,Z985⟩,⟨Z1935,Z5869,Z1935,Z1935⟩,⟨(R u113 Z2940 113),(R Z6890 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4396 u42 42) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1282,(R (R Z5266 u84 84) u96 96),Z1282,Z1282⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6131,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3140 63),Z7104,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4788 u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1397,Z5413,Z1397,Z1397⟩,⟨(R Z2479 u44 44),Z6339,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3324,(R Z7275 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R Z7731 u94 94),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R (R Z5029 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1783,(R Z5750 u96 96),Z1783,Z1783⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6671,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1076,(R (R Z5174 u42 42) u106 106),Z1076,Z1076⟩,⟨(R Z2024 u104 104),Z5980,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2990 u42 42),Z6922,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4612 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1299,(R (R (R Z5296 u42 42) u84 84) u106 106),Z1299,Z1299⟩,⟨Z2328,Z6176,Z2328,Z2328⟩,⟨(R Z3201 u54 54),(R Z7145 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4857 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1413,(R Z5551 u102 102),Z1413,Z1413⟩,⟨(R u113 Z2529 113),(R Z6452 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z7374,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z885,(R Z5061 u84 84),Z885,Z885⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5811 u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6736,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z285,(R (R Z4024 u42 42) u106 106),Z285,Z285⟩,⟨(R u87 Z1168 87),(R Z5203 u84 84),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R Z2053 u36 36),Z6032,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3037 63),Z6981,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,(R (R Z4672 u42 42) u106 106),Z502,Z502⟩,⟨Z1324,(R Z5341 u96 96),Z1324,Z1324⟩,⟨Z2362,Z6212,Z2362,Z2362⟩,⟨(R u127 Z3250 127),Z7194,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z686,(R (R Z4887 u42 42) u106 106),Z686,Z686⟩,⟨Z1470,Z5582,Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R Z6511 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,Z7577,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z963,Z5086,Z963,Z963⟩,⟨Z1894,(R (R Z5839 u42 42) u106 106),Z1894,Z1894⟩,⟨Z2859,(R Z6782 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4164 u42 42) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1202 24),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2133 u106 106),(R Z6076 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3100 108),(R Z7019 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4757 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1366,(R Z5371 u96 96),Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u106 106),Z6280,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R (R Z7241 u94 94) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,(R (R (R Z4930 u42 42) u84 84) u106 106),Z719,Z719⟩,⟨Z1509,(R Z5662 u96 96),Z1509,Z1509⟩,⟨(R u49 Z2598 49),Z6559,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,(R Z7642 u94 94),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7702 u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R (R Z5003 u96 96) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5729 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u36 36),Z6619,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z989 24),(R Z5145 u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1948 u54 54),Z5890,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2952 113),Z6904,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4504,Z406,Z406⟩,⟨Z1287,(R (R Z5279 u84 84) u102 102),Z1287,Z1287⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6139,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3154 127),Z7114,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z602,Z4797,Z602,Z602⟩,⟨Z1401,(R (R Z5514 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2509 49),Z6404,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,Z7291,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,Z7744,(R u1 Z43 1)⟩,⟨(R u79 Z789 79),(R (R Z5037 u42 42) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1788 u36 36),(R Z5792 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6699,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨Z1081,Z5178,Z1081,Z1081⟩,⟨Z2032,Z5992,Z2032,Z2032⟩,⟨Z2998,Z6934,Z2998,Z2998⟩⟩,⟨⟨Z462,Z4638,Z462,Z462⟩,⟨Z1303,(R Z5307 u84 84),Z1303,Z1303⟩,⟨Z2342,(R Z6191 u94 94),Z2342,Z2342⟩,⟨Z3215,Z7167,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),(R Z4871 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1430,(R Z5555 u102 102),Z1430,Z1430⟩,⟨(R u113 Z2533 113),Z6464,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,(R Z7412 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z889,(R Z5069 u84 84),Z889,Z889⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5818 u42 42) u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2806,Z6749,Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),Z4036,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5207 u84 84),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2095,Z6043,Z2095,Z2095⟩,⟨(R u127 Z3056 127),(R (R Z6985 u94 94) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z509 u106 106),Z4712,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1334,Z5351,Z1334,Z1334⟩,⟨(R Z2369 u42 42),Z6224,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3255 127),Z7217,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,Z4897,Z691,Z691⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R (R Z5601 u42 42) u96 96) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2569 113),(R Z6524 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,(R Z7590 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z973,(R Z5106 u102 102),Z973,Z973⟩,⟨Z1912,(R (R Z5843 u42 42) u106 106),Z1912,Z1912⟩,⟨(R u24 Z2879 24),Z6825,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4212 u84 84) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,(R Z5246 u84 84),Z1235,Z1235⟩,⟨Z2204,Z6088,Z2204,Z2204⟩,⟨(R u108 Z3111 108),(R Z7042 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z565,(R Z4768 u84 84),Z565,Z565⟩,⟨Z1375,(R Z5386 u102 102),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6300,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7247 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4936 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1514,Z5683,Z1514,Z1514⟩,⟨(R u113 Z2623 113),Z6571,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,Z7649,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28172 ok28172)
