import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s19711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135043458626453624) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 1004400582565707784) (lf 1400875) (lf 1400875)) (node (lf 990910679573217428) (lf 7969903257133114802212) (lf 990910679573217428) (lf 990910679573217428)) (lf 1153060609606779068)) (node (node (lf 756683911430455428) (lf 9150404801462079504412) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 499763) (lf 1004423674323501094) (lf 499763) (lf 499763)) (node (lf 123709890928797) (lf 990895279094595644) (lf 123709890928797) (lf 123709890928797)) (lf 3227941)) (node (node (lf 5704491029) (lf 9298122875837170237480) (lf 5704491029) (lf 5704491029)) (node (lf 516155) (lf 122610042896472) (lf 516155) (lf 516155)) (lf 1892455) (lf 3228003)) (node (node (lf 270359) (lf 131955220676686) (lf 270359) (lf 270359)) (node (lf 53331750412305) (lf 7674584206371291693076) (lf 53331750412305) (lf 53331750412305)) (lf 1990771) (lf 1116999921515298860))) (node (node (node (lf 1597575) (lf 8264916043329066860560) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 122608700391436) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798002144061472918) (lf 846767996659007526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1153058960071049438)) (node (node (lf 9887652997286160605194) (lf 8043744272225569259548) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 101717107957927) (lf 1004411580500721714) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 990906274479308880) (lf 1843297) (lf 1843297)) (lf 3506487)) (node (node (lf 1499287) (lf 117659287601196) (lf 1499287) (lf 1499287)) (node (lf 1613893) (lf 828737105206640648) (lf 1613893) (lf 1613893)) (lf 108807751488355205487820840) (lf 3252619)) (node (node (lf 417827) (lf 138553095848026) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 7231970434992514236436) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1024085) (lf 1080971125435793466))) (node (node (node (lf 11074084997) (lf 119856431841296) (lf 11074084997) (lf 11074084997)) (node (lf 12617883812) (lf 1004417076045676564) (lf 12617883812) (lf 12617883812)) (node (lf 51133398278219) (lf 7231952437086679138354) (lf 51133398278219) (lf 51133398278219)) (lf 3162371)) (node (node (lf 7600842263877932630150) (lf 8043555127638289121320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622825) (lf 122608163848252) (lf 16711622825) (lf 16711622825)) (lf 942183) (lf 3260743)) (node (node (lf 118759605059732) (lf 8855446056262632734764) (lf 118759605059732) (lf 118759605059732)) (node (lf 1035945575395639430) (lf 936838887815544844) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727060930605) (lf 13087408144)) (node (node (lf 100617059377319) (lf 9150566961834990714964) (lf 100617059377319) (lf 100617059377319)) (node (lf 1744981) (lf 7453232293481722200100) (lf 1744981) (lf 1744981)) (lf 8121032761) (lf 1008919579315667022))) (node (node (node (lf 11208351879) (lf 9150593946049359642640) (lf 11208351879) (lf 11208351879)) (node (lf 3020234769) (lf 1004421475165995044) (lf 3020234769) (lf 3020234769)) (node (lf 53332555816989) (lf 97863783481394) (lf 53332555816989) (lf 53332555816989)) (lf 3326221)) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (node (lf 1548349) (lf 1004418179181199434) (lf 1548349) (lf 1548349)) (lf 1990851) (lf 3277145)) (node (node (lf 14698111115) (lf 9150539923744552026166) (lf 14698111115) (lf 14698111115)) (node (lf 14765654218) (lf 101162317971468) (lf 14765654218) (lf 14765654218)) (lf 16040714415) (lf 1116999920441557020)) (node (node (lf 3825541157) (lf 9298276025712291807322) (lf 3825541157) (lf 3825541157)) (node (lf 6241820741) (lf 7748434241857140441124) (lf 6241820741) (lf 6241820741)) (lf 16980598971) (lf 1117010363385823267)))) (node (node (node (node (lf 548869) (lf 9150287701274697891856) (lf 548869) (lf 548869)) (node (lf 96218878664843) (lf 1004413776705437704) (lf 96218878664843) (lf 96218878664843)) (node (lf 1761367) (lf 936838889694953508) (lf 1761367) (lf 1761367)) (lf 909375)) (node (node (lf 2885787659) (lf 117658213859356) (lf 2885787659) (lf 2885787659)) (node (lf 499769) (lf 1004403883382341674) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 945863680867319876) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 117108525670547) (lf 9298239969427482083368) (lf 117108525670547) (lf 117108525670547)) (node (lf 17181409464) (lf 972852292208394248) (lf 17181409464) (lf 17181409464)) (lf 7047274535) (lf 3211625)) (node (node (lf 1269903) (lf 123159530176596) (lf 1269903) (lf 1269903)) (node (lf 16174948559) (lf 6936777493816350752788) (lf 16174948559) (lf 16174948559)) (lf 7718199347) (lf 927848737299611694))) (node (node (node (lf 7158066364012550996100) (lf 95667175669776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 122609640030220) (lf 7315234853) (lf 7315234853)) (node (lf 66526426882133) (lf 936839988938145830) (lf 66526426882133) (lf 66526426882133)) (lf 8658067553)) (node (node (lf 3154255887) (lf 9150566931048665137180) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277862) (lf 122607492759602) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 106390194929471084095537184) (lf 3506491)) (node (node (lf 14429905047) (lf 138550008840236) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565910645915652) (lf 7969885227341442498568) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1925227) (lf 3219847)) (node (node (lf 1466531) (lf 136355548954736) (lf 1466531) (lf 1466531)) (node (lf 120410953392339) (lf 7969876226739257507860) (lf 120410953392339) (lf 120410953392339)) (lf 8121147447) (lf 14228676692))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 122605479460884) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 828760194950823986) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3285391)) (node (node (lf 44531361882121) (lf 9297933724652820332584) (lf 44531361882121) (lf 44531361882121)) (node (lf 94902964506261946789871642) (lf 1004418178778546244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1892581) (lf 3244363)) (node (node (lf 1946378259) (lf 9298276000423524368428) (lf 1946378259) (lf 1946378259)) (node (lf 50033081278475) (lf 90167201529868) (lf 50033081278475) (lf 50033081278475)) (lf 13429788191944845590572) (lf 1116999919636250640)) (node (node (lf 8486322024707362447522) (lf 9298167936022699835476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933972369429) (lf 747687705076613156) (lf 48933972369429) (lf 48933972369429)) (lf 140754200477912) (lf 963886881576763476))) (node (node (node (lf 13356032135) (lf 6346436651858344083484) (lf 13356032135) (lf 13356032135)) (node (lf 1369155862459154472) (lf 122606553202724) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 68725987057749) (lf 7969876246530466807864) (lf 68725987057749) (lf 68725987057749)) (lf 3277077)) (node (node (lf 10134659219) (lf 136350717116456) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 122609103372362) (lf 4094009373) (lf 4094009373)) (lf 7315726437) (lf 3490139)) (node (node (lf 33537050976269) (lf 131953878499386) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535523139655) (lf 107759119400972) (lf 44535523139655) (lf 44535523139655)) (lf 7584211053) (lf 11275624488)) (node (node (lf 3825541129) (lf 9298276037806919712880) (lf 3825541129) (lf 3825541129)) (node (lf 121510599237843) (lf 7674674287159932289060) (lf 121510599237843) (lf 121510599237843)) (lf 16846119099) (lf 1080983770423492698)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855193839290336739344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 122604674154504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834326425623) (lf 972867686445547556) (lf 47834326425623) (lf 47834326425623)) (lf 2105583)) (node (node (lf 11476885643) (lf 136349911810076) (lf 11476885643) (lf 11476885643)) (node (lf 4093943829) (lf 1004417077522071594) (lf 4093943829) (lf 4093943829)) (node (lf 794719) (lf 990899677141106756) (lf 794719) (lf 794719)) (lf 3195179)) (node (node (lf 117108525670533) (lf 8855220876281263800364) (lf 117108525670533) (lf 117108525670533)) (node (lf 565315) (lf 6789140484234552836104) (lf 565315) (lf 565315)) (lf 16577781959) (lf 3195245)) (node (node (lf 1826959) (lf 119861129461846) (lf 1826959) (lf 1826959)) (node (lf 16174948497) (lf 7969795161945964691476) (lf 16174948497) (lf 16174948497)) (lf 8389599347) (lf 1116999921649516590))) (node (node (node (lf 2483101701) (lf 100065222246416) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 14966161420) (lf 33538124849165) (lf 33538124849165)) (node (lf 1549304248486510676) (lf 91266713714726) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 17249050865)) (node (node (lf 5301985295) (lf 9150666010240467468316) (lf 5301985295) (lf 5301985295)) (node (lf 3825655849) (lf 1004423675531460664) (lf 3825655849) (lf 3825655849)) (lf 141302345441489) (lf 3178821)) (node (node (lf 14563860617) (lf 9150539918246993887276) (lf 14563860617) (lf 14563860617)) (node (lf 1026937276495052932) (lf 74774039298056) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7181262891) (lf 3506557)) (node (node (lf 1026915284316102818) (lf 8265096221399022469198) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 120410819158163) (lf 7969939277134040809492) (lf 120410819158163) (lf 120410819158163)) (lf 16577880279) (lf 15033172003))) (node (node (node (lf 2617319431) (lf 8855391997673941401616) (lf 2617319431) (lf 2617319431)) (node (lf 130853629149326) (lf 1004400584444756004) (lf 130853629149326) (lf 130853629149326)) (node (lf 9224371956933029675210) (lf 8117414167024857743410) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529)) (node (node (lf 82209907356971112272592904) (lf 8264925063722461151272) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 103916399648939) (lf 122608700719172) (lf 103916399648939) (lf 103916399648939)) (lf 1876131) (lf 3490127)) (node (node (lf 6107389979) (lf 136351119769646) (lf 6107389979) (lf 6107389979)) (node (lf 14698504331) (lf 91266713174028) (lf 14698504331) (lf 14698504331)) (lf 7584210991) (lf 927848736091652124)) (node (node (lf 1384489) (lf 8265123247394833252438) (lf 1384489) (lf 1384489)) (node (lf 5704933445) (lf 7748398213060121411620) (lf 5704933445) (lf 5704933445)) (lf 140754200232120) (lf 1080980471888609364))) (node (node (node (lf 9740061023700435124228) (lf 9150341751067296202780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816619585683) (lf 1004403883113906214) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492374438441811996) (lf 972878681561825336) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3490077)) (node (node (lf 12013723795) (lf 9150512894450206359592) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 122609505992784) (lf 12685107357) (lf 12685107357)) (lf 893029) (lf 3375457)) (node (node (lf 85837127663781805736230924) (lf 8265105217603160948794) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 100949364644900102929432590) (lf 114356457701388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7584194665) (lf 1080971124227833896)) (node (node (lf 101716168335525) (lf 122608834625599) (lf 101716168335525) (lf 101716168335525)) (node (lf 121510330785941) (lf 7969840206738331500580) (lf 121510330785941) (lf 121510330785941)) (lf 8658067549) (lf 1117015863829921888)))) (node (node (node (node (lf 1597573) (lf 6862963493724590800912) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 122606686879756) (lf 3020251173) (lf 3020251173)) (node (lf 119311441748167) (lf 6789203551122010554406) (lf 119311441748167) (lf 119311441748167)) (lf 2056415)) (node (node (lf 15944059559947) (lf 8043735265026314502172) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 122606955855914) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 972886378411655238) (lf 1843423) (lf 1843423)) (lf 3211569)) (node (node (lf 3691175943) (lf 9150404810258172526636) (lf 3691175943) (lf 3691175943)) (node (lf 1614019) (lf 747672311913824264) (lf 1614019) (lf 1614019)) (lf 66528037642343) (lf 3342701)) (node (node (lf 6509830161) (lf 138552827412566) (lf 6509830161) (lf 6509830161)) (node (lf 63228026200147) (lf 7674674278363839266836) (lf 63228026200147) (lf 63228026200147)) (lf 8389599317) (lf 1116999922186387510))) (node (node (node (lf 4630618117) (lf 7896044212248988041232) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 1004400583371014164) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101272277) (lf 7969876238833885413418) (lf 15101272277) (lf 15101272277)) (lf 2105593)) (node (node (lf 13892722831) (lf 6862963506918730334248) (lf 13892722831) (lf 13892722831)) (node (lf 1515703) (lf 1004411581171810364) (lf 1515703) (lf 1515703)) (lf 1153045214564909264) (lf 3293509)) (node (node (lf 14564139157) (lf 8265123224305089069100) (lf 14564139157) (lf 14564139157)) (node (lf 12027736550504384708614) (lf 765702099425329164) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15772246187) (lf 3408255)) (node (node (lf 1368103) (lf 9150666037728258162766) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 990873288862040084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147497) (lf 16644595832))) (node (node (node (lf 9597689991) (lf 8855401004873196158992) (lf 9597689991) (lf 9597689991)) (node (lf 7583686701) (lf 1004411579561197604) (lf 7583686701) (lf 7583686701)) (node (lf 9224371956382669815962) (lf 882803390479368242) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178765)) (node (node (lf 13959831694) (lf 102265856147496) (lf 13959831694) (lf 13959831694)) (node (lf 102816351084699) (lf 1004423676470984774) (lf 102816351084699) (lf 102816351084699)) (lf 1892515) (lf 3277139)) (node (node (lf 14698127515) (lf 9150666020136072118318) (lf 14698127515) (lf 14698127515)) (node (lf 14832722117) (lf 97863514603532) (lf 14832722117) (lf 14832722117)) (lf 16175194319) (lf 1008913529384468508)) (node (node (lf 3825541159) (lf 9150593986731289870426) (lf 3825541159) (lf 3825541159)) (node (lf 6241853525) (lf 6789203550022498926628) (lf 6241853525) (lf 6241853525)) (lf 8255332443) (lf 1135023667417153620))) (node (node (node (lf 11342520455) (lf 9150359765465805717532) (lf 11342520455) (lf 11342520455)) (node (lf 1089971177395601554) (lf 1004413778718703654) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980353243) (lf 882808888037507132) (lf 16980353243) (lf 16980353243)) (lf 3490079)) (node (node (lf 14161436819) (lf 8855392010868080934952) (lf 14161436819) (lf 14161436819)) (node (lf 16980091053) (lf 122609640210514) (lf 16980091053) (lf 16980091053)) (lf 827429) (lf 3514795)) (node (node (lf 103364630364308) (lf 116562057658446) (lf 103364630364308) (lf 103364630364308)) (node (lf 8781650092566125265038) (lf 6125057704176870785044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17181843694) (lf 13087637548)) (node (node (lf 101166412513444) (lf 1004384089891045384) (lf 101166412513444) (lf 101166412513444)) (node (lf 119311307415701) (lf 7969876235535350530084) (lf 119311307415701) (lf 119311307415701)) (lf 139105067049149) (lf 1117024657037197347))))) (node (node (node (node (node (lf 90117) (lf 6198808649475800924176) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 1004406080123928584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972894631594852500) (lf 909817291662245924) (lf 972894631594852500) (lf 972894631594852500)) (lf 139104999932092)) (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (node (lf 3422855189) (lf 122606687420454) (lf 3422855189) (lf 3422855189)) (node (lf 16980386013) (lf 103361341620284) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 10182981046450943836164) (lf 9150593959243499175976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516151) (lf 122610311299164) (lf 516151) (lf 516151)) (lf 7449944167) (lf 3309923)) (node (node (lf 221199) (lf 138552290541646) (lf 221199) (lf 221199)) (node (lf 62127843434513) (lf 7969732111551181389844) (lf 62127843434513) (lf 62127843434513)) (lf 942163) (lf 1135014320024813612))) (node (node (node (lf 1204363) (lf 8855211853688846254096) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 122608834625548) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 7969876236634862157862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105473)) (node (node (lf 9887652997285959254020) (lf 8265105201110486532124) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107859607) (lf 1004413779524010034) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555800657) (lf 8117540285406610391122) (lf 53332555800657) (lf 53332555800657)) (lf 3522871)) (node (node (lf 1761431) (lf 123156845821996) (lf 1761431) (lf 1761431)) (node (lf 1459221260487139394) (lf 846751503716155400) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 13282160193960349040680) (lf 3375481)) (node (node (lf 1351843) (lf 131956428636256) (lf 1351843) (lf 1351843)) (node (lf 102157552558725185994768402) (lf 7748479269057321205780) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 13724936103172049240148) (lf 1116999922454822970))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1004418175557320724) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 7305739413381651562546) (lf 67626206978123) (lf 67626206978123)) (lf 3187075)) (node (node (lf 1187857) (lf 8264916056523206393896) (lf 1187857) (lf 1187857)) (node (lf 2039993) (lf 1004411581708681284) (lf 2039993) (lf 2039993)) (lf 942187) (lf 3293511)) (node (node (lf 118759605059720) (lf 9150593961442522431532) (lf 118759605059720) (lf 118759605059720)) (node (lf 8486466157489704943750) (lf 945846087204503564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13429788193594314408036) (lf 954870333050617872)) (node (node (lf 96218610196615) (lf 9298140914424935563348) (lf 96218610196615) (lf 96218610196615)) (node (lf 51133264076883) (lf 7674593222366639472676) (lf 51133264076883) (lf 51133264076883)) (lf 8120901689) (lf 1080977173353726030))) (node (node (node (lf 13355835527) (lf 9150666003643397701648) (lf 13355835527) (lf 13355835527)) (node (lf 7583670313) (lf 1004423674189283364) (lf 7583670313) (lf 7583670313)) (node (lf 68725718605909) (lf 7969840217733447778360) (lf 68725718605909) (lf 68725718605909)) (lf 3490065)) (node (node (lf 5570207763) (lf 117659019165736) (lf 5570207763) (lf 5570207763)) (node (lf 4094124061) (lf 1004421477716131914) (lf 4094124061) (lf 4094124061)) (lf 1990819) (lf 3342681)) (node (node (lf 14698373275) (lf 8265105215404137693238) (lf 14698373275) (lf 14698373275)) (node (lf 14765605060) (lf 972880879511109644) (lf 14765605060) (lf 14765605060)) (lf 8855513644349823500462) (lf 1135014318951071772)) (node (node (lf 2751766537) (lf 9150666047623862812768) (lf 2751766537) (lf 2751766537)) (node (lf 51132995510293) (lf 7969795170742057713700) (lf 51132995510293) (lf 51132995510293)) (lf 16846315739) (lf 1117010368419266646)))) (node (node (node (node (lf 155655) (lf 6346436645261274316816) (lf 155655) (lf 155655)) (node (lf 129204361732267) (lf 1004417075240370184) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106587207) (lf 7969939285930133831716) (lf 48934106587207) (lf 48934106587207)) (lf 115457138689183988937637950)) (node (node (lf 5033271307) (lf 119857237147676) (lf 5033271307) (lf 5033271307)) (node (lf 3825508373) (lf 1004406082405629994) (lf 3825508373) (lf 3825508373)) (node (lf 16980353181) (lf 8117540277710028996676) (lf 16980353181) (lf 16980353181)) (lf 3227943)) (node (node (lf 10537312389) (lf 9298275998224501112872) (lf 10537312389) (lf 10537312389)) (node (lf 17181409464) (lf 74773770108936) (lf 17181409464) (lf 17181409464)) (lf 6912794663) (lf 3309929)) (node (node (lf 1826971) (lf 131955623329876) (lf 1826971) (lf 1826971)) (node (lf 14027448465) (lf 7305712375291212873748) (lf 14027448465) (lf 14027448465)) (lf 16577880243) (lf 954870335063883822))) (node (node (node (lf 1089541) (lf 7895990169053459496976) (lf 1089541) (lf 1089541)) (node (lf 4094009357) (lf 122610042732556) (lf 4094009357) (lf 4094009357)) (node (lf 66526963769431) (lf 972868785957175334) (lf 66526963769431) (lf 66526963769431)) (lf 8658034801)) (node (node (lf 5301739535) (lf 9298140883638609985564) (lf 5301739535) (lf 5301739535)) (node (lf 1107986675685277846) (lf 1004411580903374904) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 106390194929471084095471648) (lf 3522875)) (node (node (lf 10134659209) (lf 9150512896649229615148) (lf 10134659209) (lf 10134659209)) (node (lf 11953940565910645915652) (lf 7969903241739952013320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7315742795) (lf 3375485)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (node (lf 133605092925651) (lf 882786897804951572) (lf 133605092925651) (lf 133605092925651)) (lf 7986798647) (lf 14362001443))) (node (node (node (lf 1105927) (lf 7896134284241535614992) (lf 1105927) (lf 1105927)) (node (lf 131403384971407) (lf 122605479493652) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439179) (lf 828760195219259442) (lf 121510733439179) (lf 121510733439179)) (lf 3293443)) (node (node (lf 5435957261) (lf 95668786282536) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 1004421477313478724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1925349) (lf 3260747)) (node (node (lf 3959660571) (lf 102266258800686) (lf 3959660571) (lf 3959660571)) (node (lf 12175328513094792527882) (lf 891803990382395404) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13429788193594314358828) (lf 878294296783290396)) (node (node (lf 8486285992611741450374) (lf 9150666041026793046100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995625029) (lf 747687705345048612) (lf 51132995625029) (lf 51132995625029)) (lf 140754200477880) (lf 981901280086278228))) (node (node (node (lf 7305658333200028598407) (lf 92369446043676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11216124825265393434640) (lf 122606553235492) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 53332555767837) (lf 7453376419664914595896) (lf 53332555767837) (lf 53332555767837)) (lf 3326229)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (node (lf 8389107741) (lf 1004418179583852624) (lf 8389107741) (lf 8389107741)) (lf 860261) (lf 3539291)) (node (node (lf 51129237020685) (lf 136351925076026) (lf 51129237020685) (lf 51129237020685)) (node (lf 61028331806791) (lf 972886377069330444) (lf 61028331806791) (lf 61028331806791)) (lf 62129856913489) (lf 13087604776)) (node (node (lf 7046897705) (lf 122605479125012) (lf 7046897705) (lf 7046897705)) (node (lf 119311307530437) (lf 7748461263454904713252) (lf 119311307530437) (lf 119311307530437)) (lf 9298289549712696230074) (lf 1117012562409111587)))) (node (node (node (node (lf 1106053) (lf 9150341744470226436112) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 122604674187272) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 103367511432038939215151174) (lf 972867686713983012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105567)) (node (node (lf 13624369291) (lf 138548935098396) (lf 13624369291) (lf 13624369291)) (node (lf 499749) (lf 1004418177033715754) (lf 499749) (lf 499749)) (node (lf 778331) (lf 107759388131396) (lf 778331) (lf 778331)) (lf 3244331)) (node (node (lf 954848892909928580) (lf 9150368781461153497132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 581699) (lf 7969732104954111623176) (lf 581699) (lf 581699)) (lf 16577781927) (lf 3244397)) (node (node (lf 122056126677134) (lf 123159664394326) (lf 122056126677134) (lf 122056126677134)) (node (lf 1080987069898670224) (lf 801722104512135188) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 991347) (lf 13087719478))) (node (node (node (lf 4630585349) (lf 7896026197850478526480) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 1004392886789505044) (lf 59927477723173) (lf 59927477723173)) (node (lf 14564384981) (lf 7305739408983605051434) (lf 14564384981) (lf 14564384981)) (lf 17249050849)) (node (node (lf 9731956875) (lf 9298239962830412316700) (lf 9731956875) (lf 9731956875)) (node (lf 8120639543) (lf 122607895380024) (lf 8120639543) (lf 8120639543)) (lf 1013431976714764496) (lf 3195205)) (node (node (lf 14564139159) (lf 9298113870836938735660) (lf 14564139159) (lf 14564139159)) (node (lf 1630279) (lf 828743699054886924) (lf 1630279) (lf 1630279)) (lf 16040943819) (lf 3539325)) (node (node (lf 8412490009117514285188) (lf 9150539936938691559502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120410953375891) (lf 945837292588253204) (lf 120410953375891) (lf 120410953375891)) (lf 16577781975) (lf 15033983072))) (node (node (node (lf 4764803079) (lf 9150539902853831098384) (lf 4764803079) (lf 4764803079)) (node (lf 130853629116558) (lf 1004403882979688484) (lf 130853629116558) (lf 130853629116558)) (node (lf 8191345281055680184474) (lf 7305793456577180106802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227913)) (node (node (lf 114908697059465) (lf 8855220874082240544808) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916399648923) (lf 1004413780866187334) (lf 103916399648923) (lf 103916399648923)) (lf 1925351) (lf 3539279)) (node (node (lf 10537361555) (lf 138550143057966) (lf 10537361555) (lf 10537361555)) (node (lf 8634058124478159274122) (lf 972870983906312204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7449731119) (lf 954870333855924252)) (node (node (lf 2751782949) (lf 8855446079352376918102) (lf 2751782949) (lf 2751782949)) (node (lf 46734814781461) (lf 7969759141945038684196) (lf 46734814781461) (lf 46734814781461)) (lf 2056315) (lf 1117009263874179107))) (node (node (node (lf 1188972292462395396) (lf 6420241642551826022428) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 133603213598867) (lf 1004406082137194534) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101305051) (lf 7305793462074738245692) (lf 15101305051) (lf 15101305051)) (lf 3522845)) (node (node (lf 14161207443) (lf 7896161319033439420456) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 122609506025552) (lf 16980091067) (lf 16980091067)) (lf 7315693637) (lf 3408225)) (node (node (lf 103914386186389) (lf 9150566947541339553850) (lf 103914386186389) (lf 103914386186389)) (node (lf 8781650092566125297862) (lf 990907372917112844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584194641) (lf 1116999921246863400)) (node (node (lf 92919941079177) (lf 122610042732607) (lf 92919941079177) (lf 92919941079177)) (node (lf 117112149942421) (lf 846766897147379748) (lf 117112149942421) (lf 117112149942421)) (lf 8389501021) (lf 1117015860944044099)))) (node (node (node (node (lf 1138823) (lf 94567664025616) (lf 1138823) (lf 1138823)) (node (lf 3020251149) (lf 122606955347980) (lf 3020251149) (lf 3020251149)) (node (lf 9076798002144061571270) (lf 7305712385186817523750) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023663)) (node (node (lf 15944059559941) (lf 8265096193911231774748) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407855654) (lf 122606955888682) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827035) (lf 972888577166475338) (lf 1827035) (lf 1827035)) (lf 3244337)) (node (node (lf 5838921751) (lf 9150422824656682041388) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 747672312182259720) (lf 1630403) (lf 1630403)) (lf 62129454243881) (lf 3285391)) (node (node (lf 303139) (lf 123159932829786) (lf 303139) (lf 303139)) (node (lf 63228026216531) (lf 7748461254658811691028) (lf 63228026216531) (lf 63228026216531)) (lf 1024121) (lf 1135014320695902262))) (node (node (node (lf 4630683653) (lf 9150422809263519252496) (lf 4630683653) (lf 4630683653)) (node (lf 103365704237220) (lf 1004410478975811604) (lf 103365704237220) (lf 103365704237220)) (node (lf 16711885013) (lf 7969930282029413957674) (lf 16711885013) (lf 16711885013)) (lf 17248952545)) (node (node (lf 11745222795) (lf 94569274638376) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 1004413780195098684) (lf 16711622839) (lf 16711622839)) (lf 843877) (lf 3342661)) (node (node (lf 14564139145) (lf 8855419034664868462636) (lf 14564139145) (lf 14564139145)) (node (lf 1035945575865442498) (lf 828752495148040204) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1126030764498567338) (lf 3441023)) (node (node (lf 30239724216359) (lf 9150548947436481200212) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929188018558074372242) (lf 81371109064724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8658034793) (lf 16913031292))) (node (node (node (lf 10134560903) (lf 9150548910053085855760) (lf 10134560903) (lf 10134560903)) (node (lf 3154452497) (lf 1004413778584485924) (lf 3154452497) (lf 3154452497)) (node (lf 1810525) (lf 8117540267814424346674) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 114358941237384) (lf 7896044225443127574568) (lf 114358941237384) (lf 114358941237384)) (node (lf 1126003273486450842) (lf 122608834904134) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1990891) (lf 3408215)) (node (node (lf 12550627475) (lf 9150422830154240180278) (lf 12550627475) (lf 12550627475)) (node (lf 14832771269) (lf 97863783038988) (lf 14832771269) (lf 14832771269)) (lf 16175194287) (lf 1080971123422527516)) (node (node (lf 2751782921) (lf 9298167939321234718810) (lf 2751782921) (lf 2751782921)) (node (lf 5973385285) (lf 6936777502612443775012) (lf 5973385285) (lf 5973385285)) (lf 8255135803) (lf 981902379597906006))) (node (node (node (lf 9731907717) (lf 9297933718055750565916) (lf 9731907717) (lf 9731907717)) (node (lf 1089973376418857106) (lf 1004417077253636134) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832853149) (lf 891816087292264508) (lf 14832853149) (lf 14832853149)) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 9150539916047970631720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091037) (lf 122609640243282) (lf 16980091037) (lf 16980091037)) (lf 6778560549) (lf 3539297)) (node (node (lf 120956816408724) (lf 117661569302606) (lf 120956816408724) (lf 120956816408724)) (node (lf 8781650092016033906830) (lf 6567779561946705330196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175186128) (lf 954870334929666092)) (node (node (lf 92919873962120) (lf 1004392885984198664) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510330671253) (lf 882795693897973796) (lf 121510330671253) (lf 121510330671253)) (lf 140754468946140) (lf 1117024662070427760))))) (node (node (node (node (node (lf 155653) (lf 6346382602065745772560) (lf 155653) (lf 155653)) (node (lf 90068884532266470469812234) (lf 1004410478170505224) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 990909030104334484) (lf 7969930278730879074340) (lf 990909030104334484) (lf 990909030104334484)) (lf 140754468700348)) (node (node (lf 1006739467) (lf 9150422815860589019164) (lf 1006739467) (lf 1006739467)) (node (lf 417829) (lf 122606687453222) (lf 417829) (lf 417829)) (node (lf 15101304989) (lf 7969885260326791331908) (lf 15101304989) (lf 15101304989)) (lf 3326245)) (node (node (lf 10537312403) (lf 9298167911833444024360) (lf 10537312403) (lf 10537312403)) (node (lf 17248526521) (lf 122610311331932) (lf 17248526521) (lf 17248526521)) (lf 7986815079) (lf 3342691)) (node (node (lf 86441664369572614215221262) (lf 117661971955796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 738671709728833556) (lf 62128917192721) (lf 62128917192721)) (lf 942131) (lf 878301994572759086))) (node (node (node (lf 1597579) (lf 9150359758868735950864) (lf 1597579) (lf 1597579)) (node (lf 4094009381) (lf 122609103093772) (lf 4094009381) (lf 4094009381)) (node (lf 1777753) (lf 909818391173873702) (lf 1777753) (lf 1777753)) (lf 8658067577)) (node (node (lf 9887652997286160605188) (lf 9150548916650155622428) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 100617327796375) (lf 1004423675128807474) (lf 100617327796375) (lf 100617327796375)) (node (lf 106390194929471084095537232) (lf 118754504409176) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3359035)) (node (node (lf 14429642899) (lf 131952938975276) (lf 14429642899) (lf 14429642899)) (node (lf 1459212463387459588) (lf 846751503984590856) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 13282196222757368004648) (lf 3449251)) (node (node (lf 1368227) (lf 136354475212896) (lf 1368227) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 7969840197942238478356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023543) (lf 1135014320964337722))) (node (node (node (lf 11074183301) (lf 131951059927056) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 1004421474092253204) (lf 3154468903) (lf 3154468903)) (node (lf 50033349713947) (lf 7748461271151486107698) (lf 50033349713947) (lf 50033349713947)) (lf 3195139)) (node (node (lf 1140973581) (lf 8855211866882985787432) (lf 1140973581) (lf 1140973581)) (node (lf 16711622825) (lf 1004413780731969604) (lf 16711622825) (lf 16711622825)) (lf 876611) (lf 3162443)) (node (node (lf 118759605043336) (lf 9298167914032467279916) (lf 118759605043336) (lf 118759605043336)) (node (lf 1663051) (lf 972867685371379724) (lf 1663051) (lf 1663051)) (lf 13429734148749317144620) (lf 981891930814890000)) (node (node (lf 127005338443943) (lf 8855446078252865290324) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933972369477) (lf 7969741127546529169444) (lf 48933972369477) (lf 48933972369477)) (lf 70926621024345) (lf 1117005970372755534))) (node (node (node (lf 11208417415) (lf 9298239956233342550032) (lf 11208417415) (lf 11208417415)) (node (lf 7583670289) (lf 90166933315620) (lf 7583670289) (lf 7583670289)) (node (lf 51133398294557) (lf 7305793459875714990136) (lf 51133398294557) (lf 51133398294557)) (lf 3178773)) (node (node (lf 5570224147) (lf 123156577386536) (lf 5570224147) (lf 5570224147)) (node (lf 8389107771) (lf 1004423676739420234) (lf 8389107771) (lf 8389107771)) (lf 8929278100447367282850) (lf 3359067)) (node (node (lf 8043618171440365453450) (lf 9150593966940080570422) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14765654212) (lf 103361341259788) (lf 14765654212) (lf 14765654212)) (lf 1974385) (lf 878296496611885096)) (node (node (lf 7046766629) (lf 9298240000213807661152) (lf 7046766629) (lf 7046766629)) (node (lf 6241820693) (lf 801730900605157412) (lf 6241820693) (lf 6241820693)) (lf 16846315707) (lf 1135024766928781398)))) (node (node (node (node (lf 155659) (lf 6420223621556246741008) (lf 155659) (lf 155659)) (node (lf 102815948431499) (lf 1004418174752014344) (lf 102815948431499) (lf 102815948431499)) (node (lf 48934106587159) (lf 945846088949710884) (lf 48934106587159) (lf 48934106587159)) (lf 2105595)) (node (node (lf 5033517067) (lf 123155772080156) (lf 5033517067) (lf 5033517067)) (node (lf 466981) (lf 1004410480452206634) (lf 466981) (lf 466981)) (node (lf 9298167940976811344028) (lf 972885278631592004) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3309863)) (node (node (lf 14295474325) (lf 95669054717996) (lf 14295474325) (lf 14295474325)) (node (lf 2097340) (lf 666607518621007880) (lf 2097340) (lf 2097340)) (lf 16040911047) (lf 3342697)) (node (node (lf 1237135) (lf 136353669906516) (lf 1237135) (lf 1237135)) (node (lf 16175079633) (lf 7674647256766074994708) (lf 16175079633) (lf 16175079633)) (lf 16846315699) (lf 963877534318641198))) (node (node (node (lf 872488965) (lf 8855220860888101011472) (lf 872488965) (lf 872488965)) (node (lf 7315365933) (lf 122610311200780) (lf 7315365933) (lf 7315365933)) (node (lf 66526963769429) (lf 972868786225610790) (lf 66526963769429) (lf 66526963769429)) (lf 8658034785)) (node (node (lf 5301723147) (lf 9150593952646429409308) (lf 5301723147) (lf 5301723147)) (node (lf 1107986675685179542) (lf 1004413779926663224) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 106390194929471083827036192) (lf 3350935)) (node (node (lf 14563860629) (lf 8265096202707324796972) (lf 14563860629) (lf 14563860629)) (node (lf 15369674949) (lf 972852293282758664) (lf 15369674949) (lf 15369674949)) (lf 7315742763) (lf 3391869)) (node (node (lf 88255274378863047984037892) (lf 138555109113976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211795902611) (lf 7969903248337021779988) (lf 118211795902611) (lf 118211795902611)) (lf 7986667575) (lf 14362894422))) (node (node (node (lf 1006706695) (lf 9150512881256066826256) (lf 1006706695) (lf 1006706695)) (node (lf 96218677297294) (lf 1004393987374891044) (lf 96218677297294) (lf 96218677297294)) (node (lf 138003542139091) (lf 7674692309255023198258) (lf 138003542139091) (lf 138003542139091)) (lf 3318163)) (node (node (lf 5435957257) (lf 7822203205952626606120) (lf 5435957257) (lf 5435957257)) (node (lf 94905178124558541550665754) (lf 1004423676336767044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1990885) (lf 3293515)) (node (node (lf 6107144219) (lf 123156980039726) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519691862294538) (lf 972868784883023884) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1957999) (lf 878296495806578716)) (node (node (lf 8486322021408760414342) (lf 9298239993616737894484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241820755) (lf 7305676355290286866468) (lf 6241820755) (lf 6241820755)) (lf 1153058410315055288) (lf 1008922877850550356))) (node (node (node (lf 1122313) (lf 7895963154052764991516) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1004396186532397094) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 7748542339243313807416) (lf 68725987057693) (lf 68725987057693)) (lf 3375389)) (node (node (lf 12013707411) (lf 7822347321140702724136) (lf 12013707411) (lf 12013707411)) (node (lf 68723570745373) (lf 1004421478118785104) (lf 68723570745373) (lf 68723570745373)) (lf 7047258181) (lf 3244381)) (node (node (lf 85837127663781805736280084) (lf 138550948364346) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 43435743043599) (lf 972888576092618764) (lf 43435743043599) (lf 43435743043599)) (lf 70926084186217) (lf 954870334661230632)) (node (node (lf 7046766601) (lf 122606552866852) (lf 7046766601) (lf 7046766601)) (node (lf 119311307530389) (lf 828752498369429540) (lf 119311307530389) (lf 119311307530389)) (lf 2072701) (lf 1080987068958376032)))) (node (node (node (node (lf 1138821) (lf 6420241635954756255760) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 122605478772748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 990882084955062308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056439)) (node (node (lf 13624500363) (lf 7896134290838605381660) (lf 13624500363) (lf 13624500363)) (node (lf 499733) (lf 1004421475568648234) (lf 499733) (lf 499733)) (node (lf 778327) (lf 7969903275824812474438) (lf 778327) (lf 778327)) (lf 3309867)) (node (node (lf 1237015) (lf 9297942734051098345516) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 738665112659066888) (lf 614467) (lf 614467)) (lf 15503777959) (lf 3260781)) (node (node (lf 2214830097) (lf 131955757547606) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 6936804515414115024916) (lf 1728595) (lf 1728595)) (lf 1024115) (lf 927848737836482614))) (node (node (node (lf 1409392645) (lf 9150404794865009737744) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 1004393986301149204) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101272279) (lf 7748461266753439596586) (lf 15101272279) (lf 15101272279)) (lf 2105597)) (node (node (lf 9731956871) (lf 6420241649148895789096) (lf 9731956871) (lf 9731956871)) (node (lf 8120639529) (lf 122607895412792) (lf 8120639529) (lf 8120639529)) (lf 1153045214564942040) (lf 3227973)) (node (node (lf 12416360585) (lf 8265105209906579554348) (lf 12416360585) (lf 12416360585)) (node (lf 12027664488512300269574) (lf 81370839941132) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040943787) (lf 3359103)) (node (node (lf 1026913085091496068) (lf 8265105228598277226574) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 133605092909203) (lf 8117540251321749930004) (lf 133605092909203) (lf 133605092909203)) (lf 16577650871) (lf 16107724912))) (node (node (node (lf 4764917767) (lf 9298113855443775946768) (lf 4764917767) (lf 4764917767)) (node (lf 3154485289) (lf 1004406082002976804) (lf 3154485289) (lf 3154485289)) (node (lf 9224371956933029675162) (lf 7748515314347014651954) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449)) (node (node (lf 9731948680) (lf 9150368779262130241576) (lf 9731948680) (lf 9731948680)) (node (lf 103916399583387) (lf 1004418178912763974) (lf 103916399583387) (lf 103916399583387)) (lf 1990887) (lf 3162451)) (node (node (lf 10537361547) (lf 9150539919346505515054) (lf 10537361547) (lf 10537361547)) (node (lf 14027415749) (lf 93465736462348) (lf 14027415749) (lf 14027415749)) (lf 16175194347) (lf 963877533110681628)) (node (node (lf 22542605918217) (lf 9150593984532266614870) (lf 22542605918217) (lf 22542605918217)) (node (lf 5704933397) (lf 765702103586127908) (lf 5704933397) (lf 5704933397)) (lf 8389615707) (lf 1117009263874179139))) (node (node (node (lf 1188972292932182020) (lf 8043555121041219354652) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 837769598262853778) (lf 1004410480183771174) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103322218715) (lf 7748515319844572790844) (lf 139103322218715) (lf 139103322218715)) (lf 3359007)) (node (node (lf 12013756563) (lf 8043735271623384268840) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021037) (lf 1004421478253002834) (lf 139100906021037) (lf 139100906021037)) (lf 7315693605) (lf 3440993)) (node (node (lf 121506572230805) (lf 9150593969139103825978) (lf 121506572230805) (lf 121506572230805)) (node (lf 8191291231262545068174) (lf 118754504278028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584161873) (lf 1135014319756378152)) (node (node (lf 101716168335497) (lf 14966128703) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510599237829) (lf 7305793448880598712356) (lf 121510599237829) (lf 121510599237829)) (lf 8389500989) (lf 1117015865977405536)))) (node (node (node (node (lf 1204359) (lf 7600833256674315042832) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 122607894986764) (lf 7315234859) (lf 7315234859)) (node (lf 8191327264458147414166) (lf 801732000116785190) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023647)) (node (node (lf 24740957921293) (lf 9150539909450900865052) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 1004406082942500914) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 972888577434910794) (lf 1827031) (lf 1827031)) (lf 3359031)) (node (node (lf 1237139) (lf 113261241024556) (lf 1237139) (lf 1237139)) (node (lf 1663171) (lf 7969759126551875895304) (lf 1663171) (lf 1663171)) (lf 66528037642281) (lf 3178869)) (node (node (lf 319523) (lf 131956025983066) (lf 319523) (lf 319523)) (node (lf 50033618214931) (lf 828743702276407316) (lf 50033618214931) (lf 50033618214931)) (lf 991333) (lf 13087752250))) (node (node (node (lf 4630814725) (lf 113259361976336) (lf 4630814725) (lf 4630814725)) (node (lf 11611226276) (lf 1004411578487455764) (lf 11611226276) (lf 11611226276)) (node (lf 16711950553) (lf 936842188229836842) (lf 16711950553) (lf 16711950553)) (lf 2105585)) (node (node (lf 11745222791) (lf 7600833269868454576168) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 1004418178241675324) (lf 16711622839) (lf 16711622839)) (lf 876645) (lf 3162439)) (node (node (lf 101165137297544) (lf 9150566939844758159404) (lf 101165137297544) (lf 101165137297544)) (node (lf 963883583311200390) (lf 846766893925957644) (lf 963883583311200390) (lf 963883583311200390)) (lf 68727060930667) (lf 3506559)) (node (node (lf 88859811084653856798556166) (lf 8265123246295321624660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206032956583854226) (lf 6567788577942053109796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8658034777) (lf 954876383787122766))) (node (node (node (lf 11208302727) (lf 8855419019271705673744) (lf 11208302727) (lf 11208302727)) (node (lf 7583686697) (lf 1004417077119418404) (lf 7583686697) (lf 7583686697)) (node (lf 53332555817045) (lf 972875383026942002) (lf 53332555817045) (lf 53332555817045)) (lf 3260685)) (node (node (lf 13959831688) (lf 9150422822457658785832) (lf 13959831688) (lf 13959831688)) (node (lf 1126003273486385306) (lf 122608834936902) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1925315) (lf 3424599)) (node (node (lf 14698111123) (lf 131953610063926) (lf 14698111123) (lf 14698111123)) (node (lf 120960239354052) (lf 891813885987192844) (lf 120960239354052) (lf 120960239354052)) (lf 16040943791) (lf 1116978477548199964)) (node (node (lf 7046766631) (lf 9150666044325327929434) (lf 7046766631) (lf 7046766631)) (node (lf 48933972254741) (lf 7305712384087305895972) (lf 48933972254741) (lf 48933972254741)) (lf 16980599019) (lf 1008923977362178134))) (node (node (node (lf 11342520453) (lf 95667980976156) (lf 11342520453) (lf 11342520453)) (node (lf 8929061901273685835922) (lf 1004418176765280294) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305045) (lf 8117540273311982485564) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 1220629) (lf 9298113868637915480104) (lf 1220629) (lf 1220629)) (node (lf 139100905906333) (lf 1004423677678944344) (lf 139100905906333) (lf 139100905906333)) (lf 15369543845) (lf 3162467)) (node (node (lf 120958896808090) (lf 119860592590926) (lf 120958896808090) (lf 120958896808090)) (node (lf 1712209) (lf 6789140490831622602772) (lf 1712209) (lf 1712209)) (lf 140753663541456) (lf 1080971124496269356)) (node (node (lf 101166412513416) (lf 1004393985495842824) (lf 101166412513416) (lf 101166412513416)) (node (lf 990910679573217476) (lf 882795694166409252) (lf 990910679573217476) (lf 990910679573217476)) (lf 140754468946108) (lf 1135039060579942512))))) (node (node (node (node (node (lf 286725) (lf 85771570872336) (lf 286725) (lf 286725)) (node (lf 102816082665643) (lf 1004411577682149384) (lf 102816082665643) (lf 102816082665643)) (node (lf 990910679573102740) (lf 936838889426518052) (lf 990910679573102740) (lf 990910679573102740)) (lf 1007727)) (node (node (lf 1812045835) (lf 113260167282716) (lf 1812045835) (lf 1812045835)) (node (lf 417813) (lf 1004400584847409194) (lf 417813) (lf 417813)) (node (lf 16980353237) (lf 7969939303522319876164) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 14295408787) (lf 9150666016837537234984) (lf 14295408787) (lf 14295408787)) (node (lf 1540280) (lf 14966161512) (lf 1540280) (lf 1540280)) (lf 7047274567) (lf 3178857)) (node (node (lf 1269911) (lf 119860995244116) (lf 1269911) (lf 1269911)) (node (lf 15101206735) (lf 747678908983590932) (lf 15101206735) (lf 15101206735)) (lf 7986896979) (lf 13087653934))) (node (node (node (lf 1597587) (lf 9297933711458680799248) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 122609505796108) (lf 3020201997) (lf 3020201997)) (node (lf 53332287348821) (lf 7969930279830390702118) (lf 53332287348821) (lf 53332287348821)) (lf 8658067569)) (node (node (lf 1171471) (lf 8265123215508996046876) (lf 1171471) (lf 1171471)) (node (lf 828762948696850582) (lf 122607492726834) (lf 828762948696850582) (lf 828762948696850582)) (lf 106389051217826615441096736) (lf 3391803)) (node (node (lf 14429642887) (lf 136350985551916) (lf 14429642887) (lf 14429642887)) (node (lf 1459221259480481796) (lf 7969876220142187741192) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13282196226605860028456) (lf 3187075)) (node (node (lf 1400995) (lf 138553498501216) (lf 1400995) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 7748515297854340235284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8121147479) (lf 13826023502))) (node (node (node (lf 13221666949) (lf 136349106503696) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 1004423673115541524) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 7969822200036403380274) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3219847)) (node (node (lf 1140957193) (lf 9150359772062875484200) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 1004417079266902084) (lf 1531963) (lf 1531963)) (lf 106994141370981130044981282) (lf 3195211)) (node (node (lf 1269787) (lf 9150666019036560490540) (lf 1269787) (lf 1269787)) (node (lf 58829979639883) (lf 90166933094412) (lf 58829979639883) (lf 58829979639883)) (lf 13429788193594314407980) (lf 1116982327450206224)) (node (node (lf 6715398561535624495238) (lf 9150593983432754987092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973385299) (lf 8117315080136474017828) (lf 5973385299) (lf 5973385299)) (lf 113643749955258445145505848) (lf 1135020368882270286))) (node (node (node (lf 13355901063) (lf 9298275985030361579536) (lf 13355901063) (lf 13355901063)) (node (lf 7583637521) (lf 90166933577764) (lf 7583637521) (lf 7583637521)) (node (lf 68725718605853) (lf 7748515317645549535288) (lf 68725718605853) (lf 68725718605853)) (lf 3227925)) (node (node (lf 5570256915) (lf 131952670539816) (lf 5570256915) (lf 5570256915)) (node (lf 68723570860061) (lf 122609103339594) (lf 68723570860061) (lf 68723570860061)) (lf 1876069) (lf 3391835)) (node (node (lf 1286173) (lf 9298276005921082507318) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 972885277557686284) (lf 1695823) (lf 1695823)) (lf 62129856946281) (lf 878304193193394216)) (node (node (lf 57727112224777) (lf 9298276029010826690656) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704818709) (lf 6936804524210208047140) (lf 5704818709) (lf 5704818709)) (lf 16846250171) (lf 1008926176385433690)))) (node (node (node (node (lf 286739) (lf 92368640737296) (lf 286739) (lf 286739)) (node (lf 102816082649227) (lf 1004423672310235144) (lf 102816082649227) (lf 102816082649227)) (node (lf 65426781003847) (lf 8117540260117842952228) (lf 65426781003847) (lf 65426781003847)) (lf 2105591)) (node (node (lf 11476787339) (lf 131951865233436) (lf 11476787339) (lf 11476787339)) (node (lf 466965) (lf 1004413778987139114) (lf 466965) (lf 466965)) (node (lf 1826911) (lf 972885278900027460) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 14295408773) (lf 7822203208151649861676) (lf 14295408773) (lf 14295408773)) (node (lf 2097336) (lf 6125057697579801018376) (lf 2097336) (lf 2097336)) (lf 16040911015) (lf 3178861)) (node (node (lf 1826967) (lf 138552693194836) (lf 1826967) (lf 1826967)) (node (lf 15101206673) (lf 7748434233061047418900) (lf 15101206673) (lf 15101206673)) (lf 16309182643) (lf 981891932828155950))) (node (node (node (lf 1409359877) (lf 9150368766067990708240) (lf 1409359877) (lf 1409359877)) (node (lf 7315234829) (lf 14966128652) (lf 7315234829) (lf 7315234829)) (node (lf 1549291054346977364) (lf 990883184466690086) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 8657969249)) (node (node (lf 5301723143) (lf 9298167905236374257692) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 1004421476508172344) (lf 1515577) (lf 1515577)) (lf 123709890961617) (lf 3547567)) (node (node (lf 12416376969) (lf 8855392013067104190508) (lf 12416376969) (lf 12416376969)) (node (lf 14295801989) (lf 972852293551194120) (lf 14295801989) (lf 14295801989)) (lf 7449960523) (lf 3416479)) (node (node (lf 774711505958748292) (lf 8043735292514105196622) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 133605361361107) (lf 909808495569223700) (lf 133605361361107) (lf 133605361361107)) (lf 16712130743) (lf 14631329882))) (node (node (node (lf 1543577607) (lf 8265096187314162008080) (lf 1543577607) (lf 1543577607)) (node (lf 130853629149350) (lf 1004396186398179364) (lf 130853629149350) (lf 130853629149350)) (node (lf 138003407855819) (lf 7969840214434912895026) (lf 138003407855819) (lf 138003407855819)) (lf 3326211)) (node (node (lf 5436088337) (lf 7895990182247599030312) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550600218) (lf 122608700686404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1876163) (lf 3359055)) (node (node (lf 3959644171) (lf 131953073193006) (lf 3959644171) (lf 3959644171)) (node (lf 14698537163) (lf 91266444738572) (lf 14698537163) (lf 14698537163)) (lf 7584211023) (lf 13087506460)) (node (node (lf 8486322024707295297670) (lf 9298276022413756923988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995624981) (lf 7674611236765148987428) (lf 51132995624981) (lf 51132995624981)) (lf 136905708208312) (lf 1080980466318344227))) (node (node (node (lf 1188959098322862084) (lf 8043537106642709839900) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3959873587) (lf 1004400584578973734) (lf 3959873587) (lf 3959873587)) (node (lf 68725718556701) (lf 7969903268128231079992) (lf 68725718556701) (lf 68725718556701)) (lf 3391773)) (node (node (lf 14161191059) (lf 7896134297435675148328) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 1004423677142073424) (lf 12685107373) (lf 12685107373)) (lf 7047258149) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 9150539925943575281722) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100949364644900102929465358) (lf 972891874627551244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129722695761) (lf 1008913530189774888)) (node (node (lf 57728185999369) (lf 122606687084582) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510330785989) (lf 828752498637864996) (lf 121510330785989) (lf 121510330785989)) (lf 8389615709) (lf 1117015860944044067)))) (node (node (node (node (lf 1204357) (lf 6715389541134645952528) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 122606552645644) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215052822) (lf 90167202086948) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056431)) (node (node (lf 909820593553129611) (lf 9150512887853136592924) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 303125) (lf 1004423674591936554) (lf 303125) (lf 303125)) (node (lf 778319) (lf 972886378143219782) (lf 778319) (lf 778319)) (lf 3326251)) (node (node (lf 5838659603) (lf 100067101294636) (lf 5838659603) (lf 5838659603)) (node (lf 680003) (lf 6567788562548890320904) (lf 680003) (lf 680003)) (lf 1108016365720617126) (lf 3309933)) (node (node (lf 6509830173) (lf 136353804124246) (lf 6509830173) (lf 6509830173)) (node (lf 50033618231379) (lf 7231952420594004721684) (lf 50033618231379) (lf 50033618231379)) (lf 942165) (lf 954870335600754742))) (node (node (node (lf 2483134469) (lf 102264245534736) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 1004396185324437524) (lf 59927477723149) (lf 59927477723149)) (node (lf 16711885015) (lf 7969822195638356869162) (lf 16711885015) (lf 16711885015)) (lf 17249018081)) (node (node (lf 11745239183) (lf 6715389554328785485864) (lf 11745239183) (lf 11745239183)) (node (lf 12416639145) (lf 1004410481660166204) (lf 12416639145) (lf 12416639145)) (lf 1153045214564942032) (lf 3260741)) (node (node (lf 14563844233) (lf 8855401020266358947884) (lf 14563844233) (lf 14563844233)) (node (lf 12027736546106338197510) (lf 747687700647411724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846250155) (lf 3383707)) (node (node (lf 1026915284114751620) (lf 9150593980134220103758) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8929206034056162730178) (lf 972858890352525332) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2039929) (lf 16643981347))) (node (node (node (lf 4765048839) (lf 8043744265628499492880) (lf 4765048839) (lf 4765048839)) (node (lf 3154485265) (lf 1004410480049553444) (lf 3154485265) (lf 3154485265)) (node (lf 9224371956933029609626) (lf 7969876243231931924530) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326217)) (node (node (lf 114358941237384) (lf 100066832859176) (lf 114358941237384) (lf 114358941237384)) (node (lf 138001394393259) (lf 1004421477447696454) (lf 138001394393259) (lf 138001394393259)) (lf 1892547) (lf 3227987)) (node (node (lf 12550643867) (lf 9150593962542034059310) (lf 12550643867) (lf 12550643867)) (node (lf 14832771275) (lf 828760191729549324) (lf 14832771275) (lf 14832771275)) (lf 16175194343) (lf 981891931620196380)) (node (node (lf 57727112241189) (lf 9298167937122211463254) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133264076869) (lf 765702103854563364) (lf 51133264076869) (lf 51133264076869)) (lf 8389615675) (lf 1117009268907638868))) (node (node (node (lf 9731907719) (lf 8264916049926136627228) (lf 9731907719) (lf 9731907719)) (node (lf 1089973376620322978) (lf 1004411579695415334) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832853205) (lf 7969876248729490063420) (lf 14832853205) (lf 14832853205)) (lf 3440927)) (node (node (lf 14161240211) (lf 8265096200508301541416) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 1004423677276291154) (lf 12684992669) (lf 12684992669)) (lf 827461) (lf 3490145)) (node (node (lf 121508719730837) (lf 9150666026733141884986) (lf 121508719730837) (lf 121508719730837)) (node (lf 8781650092566125297806) (lf 7248609292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140753663541456) (lf 11544059948)) (node (node (lf 101716168319113) (lf 122604673400840) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510599237781) (lf 7748515306650433257508) (lf 121510599237781) (lf 121510599237781)) (lf 114852675792889672121417788) (lf 1135030264486920288)))) (node (node (node (node (lf 1335431) (lf 7822194185559232315408) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 122608163454988) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571222) (lf 828753597881057318) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1958111)) (node (node (lf 9887652990688889487364) (lf 9298113862040845713436) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407757334) (lf 1004410480989077554) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 972891875701358672) (lf 1827023) (lf 1827023)) (lf 3424567)) (node (node (lf 1237127) (lf 116559775957036) (lf 1237127) (lf 1237127)) (node (lf 1728707) (lf 801715507442368520) (lf 1728707) (lf 1728707)) (lf 13282196226605860044900) (lf 3277173)) (node (node (lf 352291) (lf 136354072559706) (lf 352291) (lf 352291)) (node (lf 63228026183699) (lf 828743702544842772) (lf 63228026183699) (lf 63228026183699)) (lf 991317) (lf 963877535123947578))) (node (node (node (lf 10000343173) (lf 116557896908816) (lf 10000343173) (lf 10000343173)) (node (lf 12617883818) (lf 1004413777510744084) (lf 12617883818) (lf 12617883818)) (node (lf 1117015867454570708) (lf 972870985248866346) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2105569)) (node (node (lf 13892968591) (lf 7822194198753371848744) (lf 13892968591) (lf 13892968591)) (node (lf 1515689) (lf 122608163815484) (lf 1515689) (lf 1515689)) (lf 876647) (lf 3211591)) (node (node (lf 118757323341960) (lf 9298140892434703007788) (lf 118757323341960) (lf 118757323341960)) (node (lf 1035941177349128326) (lf 891802890870751244) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 68727060930661) (lf 3539327)) (node (node (lf 88859811120682653817520134) (lf 8855419056655101018196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 6789149506826970382372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8121032793) (lf 963883583041880142))) (node (node (node (lf 13355786375) (lf 9150566924451595370512) (lf 13355786375) (lf 13355786375)) (node (lf 7583686673) (lf 1004418176631062564) (lf 7583686673) (lf 7583686673)) (node (lf 68725987057755) (lf 990889781536456754) (lf 68725987057755) (lf 68725987057755)) (lf 3293453)) (node (node (lf 1204243) (lf 113260972589096) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 1004417079669555274) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1925283) (lf 3490135)) (node (node (lf 12550627467) (lf 138550679928886) (lf 12550627467) (lf 12550627467)) (node (lf 13960298692) (lf 945857082320945164) (lf 13960298692) (lf 13960298692)) (lf 16040911023) (lf 1116978477548462108)) (node (node (lf 57727112241161) (lf 9298239996915272777818) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973385237) (lf 7674647265562168016932) (lf 5973385237) (lf 5973385237)) (lf 16980599003) (lf 1080981565829988387))) (node (node (node (lf 11342585993) (lf 9150368772665060474908) (lf 11342585993) (lf 11342585993)) (node (lf 3825623077) (lf 1004421475300212774) (lf 3825623077) (lf 3825623077)) (node (lf 139103322218709) (lf 972880880853516348) (lf 139103322218709) (lf 139103322218709)) (lf 3195173)) (node (node (lf 1946329107) (lf 8265105207707556298792) (lf 1946329107) (lf 1946329107)) (node (lf 1135011022429847708) (lf 122610042863704) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 15369535652) (lf 3195235)) (node (node (lf 120958896808084) (lf 123159127523406) (lf 120958896808084) (lf 120958896808084)) (node (lf 62128917192783) (lf 6936714443421567451156) (lf 62128917192783) (lf 62128917192783)) (lf 17181843664) (lf 1116987276527599660)) (node (node (lf 101166412497032) (lf 1004396184519131144) (lf 101166412497032) (lf 101166412497032)) (node (lf 8117540287063797563540) (lf 7453376408669798318116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153060609606779068) (lf 1135043453861691459))))))
set_option maxRecDepth 524288 in
private def p19711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab637c86e88cc71be433140118d5a0042342c6ad0d09198635686608caf1ab432b464b8dde192a32fc6ef0cbd1b7639286dc8e3f1cbc39646e78e5e1b9a353c72f0d4d1c0639b87008c9f1cdc32746cf8e6e1b3a352c7370d491a7639b869c8e371c6c38f46e18e361b82376c7210dd91b2639086c88d371c8434d465b8e42196a34cc7290d311bf639386fc8c831c9c32046d58e4e1b52305c73f0c151cd639c860a8e0b1cf430547038e76182a380c7350c15131e38084c68dff1bfc26346fd8dfa131a33dc705098d19e638184c6830b19e40c246778cf6061233ac6770309193e33a81848023193c008464b8c960042322c6450021190632080108cdf065c24884ab0de61cbc337814b02da175c37887370d4a0a1c16642c986020b22166c30105990b3e18082ce888f124c2234413892a104a20ac4950829105e24a841686e3125c1b8434d862a0d321d3c317074d12a624884a8894b124425244a78922129a198c319066134fe0d28d3e9a4b12746924d0983323422046c531011933f62c78cfc998f0c446634cc583523312679c30119e533ae1898cea875f126c1d741b5834606d20d7c1a3035d06c60d181b086f7127c1bd4211834e0842228c49b08a10d4e18e8352996706a46594375893e0dd21b9c49f06e50de624f8378839b06940e641c9834a07220e7c1a5039d084e0d3821284eb06a413a4279835209e21dfc31f077d0ee618f83b8838f06940e3434186360d02211c49d0845108624e8420883f127420f4cb1817632c213ec1a904f909de0d4827684f706a413d4215834e085219fc31b067d0cee18d833a867b0c6c19e43bd863e0ef220dc49d0835107624e841c896b126425a44598936116222ac49b08a9114e24d845288af126c22b44b3893212ca25bc499096d0d0e18d83429a2b0af468a43b7863e0eda699c1a71a6534760d18d1c8aff12742bf4cef835233ba6b0c0db00c2072a6afc1c7039a143c1284d5d80760ca26a3c1231a8e04fa36fc6f90dbd1a7e392869e9ab7156c2bc434380d214541a14d59817a02ec014432986220ca26abc019099e06ca68ac5af191304841554ba799120f7e1e383df07b62e9a644cc8907aa0f445d44c8997620f9c64346e587ce0f5464446db82c202cc0c941818c5a12546a883970dca1b9c39b872f0de21b6c68a818108293556316842d08d6352c6a9c1970df605b4339c6af0ce535460a885db072e111a256c491095923fe216842911fd0cc602183309a9f127424c843e9a9b04841534d4b8922065c23584a89a3713f468d4d49863e0c642014d47893a32dc69f85b3084135160c3813c8d2f14b404484c704061c1435686969a87063c09e4d3d9a7a34fa1e1cd4307960f0c5fc4d4398160f5c5fb4d4194c6297c1e18a609a7f01740e643b7893612741db4d3d8a26143c310430b8c6a0c2a1ddc31f077534ee28380531a73149403986558e161bbc32a4d3782420ab269ac15702f934ce29c8095042534c627685249a5f157c2ae84e48863102c218432586220c92696c19f0112081268fc2231a3d34ae31f830e9a5313b41944d2783da076c5a74b1b963607745984d258246107a691c039065534860c3813e811b067c0468204865713cc1954d1f89e614b4188819f011200e4102868f06551ae637786b89a3b13f402481b48cd71ab43354d1b809206ca68cc4d309aa17aa65bc515196d345e080816c9a2b10b42544d138c7e0c2a688c63f0619343e05b80d89a1b0bec685c63506193426248862f070a12aa683c08919c1330e2788cc29a0b0c6c24f849d0685340e31f84b89a0302341014cff834601140da4bfd89e22ff267ec0f9077d0a76181829c99f700cc193806f0ca319443594cf980660c9a67bc72f0cdd33d605b80da8367068c0d941cb834a072a65bc1a5196d178e0a6844886ef127c05f8376875f178c1d784548def1be437b4cf38bb6054416644818932120425a4cf1836a0124022840699df163c07c827899db02dc06a4cdd898e33742a44ceb8a16015c19c4ce98122136426b84d3042a339e0ad80288ca31ca432845d180a601ca2e7c5d10c1e173a672c1e70359338e2f9854899c300b4064809e99bf131c66ec70f0e4e1bf2623c285188d336e100823c99b308d466bc56f0cd314ac2a246498d6e1924334810299ab0c9c2a48cd38d6a1c4e3908712999b15c4291468f999a1a3a668c1e50359333e2da812905551b163628ccd8e4e1ac2665c5710a8933260958192998f13dc01d83e7065533162c685e904f515fe2da8129083d15ee0cb8185095219d439b86f08a97028c2a3c6c50e4e196225cc499097112f62a584bd0a8d03ae2bd86110afd03a607580e903250dde2b083768c0b127c2b0837a8c07180c30686048d9b002400186cc8d871bbc36146bd8e4e1b12321c6430d791b1e393868e8d7f1afc3634cc38bea1522660c12303251b6632486d88e1300240008507066d191e32387088d7f191c35f4cbf89fa06da366c52b06951a2639486888c9b193436646878e4e1a1a65ec31906611a4e3908692836f068c0db4cbb81de0fb40894127824a049c0144cb9823e04740144cb780d2073265ac2f1061932ce076827899631844657c20904a12d56114822704322d52656cc13045e2d12655c4eb0b82168a0d6c19b035932a6306815705b5329e03080650325) (ReplayFast.packedGroup 6 0x26c38f8d2b0c7e12dc23982cf01fe16843ea87d3136627044b782dd02310b3e2eb85d512e5046615c896081ff0654133825f01fe0b3c6e740ff857e237204dc3af0fde1fcc4ba85d704be255c33789b7092e02ac2a7809912ca0d2413389028133175c0a583010c4e065413782cd0d521a943538671030a1cac39a80ff02de04642ca85f70e7616ac04c809b002214f433d4349856e0c3c30786111b910b762a780ab092e175c0a583010c4e06541378cf30d521a9435386ad0ce206143958735089203fc0b781190b2a1cec2d583470692026c6714171924e05c42ea899e82e302742a08627032a0b742fb814d0e622704338810102e10b7631381950a82027416e45e384be09944ab8dbd12850b3e0a58d5f0bc608044e082cf1a2e19c4354471f8b42271a349c3af134919be6b989d90bc7052c6af837704020d1434943af8c7e11f425b42dd8e6605ba0c1c47d1aa1053e0a78183116220241d78dbd04ca21e20c1c14f030619bc43185e3105e096416e88248bc7218c23681970c5236f441285410bc621341bf8da30de61c7c2fb85d50b42217c42984771941178e6b9837710be0d142ea85e31af217da337c14f1ba226a229fc267118d053e0c1814e859711b4337414f8c5214fc4588809110a175c0a7845b08d2117c44e88a905960ebe12f887e859706641c288851ae6225c055854f05960ae4440826f114a051c1d78277189a099c1828d8910e122961808491059a1aa435386f70e6a12b42d284251b7d0b2e6b988970a9e02ac442830103320e14248830f0c1e18344bb888104de0b2c37884ad084a36fc0a3845508ae0ea41a288a506de16b46ce4dbf86020b3435486d1030a0dc408a811b066610844524977861e18443078dc90ebf099c438414f870a053a29fc8470a7e26a23aec3010d4a193c166811504da0aaa349c2cf0bc61ab4354453f88da18a41c28dca830725dc458880904be099443f88791b7e2024458825f04ce21c41be814f08d2117c44e88a9057e21fc2508183061d0b2e35286cf059a0dbc0a3834508ad053e2eb830104ce21c40cc826504be1d7c3ae8629092212ac6e28d070de21c0429f853d0d4a16540a782b7110209bc2d582cb098e1a4c6e082cc829f169443f875f0eba0c3c6e18611059a0b2c6e4814f0406220434985ab098d25de1be86290942065c2368da30cde1bcc38f897710c620ec16e88250a8217dc2ea85a110be214c23b8d6d9ada0e4a37fc6470dfd0b76177830705ba20bc12e89dd857e204a4bbc37d032e368c3798cf70c5211b433784a11b9a25dc6e9894704c2027412b890702e205bc4ac8101029a272c4ee81831b11374e177830705ba256412d82bf120d37366e68dd19ba209944934dd184be099c177830705ba373e15f88d49b8b181c2b48d06830707141c940c5830603140b741c588ee184430680bf069e094c1bd8451038a070c6e24dcd88da0df43148dcb8cde25aa6e4c1c104a606341564dc78a2a01a41a04dc587520d026e1c26d04de22040e082a89b83053c1014dbf910a36f617782dc9abf02fc6af4dbb813e1a5633086ba8293192c34a40ff81fe05226dcc6470d6536de05980d89b6b06bc0d88015099608426d9c6e70de534060a58d009b63054c0aa80289a030b9c6804daf80ee00a26d6c15902f936ae33087189b53154c1b7458b8b1618826d3c63d0619369602281b69b4711b431484aa9b4318f46ad42dd861a081c306861105ba06246c64d018bae0b3a660c49d198118ee31d8d009b3f042c08280289b3b1b4438247038e061b7420b4d6b814e060c6b54d7782b235da1d8c60d0c22115c22a8d330762366e6ac8250822304440bd4d078c5e341c6844d658c66120c6b24d99872203aa2aec24d04a615741094d97831a04f2058c0b106e1365631e8d8888b317a422c4149829205b26c9c0b71b2301fc06a4d8f8c7e36222f2c01704f109ce2f2815b04e60b7a068c0ab01a1363610382509b170cc41a9835e9b130afc18747338bee19cc3994d8782a2176c1674d8596a608d461f4d83822a064a6c0c215047935fe02e81ca9afb341c2554d7b890612da6bcc6ad0e6135de1a784569aeb04340bd4d73869e0dda6b8c0b901b135be09d830e9adb0d3c0b185e908ad35ae167820104a135a605b82509acf01040da4d65871e12da02cc0590101358e0a685d5072e111a6afc56104a1354621c84b49a8f077458a4d3d8156193a694c71f0e69341e2fb871f0de5340624284b699f71ae433c4cf9820e0502678c7010de1016e32786f080b3016402d819299c7192c33c4cd5808206ba39fc62908da12a2355c6ab0df51cf607c858f04f51cee27885f68d2f067c34b457b892215ea39cc31119a91cde0d28d5e8e5f06946a341818b4e0602396c1a51a791ca61888cfa8e4f068c678472589e2338a36dc49b0db51c862498d508df300cc694432b86220caa377c31119f11ba62988d008d5f088c68345e38926178a102c19f0409080e0cf820289571244255433986260ce214fc303053d06fe0ce81be837b06740de434b862a0d2a14dc30305350b2e18082ca864f0c44193432386220c8a1d2c31707490cd61898334866f0c4c19b43a1862e0e821d1c31707451126249844886df125c1b746778d5e19da355c6af0d551a8e35786a2830b1be40c246718df219c2368c6f90da1)) (q (ReplayFast.packedGroup 6 0x2b9c56783c106561a544ee482b8c5e127424f88ef11b621b4480837f0595044630f8191093a123c24d849f1096215c415883310b6153c1298d8d0b5206e441c829b0bb60442353c49f093212744da854f09362744309848f05720b0c18682ef12c6275417089710b5218ac2ed86a7075d24de24e8cdf126e28bc1178b0699bf127466f8263057e238a66fc49d1241333624c849d132532d624e849f196a12744ca4cb586fe25ea657c0c3072532b624e849b0b02160c5148ca181de0efa640c49d093603bc1dc4c51863e33f24dbc523136e01c2626ca23068628625f7c05f0679226622f889892ef14ac27989768c770e3431d488785860c3a398c731110d2fa60f68ccc837b015c0de4b9985a234ca5b0c3a500160ce259dccdf11512c8612d81ac9623177c22849e38422134c0e549dd8116027a4ecc08b0a560d2a4dcc52d044634b234dc2a1039906fe28481be8d1714ac67145f78b6a17da135c1bd04d61a6c34549b784be06f238ac71b0e2926ce22083a6933314b42a2497f82ce040a4bbc32912eb334c2a24269848a09a24b9c3d3065125be296872492c3022c220834c92b315bc29149578a0e1c262ba85228d9b161437e46bf86d21b3435f870892ab15c41178544928f141c29149438a56332a49ec25f0a8924c601983290ca201c2495c6c70409246e044809e91bb14e404a82148dff1bfc29248b18a5a1bf2456c1f119fd1b0619c83a50db21b02454c56f0a890d0602f834084fb03e42c7827c914b012444bc4fd197922160248cbc90ff13a4665487b8112028a43cc65b0d0121d633f86470d021c4c27782290ae2151425f852090e3141c6984861899a005c0da485f884a04fa426c5cb0272172241ec05d038d20ee18085d70e0120d641a883b12fe0e0c421483b870a0dfc41e4835908a26041c089a2876b135419f83b48b1b069c0d2824e876b0ed4211458b8b1a162a14dc5a904de0acc14d482f97320a5c5f448138052356465748098c3615e22f4c051006601cc328832488ab058c2f484548fe718dc2e647f1816602d4014415382aa054c3f7c07b1b5d1f563198d7a859b052c2eb82cc8c03120c31982f50c011d7e314845f09551cee17b830c853f16b408d829e85830b0439d475d84a615743088cb48e9311b40b74747871e33d2353c6a70e691cee31c830e8e671ccc0f681e317d91cce59081e516211a8e35186fa8e630dfc447472b845e08a45a3471f845e08a459d46d396c2089c5f746d1982e089c5bb46ad8d5a24fc230887a8d5b117c23688748d271a4c215899f08be26b2349c88908da2662337ccad0452089c5ba45f78252108a079c0f701e6064a2f1c157032516ae21c8cbc8b2b043409f45698ad2278c4318381137115a62b48385070626da2b4c86106fe213229fc561017e0de229bc8470a6e26a20a7c11b029d14de1c289a48903122c300444986a60d8a1d8c107021e00a20dfc051037d0b762b083b0830714dc10941098baa17da04cc09902120b740c143af84de33ca16ec10905ba0bc418382bf08920d3c6de83ae8893241c130825b128e36f44ac43af8b42097c4aa42dd8212112415f83af1a220bdc1a782dd120d0ebe22482bf057226a41a782f70b42271c4b7896104de0ebc22d845f02fa05644e043af875e342423d86f113821a946794449860e0bdc4d482650b4224c2210c12308410d3e1338265118d0426084863f08721202088c6a30c150426084886110c60444224882504c627721a2c6291af9044618382f11076175c17b88250a820c3c31487490e8e122412c8263105e204c1a4883504de0444352872b0bee117c1a2885e822320ec3a48747091233cc166885f028e0442084c9a9069e042225bcd5904a50d3e132834e88af0c7c18e84528893122417b8119821a05fa084c109060e0bdc08c8448876302fc1294119861e0c1c17882f708be099408c434582b2044608883b0823312243c0877f127a056408883b104be244a084c489068a115c2f1811912ea2594137817f18a2042413a445785ee11261328942868b09941a78344875f34d40be8159059e341c2b88c80869f122408682bf02fe0bdc29f43459a121bc436786a504ca0e140cc8491060e0c3c17b82f10c1e184448d85d7068a24f40a88cf304de246412f875d1ad6244a1a2c77f0f02183424481591aee115c08883b112560d1448980ab1b510b761308946829f16b414e4099829e026445688b1101218fc6c4875e8133053c04c8861018a060e2d088528133053c04c89a881ff03fc0a18145021e32e207fc07900fa32e467c80288133026438f8d2b04ce168415f88fa81330264062c63f0305026e33b86d28133026c04c845b08ce27646b6809908ce276422d809b0c4e25d42eb819512ea052c3fa87f106fa097c132811912ae250c4b282dd136e02ac2a780fe8133026c2f1839312ea026406289d885bb0d3c24f8d5f017e1584104825306f60d8c0348515065e0d040148127038b05740c940c584ce097c4818957038a362204cc4930bae1fcc3f78627032a04644b2826f19e61aa435286710e5603142fb85690131026e04d845b08de1a4c4e381718c7e12da08cc26704be240c1a4895681ff125c180826f059a1aa435386d1030a1cd41b881150236169419989d50866108204dc09b0bc6344431f84b7075e0bbc23981708137) (q (ReplayFast.packedGroup 6 0x11c6309861d113d111624e849f0a12141c208ca8106862b62025cad90096127424f833c87db191c28f439b83ee359a1b6c49d09360fbc1dc83b7003a1354682432b844621ea088c6dd0ce902be1f68c80801b11c45738b070a56213c56780af1606044457c844107960db42c183a7001a00141a686c506550db629586d70db21b2435b834d00060caa088c0af16062c1c4278acf093a126c18f8cfd154e0444524803b07c6038419586bb0cd620cc0814111893a126c18f8cfd154e02bc5818b07109e2b3c279847115ce14ac640810707820efc26685f306461ad43898549050a085c6d28a68815f11c457380af011628ba057c8db0d7619ac4278acf015e292401d854b078204442388ae7160e14ac35886bd069a0e6c57c839d020611141a5845b062a27d424c8403084a10ec4368a110cb22b6c208805306da00443d887b70c5a15ea32cc49d093e0d0c19e8a8300960674008439b893a126c18f8658815f11c45738b070a56213c56788db0d621af41a6854b09e60c5408883f107ee2be457f839d0736102c0578adb000e00cc37e8a110a0223be02f8d0491b7152c1e08b07109e2b3c27983228c931ac4191454b960e11c4573884f159e14ac0888499093628bc045803911b612340b3864907ce2924640817715f22afc1cb82370a960d32324c4990936236c2468167109e2b3c517803908e22b9c0458b07093a0cac35d866b0cc2028c11b8abf02ee2924324810315f2037c1dc48db909e2b3c517803908e22b9c58384f30a5617b446d832b0d6a1c4c117854891b70f9c1e888db1491213e4ca835b0c3e184c2bb8af112c62be408888ef072e25bc2388ae70322126424f89af136227141b4838315b626fc42749af8c3e184c2bb8af112c62be408888ef072e25bc2388ae7032226bc1b4837f07022b6c42889bf9202035a4d7c49f12f123be4ca896f12c62be4309861d11de0f541e38a49113e2bfa477c35b093e126c4d78499137a187c3098af10aee23ba4cac96f12c62be4583847115ce1864309849b160617ec1e6844112e317cc4e1496f92e2258c57c8b0708e22b9c08886190c26126430e849b15fe17244b783fb160617ec22085f313c210ac4ed497192c62be42388ae7160e1864309849b07ea2c0c2fd84410be626824b7c96315f204440c78aff027e102c4808ada92c70c6424e849b19fa1c645538287149124de1dc83b7002e133465e4901893a127c5f748ef86fe26fa44fc1390b96353a057c49f093a04442058adb06862a0c0ce847115ce0c54057486d827621b238cc3f3190111c64258a9908e22be438c8a4919020fcc1e083f1159e2c0c27b8a2f00720ca435a8713160e1c96111896e8e33127424d831d08e22be432cccfd050e2a9a238c471145d17f624c849b113e270c23089c888e30c5c4258a9903162c1c32c82230bfa2c0c38c872508e205f417b85f3079a24ca238c84b062e11c45248b070cb217f45818725008a184c24d849f0226008c1a984cb1b1206d2392ca990782088c29686130e4a1c5c35c8d23159e362468e47198bfa199e30c86130bf517f62388a49160e212c54c82230a5a0c5c08885fd02ee199c2f684f106b21524567871707a21ae4691466790962a642968317033e126424e849b093e12341e083fb07ee2b3c57f84f31a46102c2c186b115b61bf4280833a8bfb2c1c4258a99044614b455f85fd0cce0f041fd8acf1a46334c661466790962a6411180890a5a126424d848d06b2059c56780390146198438c8cc28bfb186430985fc8cb329a401b8b07046a13d44258a99011214b433386590cc2197c36387190d06080c2a2825d0359212e24d849f0ddb025429c83528ccf00dc2388a49160e08d448d8667159e1bb450880c906aa2bc2376c111026e212a333c31707a202242968037046a13d469186b10d761b1c3428b21040511c6583803501c603f44778649159e0f5408186670dda0d6430f86130316127c581817b0be611c41aa8af10e6315dc3984649806a038c18b83d30c92348a477c11111de212e4258afe91df05a455f816b16060d641ab8acf15e2331c1478297050e1aec5598a69154e198409d8a110d5e2a6411c8b9891b7320457c40af8c82012c19e40ad815a02bc32048a38e36168a425c40b1095228624e849b18a1212e56d8839893a126c24f833b067a134c00d83529057004c19e46a783aa17a2088c11110722b3c517882b07822c1c425835715ce1a4c1888d230d76198401c8499093e32bc353483382d628ba088c82b022220cc524886d851e2aca419cb03093a126c0868833111211844c84833821a2c0c30c86130932127424d89d11146119c2fd89d69057187c3098499093a126c415886d160622844e888db19022be422083cb15ce2b3c1aa883291b70f9452448a1893a2c0c22e849b08d622840c5817b19020f3457c486d90722b3c41583e71492320457c83c515fe212c349813710b7064424c849f10af03541c9484b8c3e184c41948398c3e184c1ad883395e215dc65a8ccc905712744c246a7845e2772088c1110d27187c30985788223127449b899513ea184c35382bf061a0bbc39d82e105f220ac13389f50d4e0afc309830d05de1cec17082f91056097416182b90c5e085c0c88499093a126c08880d901aa28bc09d813515fe2924349803516060d5c1ad848d160e) (ReplayFast.packedGroup 6 0xdb22dcc02b112d0db6205836d13a515262b783ed8196127424d85b8814729ac56883fb112d011e00280c90826003430f86130c3a011c2bc8ae915f629ac2c183ed0a5e2c042e485bf078e028c56883fb06b6272c2ba8af2814716fc04584eb06521aec35b86610e36027c05185a301860bac04c452f87ee11c21f6c04508262bec2c184eb0932126c10b822b158205dc0db81af09fa074456883d106521adc359871b0c8e0d3458083f70272123455a85ed19550d3624e849f0b7e34c443885090739011e30f86130af2003427480050192104c1f6822f008e2b841b78a5b062e160c2b8834d06b62b141e8892f06521f3c35886b50dfa1c4c29684bd151e17d411c8aba869b064424e849b15be036406585b8808f003427484130a920d34023841306b6225c297434d8a56022c18a861f0c2615e400684e9093a0c9c56485030b0615c4665870f0d7a1bf41a687cf072e1f7a2a4c52b0116131624c849b0d761ad4330854887db003400280c907820fec1fb83ed045e1a521f6c4e9097e13142958ac515c615c469185bf07da1aca34ac00501920fec1e0800d09d2104c34a8ae1158a0c5c2b889751a451a5630e8613000a03241fb85c907f60f0430f8579001a104c18a869509d22b242818acb0b0616fc66585710e1e1fe437e46958ae225da33ec3150cfa1a0c35c83291592140c320c5830df9164638786bd13b114be00684e90c3e184c52e857719ae1644297870f0d7a27641b4890114b116ee24c849b0d061a0432f85498e26028c2a481670bda12322dcc85110ba0e5c42c4591811613a466b8dab19c114be2748499093a28245068a0b011614ac2b78cd70e1e1c5c35e865f13b20d344ee8381138a0e5c4e9444389de339220ac13914a5104e1f88c8087b31424283839f949a0d0c52c40d78d2a0c9a064c005147e032406b8a3b0072003427683270d6a1c4c525852b12a90e660d086cc81af0d6c06b436d8e1e1c443218647067210ac28f40d7801a187c309849f14820da452585770ade2602064ca3f000a003451e80c901ae28ec525849f093a0d0c51a890113f201440ef802d06da290c0ce808b062a1b2c274852b07321c1c4ac835b14810e66320839f0df90d1e36583f5148a160c2df86fe81af001451f80c9093e127451e8343146a067418a800d0d9613b401c80d7064e1ae4525852b0cf216041db8a4307320d1a06bca3f0782035c5258347947e003424f849d147a0d0c51a819d0d9600e427683290d720c5433c86b50e261acc32385710a86164428f433789920cea064c00d147a022c48089f9005a032451d84ed064e1ac435e834681930d6c0644005801a062c0028a47147e05ec1ec86c5148e28ec1f084eb00720ca435886bd0116062c0bd8425066e0d1e06b834c866f1b2c1f084eb00720ca435b871b0d62190c18a89eb093a123c24d84410886290c18f8cfd147206842c286c90b7216ec37e852f068e1c1436f86d70826105402a83368daf126424e849f136a118444a46cb893a127c2848507146a0d0c51e46c98b0a168c2f98a4a8d8b291c51d83e1001a184c24c861d093629142e484070b7e1b144e043d9801a184c24c861d07b229142e485bf0cb319d432c46c5938e118444e4675912211844d246598936267a1ecc4eb07b2290c2c183cd0cea28f428386588ceb127424f833b0a02196600780d78a56292a064c1910936290432c8a3d120227e406b80c88cb3126c24f836912f90f6624e849b07d624da08bc0171979001600283630cb219d42f88719001a184c30e85c9022e1b1430c86130932126c1ec89c1138e117c2fd89ce8d8b0f043264117891e126c4f98af508821fac36481168ceb00141b186590e32003433a86c509d616fc57a85830782003436b857b0a121b2a064c0c910811b5e28386cb801e1b262958b008d8b003430c8613093616fc57a83cd088217ec4b88b008d8317042df8aae8ceb16dc24c849d07f210fa32cc00d0cea19642e085bf155a04e457146758c26187442646598e322b841e6864d8932126c4cf89a5131a118408688908be30fe4238436f893a127c284850714f20d0c569409b81360dba2f4c1df0bd117be26184bf16c1003e220831512c21b2c32686d90cf2003c1d34503893a127c2848507074329d41a18ac2822f0f34220858309d60c544b086cb0c9a1c6c36c86790b460e841d385030a0a141c2f785f1022e1c0a2bdc49d093e29fc1a18ad68a9700e427684990936130428485070a960f841fe83291382271c35b845f1145152e01c849d093e32041e083290d6e1c6c2d185f3073b2a141a18adc8097127424d8ca0800b003424e849b09d6111402583c1000a0e7456683290d66191c2a58af7063e33f405780ef154a2bf41df85bf1a6213340e882850e4e298a2a5c04b001a00141ce839507fa2b3427583c106521acc323854b0b8204e4558454b801a11142758525026e07b4507439d801a13ac309861d0e320fe457b85c915fa16fc222849d093e0e742058ad9068624045408a0f00a2077c69c439d893a265a002c3c1088a00040028039005a2b34507871907f2240457b8afd15b2160c20586c08097012c0158039006e2b3444b8a628097320457b8583001a11142758ae501160c54309849d0c3a126c582852b08e2172457e83c70b7e26ec4e087d3073a102c33d804b0021)))) (q (q (ReplayFast.packedGroup 6 0x4344e640af8ae228c2023c0471165001e574844115f5001650a8001800a212c006800109d202bc3658a37033e14b40f78a45000e09ac1e083e907ea290c51d83170a3109ae4258a3709d20d6451d80390889001e05781ef148a001c5198005109628dc000800d148e09ac1b6872514761c5c27e83550662197c52086af13f109ae52386cb09d214b4111819f06da17cc51d83eb14860c5c25e41ef800e02bc5198001000a003430984990316187421285c90b7e07bc523817b0cb107be212884b146e14b40cf86cb09d20c740f7826b07de290c18b834d068d09ae1e0849d093628ec20183111a4633f43588399147107be4258a3709d20d6451d803907da0f6c19440af8002001c002884b001a02bc52781ef14c60db452b871914be09ac5308d4109d216fc2c187250e2a131a135c00d1096293c0f78a6306da17c452b41ef9096293c296822309d20d6452b8039064e1ad4389835711522972057c00d000213a4002884b03de02bc20984c308e20034002800103de02bc261836f0826212c13582cf078a2a4a167c4e900720c9c35986470d6e1c6c2df85a3059e12fc29e851e859f13a401c83270d6a1c4c3598647008a212c2df8357152215bc4548527042e07440d7426b801a00042748039000a07bc057836f064e1ad438986bb0cc21ac436383110986109422d8613091e187424d819f0112088c296826b1372027c39c887b0a8a1bf42e48301058e0b3c0a582e7032a159c2b6850502da19cc30544c38826130c290858309d200e419386b50e26212c549822311520d5c575436f8826212c1b785210b062a4c2628af48a43104c2c18ac886df104c274884b06de11c654685031592067c111852d062e2cec1ab8ac686df212c2908a9508e20dba290c311082613a40cf852d098a2bd41e88d230d621bf428485070af5131601c84e907ee111619383ed8a5a088c044803909890dbe2748a9507ee0dba1ebcdb91a610dbe2098a930622126424d83d11a461adc38d85a30bda17d42468177151502be0f7800d09d2212c1b783ed152e2a3418883d7152a02bc54983cb1a461adc38d8583098d0f5e5468039152e13a41eb83270d6e1c6c22284c78be6168a222c5810096160c54943ed83de0034222858100960fb2222c52106de07bc00684e90c32184c30e85fb0b9214bc263854b0889131e188852d033e131c37e8afd0d620f6c691452f8a5a088c0cf84e90a062b342f987ff19b914860f7800d015e0fb2263c039062214b4111819f098e1bf466e865b0d6221ec2378d2287db14b40cf84e907da0c441b6844515ee0f4428cc58319f6348a1f6c52d0446067c2748ac90a061464566436f83de0034274884b06de02bc1f68a8d1592140c566819f044614b428cc3170be612f62c18cdc87db212c1f684718b8204e454443ed844600e4057836d15ee160c135436f909600342df8a9515962bf41b6c31107c21c946698d2284d714b40cf84e906220c9c35886b50dfa1c4c28c854483df187430981ef07f2172430c83fb0bf6212c006849904d62a5c54a85f30b7e279c1aa84a3152109ae0f783fb07f213f438c800d06da16fc1358af486db187430983f90b9218641fd85fb001a187c2bc83550322126424f80d90ad22bbc2f9857113d109ae2c183170a5a088c0cf84e90b7e1b0457e88ad0be629fc2848cdc83df13f40228cbc8193167c4e64001801a13ac00680a3000a212c54d800714d603240008039005a2b44509835515e634740e881f3150a086c0658575048a09aa064c00d000a292c0038a6b0c3e184c064832715a20d542bb835515e6212c68e81d103de1c2c32f84fd1536011424c849f036e085c48d80c31069032653586b30c8e03241aa8af303de0d360e88d1c83df028c38440c98d66191c5258a6b01462b440648525069a170458081391569032635880c915f60c5c4258a9b033e028c24d849f0b060f4437e852906a6006c35886d50c8601140e881b50992341456e85ef08162c0409b8139142607bc55a40c9808a028c38c80af00962b4458084cd09da00e419386b30b7e191c29281d10369028e24e849f0a12141c1ce404788c22792004c235043e2a6a003c00d008e1a04389822709de00144258007146e00245254007909606ac11e861f0c2615e400680470d021c4c34186b90cbe089c01b84ef000e03245828a9b1236032c0638af314260d5409b80a316020f5c19440c98932126c2b88ccb097a250449d852d08be2a5a051cad1151a00262968cca800f187c3098579001a011c34186b903ca00dc2778413000e0f041fd83f706522b4456585bf10e9001e1ac80470d061ae401b84ef06ae0c9c0048ac8800b003400280c9000e13bc01b8227008e1a0c32f86b901462ba4045809f01962bcc1ad832715a1028e006819b09de00dc113804706da19fc32381e50ae2028c1b785210b7e11c4571436d8d061ae41e083fb06522b1456880a38a56022c20985bb07820fec33e4047806e13bc1138cd0800f00140648007008d00260c88ac701b215d41f64007801a187c30985790a5e00b401c802b0826028c0038ae115922834480835b15aa1afc57540078322001c1fd836d06b603642a48aec800f13a401c8009000e2b14281852b045e332c320870e86db13a40168001093212741fd85b914b627ec2958571045e24046658a590a0e) (ReplayFast.packedGroup 6 0x6641c0875e8207126424d899b111611b44d040ad852e0a1c52840758572050202ac8f3085623da007c8ed11ee0dfc47c400b80aa01d4027800f14ea0dbc27683290d6a1c4c35b871b0d76195c1b68a7d001629fc2c1828f015a29c42f681030b4629e409d89fd150a1744295851d0a8502b61b68a7d001e29d427680ad0b0601d41b783290d621b541ce83a70d7619ac24c849b020629e42208a8112fe1232081c075009e003c53a836f09da0ca408186b0815b2a141b68a7d00ea013c0078a7506de13b419486b1015a2a042c1811714f20c4c026852b015e1bf4536819b03422934537848709120a5453982d104720bfa08bc04f02070c4c026884b14da02bc54240ad80ea003c53a836f09da0ca435d866108b628640b58a19150a0d8c425832b14d9003e1b68a7d00ea002c53f804d015a0fd454084eb0b06040c50c835514f22a14295800e8207002c53f80ad07ea2a0407e818b14f628640bd816b0c3e184c24c849f0e622232056c4eb001629fc02786130932127430e8a19087e00d42db85cb058a04ec68e89fd149a079c69d400b801629d4145805580022862005c04f084a0134309861d09da0dbc0058047000a29340cd805514fa320420983c11502172408b864c80ab0c4c20583c506521ac432186d50bde1902005c36f09da013c4f78313009a126424e848f093e01d419486b10d761adc32186d50cd61b84005839d06da29f420583a507461eac4bd89930672161c2ec80ad00aa040c21885c5029a065c0c2864f0e0a1bc41b584aa86db127424d831f19fa0db21cec49d0936038c0708a7d18a229ba005c36f009e13b403a83290d7619ac3588643009a126424e849b073a26444c9833908c2002c081439d86de013c276807506521aec335849d0936102c53e831f19fa29bc0708a1902d6040a1b7c03b007a011c526436d850e29ba145c42500ea03f43098499093a062c30e849b05162a0450c817b02d62224446888b0856172433a428b809e1094309849d0c3a172408b898d132e0fbc2058a7c822f16fc53f411185421a6c26a828a80eb0a5c03a83d502220f9c52b411182220f9c1e0849d093629d456481f1077221841db4111878203f40c7849d0c3a126c1f38a7515920c7c67e83b71a860aac26a83d880eb0f0403a84cd09fa0edc1b6804f00ea0f0426683b7022e0d641ad83d509de28a45708aeb15f60da42c88cd880eb0f0424e849b00ea044414b836d87aa297a08bc3e507aa2bda088c117077101d61e08884809f013c274836e809f0fa41d083ed0af60fac22283f5063204441e08075078e0e741cf8047005e03f468e804f03e2350a027c04f14ee2a041b688390cca29e436a89b287db0e741cf804700ea03f40c7885e86db013c081816b06d90e86167831107d20f041d043e9873a0e7c02383e9114a0f9c16743e9873a0e7c45282cf06220e8603a83c70df21acc323804d17d20dba1cfc49d093e0e7a1cec075078e01341b7803109de2fa4114870d0d0a110a1b7c49d093e0e72167c49d093e0e8206fc33d002632f2027c0e301c2037c222858f009d0a2e13b82d10e6d037e24e849b01be038c1df844480eb240403a4111893a126c2c18585088a33f4027407587da01d414b8a5880eb29dc03a84c903e6359a03ac8ef00ea013c28c836f0222296413fc28f008d04464778a7702220fb203ac8ef14ee01740c7861d04da01d41b782ab039a07cc13f8a5880eb0a1c261404d8a021424283804d078e23bc1fb85090a0e01341e3850114ee044416781f31ace13341478295050e0dbc03a804e82230a0c145804f098a0dba051c18f0146011a026c04d084a01b40c783f7014703f409f40758c3e064453b8ab9054209e413b801d05a209440e7404d8a0e14242bd83e90a42141c28483e90af611c428180330a5e141425d84c10a0212fc24783e7052e0a1c19482cf0d621aec35a86d50cd6195c389804f1142111407183a502060e9c0a6804d03a2146c03a8013035e085c2a280a280eb341434d8a76809f127424f84bc809b01d40398195009e0134088841687d30fdc03683e888e301b423885210a020e642838509052e0b3c53b853d83e23472297c49d093e27c41a189ee8a4304e40024519920229dc262c1f500ba1a6a261c135000912f6550834314dd11c61f483f6888b127424f8a7d06862b521fbc5090a0e0fb6000836c87d303f46a143d983e634fa1e3c49d093e281c1a189fc8733127424f833a86df127424f8aab068629c21b6c49d093e31321a6c1f51a7d079e0eb81e713f90b3e24e849f07b109ae01e8326808f011c000800d0c26187450a8a3109d20b3c5118cad069a0fdc2e48a2b0b7e15c4135434d801a0b3c51181ef082628a4309849d0c3a04e42e48a2b0b7e102c1e389ba859f07bc518800d093e12741a18a1906da13a42098a29062e011465682cf069a1c741b785a30b7e04e4515436f8932126c2f685f5091a05dc50f436d89d2104c514831707820fec5108cad0c920d36284819d09d21bf4057852b068f286c4258a24859f0f4444b8a2084d7141c2098a29062e12741e083f71456102c28f87e10e0e190c36a85ef0df907be309830e815f067c27488b0808f186430985fb0002011c51685f31461011e0028001001a187c3098579015e011c51640af893602bc4ef4047815e12644f2804708ba)) (q (ReplayFast.packedGroup 6 0x301c0e98c288d8b35fc6b046c383ca07745e146c183da076c0f18bc88ae72d542b946a3905209544074681871a1f5233fc8c7104a096c489466d900a096c4394659904e096c48a46499aa612aa2f8c3830aea0dc632c837087070e0c5c0828717bd098e2f882630c911966143829717c9172e34a88bb04ba24322dcc25904ca20a20d7c1af010d12a631484690951161e31784ac86e30dc45c2452f887211fc25a44ff845a064a23ac5d9128d0ebe16c8192837b09c417f40a582520ab200dc6510035021e28581bc8037021c00d40858c220212043c4ff07160294308830d061e132c26480870ac50d3e07a8658835b12246ba416d871e036204cc37f118500de01b891b10f206b2042c30d010e0c3a00dc08502da074c04c822916aa089c00d8b50813324940b686010ac2184404c830f04ce098c0e9881d0b7218440f382b9069e205c1868475075e208223ac62b0c2e18440cb837f0b36161c17985fb1032116c14d86a309550ebe2cd859f0b0e172c40f416d8c220c3c29783af02da23121d7c22916aa089c33f82d1050a2d6a0b6c6810b7214bc17086170c22202c0ca82b9116e1b042c382f30bf622e422d814b0d8605b43368cf70d4a1bcc1d78d09118211d446146c38c2e184408084c3117d1b060f386bf8b36231a340c52f05e219fc46280998a5e0bc433f82fb05c2161c0f3859b013119fe26684cb04522d54113821300460a1413d8b5a8ceb08a41138b648c9319fc45d45b98c92098c2dc46499006099443446018cca1804462882304b62442165c629059515260e580690a91021604285c683b307ac0ec8bc88ae719d434044ff8996132468786be810b19442978649010a13fc04386ae89ff19242b986b9010a19942b0813b09fd1996332826504b2098c40644ff87260a2c1ad84fe8ae7132c29786490ae6021c26486bf9ae2158a2b9c6490d7215cc04286650ac219f441a813b1a051ae60fb8cd48d5f1a5434bc8e704aa253a34ac25904c6232a0e5c06903951a366a38b0e854701941514685982608745e94683982215c4609468197ae086c5a4467f84ca203a33ecc09045e2d0233ac22f043a2ce2335cc09043a2f3a2e5c6170c22172a064c59b019108b60c4822d04991996332881104aa20b2332c25704c2234a32fc84504ae253a32cc2d304f5192604286490ca2029432ac84504c2239a324c0850c9219463088d88853b09bc14e464d873a2eaa324c26304ca029440742bb81962d12043c0b70576021a320cc1103ba2f12042c925010a171a305cb79050e2ef2300c60104ba099c40a44f188e611f41de41af8d1a1b0c6754085857e06bc29780850c81021e30f857b025e064c04880868577185c30f861105721cb204dc24509e1021e305857a810b0aec2b8857309ce17c445d80d304ba2d1c1618927010a2fec2cf832d123d02164868561123a030c5328a6706fa187c2a68039064e1ac435d838f0d8e1984491820313ba000c04f819717aa300c04380851a66026c16a8d828577305c30b861f0c2222ec28e81dd124e2f2c15d872c85470a8c0e64641814a17c2300c80b04be22d22b9c6410ae61802320cc170aea3022305c2d50ab918062b88c068be322ec133881a86731ac43218338845b0b54048855c835f2494308830f045a14bc15f81ae8b772edc1438c5c835f13342a181af0026005c02085f1014a180415c85ba8c032c342cd82870b0e2c7c2fac2f304f517c626680a5069e0aec13c85bb163e0a1c586434f869e20922ddc4cd0992073413c85bb018e202c0ed8b87050e30722ddcb35050e2d62116c22d0c2216ec18782bf0992150c0d78bbb002601045bb8b31018e029440581db050e30c434d8c608b7716ec49240a5814a17be0c680d48bb3195403845cb88fe17ea2ddc5bb0b8f184418745c58bb633c204cc099129116ee15f84c9035e004c02085c7039616ec2e245c7858606bc0208ced1176099c28e88248b8b132c2648563116a097c40580b901a916ee0f68b1a8b73099c40240a5899613242b380d506de02dc2b140a18b52171a001c0a5000602822c8c03300e2194437745879192099c413457b816e09322b6c295177515a612485628acf062406a44bf897e21fa2a5c05f067d15262b083a2845b15c4492422b8a9208b41158b488a932cf41178bf28037132c264801a8a8701140d7453380a21ac435d86b30d0e195c32389b6803709240e5801b042114be308830c8a37097449245198b1a204a278c2230d2d066e22e819a898f13c42634507807625ca282c72b0da1140e0cb8748830310ac0c042cb85ca0b2a1edc3db06490db60cb836c8a0313b46ae44c580720ca2261c4870bf513062328d6284d713ec13542038446080a0dfc1df037d0b3617382cc897b178430044bb832e368a253c3111a4511c618886f8888b067c374444381fa011a005c00b1505105e0c480d887ef13b437743ed8e6607840f58b1484070224296820287d301141f0c17702250f660748112853b16a414e43b980ce0cf21dac18702f5049600e812507690ede29983528747143419f43a180c6064a0f4c1e90e650e761f083e717710e0e14b828517190dc6142829717250dbe24f80b903250db623084a886d70be4685432b81560e0c2a78370851718fc25a41c58db61fbc24d81c483cf18e4443419b884e1c846d984a6822f) (q (ReplayFast.packedGroup 6 0x14d631e85788a2b072c05f806882c3157c310415d82c20572286c2f71b4d130e23e84b288b30b0c184415d82ba00a20b1c16308b111e623c845086f302e41bc443d80ee050a024c049197d0ede31784aa85af13246bf420b85f217d4042858a80d301a410542bd994e073a105c515067d07d6494859b124d060e16b818282ff162c13b41738d9a16842cd898c82af055c3ec859f1001055e2d0859b0fad055615e8d36825b27742a389d880d718bc0cc83850959004e096806b02da004c31d863f0c2d04b631f873a80f3130c0fa406b890a06240bd81570515004e2428013020a042c03c83b7002610f40968435090a01e40d3810b0932178c0c9815902aa05cc2d5820b0e220924286853f00d60d4c0bf82408a1b371c12985610a1910f6242828a876f069c3888d588493042c0828d59032605546cf4079802601e40abc1391a5501e6009810b020a121425a86110e2216346cd401380261584242817b02aa05641db8079076a04f40ab8249010909364938925117614741b842498312093411e81f102ff34741b1415780261584242817b02aa01e469083b5087a055c0bf863b049214d42ee82390d1a07ec3814013890a05ec03c8d2102aa055c0c4817f04a2004c17b85ab9a66084c26585ab06c5004e24283b500f204f40bd815702aa06241298251002618fc39d8d890572084c26981cc8a7f0e1c29f45dd890a18cc17e82130bba17ea03cc0c5093201e4095871702aa02ec0c94717890a01e409b84b50c22042c0828711096316340148d5900ba094a03cc48500f235bc25a44498dca19320fac8fb0b42242a0f0c1d303c2307a03cc48502f606240b6815502b2055c1da861104a6094402e8079096605041c381f50102010c2248d3306c501e63088435096201e46e3820b06f20d4c1b040799a66084c265833106c501ae03c806a8e071c0c47547158caa26a2224c20b08911c4618e831906c51c2e090813c803f136400f47098eee1de401447038b3623a237fc05f01011b7624386028d9310f431b84b888eb014c2b884e903da11d22b4c56911fa117c47a456988d61b220c0c45d030114d629a85688aa713ec36e40b18aa602c2092c5b102490f6e01983da814b16d405241cb8a2a072a36bc6ff0dae269421389968a93143c2a446d78dfe10b436b46ff9312263421589848df3017c1d14037980a309c5b78c3b193e13bc0eb80368133026446245698a1e15a204cc09911791ba62f781428dcf17bc09f46c988ba21ba360c05719c51a3636086c90d191b7e5cb83d117351b7627984ed182d13d627784f509f6324a36cc3e707aa319a36bc42913251b4e21f812308451a5e47488e50856238a33ec05300a22d2a114c58f0d2d089e33e822916e2089c33e466d8cda04f201bc21f006d1aae25d86ab1a011b2e2cd88488d47061c0c6809719711a7646e823c8d2f03e41de46958b36167c42a46558b3626aa328c52b19b9172e5a6824516a5171617288828b230e441af458781f217da2b1cbb9182a0a0c62f437581720dd22adc9a50b36269a286c50d0675092e264824a8aab069c0d1823c89ff1ee43d9842b0f59092e2658562814313cc2c840858ca2021405085548493187c124824b09fd0286050855b04c7098c32a42d381ea0b4c13a406380c60cfa2aac651010a02842aa82570d45021632885870b9602142e245cb8b0e33b42e2c6510d2a02820a7c26f029d161e3288d990b8a02142c345c59b3233b42c3c0a10ca21a5a2abc31907f91556414826111950fb624885c506d909560cb814b0b0e1aac164422d8e3e1b4a050c1e7014107263bc877709c902860508926803f007c19f40a18d3a031434e801b0c36172c2aa85570142248c3bc87770856139412a8920814318446c4801b061e06c415c80a1045a22ea050c0a10c22362418782b90b96155c0e4801b036204ec48b890d117606ec3608b1903ca2c3a116c22d03da0fb22e5c5cb124919b633681448d3b249c2cf891e8d03135426d85628cff063406c466d824610fa2e5c6111b1202842e5466b82960b8c68b465987160362154c1a503520aa2320c6e70e69185e6c4860084ab10cc12a441b9242249c214891e80d7070c03542af863e0c6c20d40a18ca2028214fc77f0f02139210cc28717c5028610c80a112460a7c1c78d02853f1844187813b0e8d02862ad82190036079c49288bb124e147430b87791a5e184418782b9122e0c340d880b70c36167c48f80a104aa2484215822d87da078c60840a18ab6249431582af0c3e109409984330142064c4908723045a1a740dc829e8c2f069c0d2857a87db185c30f86110d961cb41d5c64103ca074c61542198ab6086212ac3ab1a490866131892483d307a41f64101843219aa00dc1010cb20954130801b0ab620a46cc801a8cb3006c6ca81010cb2095c6cc880e8cb3156c46544c38b3e166c47e41018036040432c86811245040630886170202130c32c41018036156c0f386110dae365418682e10cb234341798d990cfe1b6433681011aaa052c40c825b117119b633688688cb3006c2ad81e71b2a366433f859b0cb11b6640f825b117d196632c88c88daf243c2cf89128da3023c10846cd935a167c4c7421984520862342c6cd0d09086661e82191811042669481088d9b08646c246cb9626079459646c983ca074c58c46c38d86) (ReplayFast.packedGroup 6 0xcfe31a8d88859318d4179830c854b0a94237846d0f990a963a984690eb108ee1c9835e840f048c20e4183804200640404161863a0c7c2ef847882b3158418d831d017e0dea094c319063e328c64583d3176903be2ac837280eb056422b40598fa209943bd404399520c3201fc7970bee1f2200bc29317c5003e00b8da1001d00ae6e382dd17dd005e00780750056240402f80ef05ba082c5f7833f074606240c680b709aa14441278059002e00fc0218129040e09ec0f3836b0a4e058431f83930be1058626a836b040e134c0b08d6f0bd6107c226844f06c504a6480805f001e082c05b818900b200fc00b82dd0746093c19f851109aa02ec03a841904f204a40b08183061904a631f8393106a0e0a077c00f00ea00ac077805f010200fc6e38cb70252079c15c830f028218d4219807881df371c65b80ef001e01a46af85490a2a0694480805f063608ea150c293052a0a045bd423b825208ec03d857f198204ec04882a11911082e16e83a304a501d602086ff016e359c26486590a9500ae007802b00d2357c1008dc7196e04a40778515034a240418d8075027632240c982a5028e03d404887ef04da10cc21a843702761094183820b05c20d041a583f1134606644b482c90d521bdc25489aa87e3218c2cc88648697099c423859910910d064c58267107d01d60158dc7196e04a4077800f00d2357c2a485151202017c18d841f0476020401f8074847701ec0c980f3012212c2015c00f1202017c16e81d917de0cfc1d184d50a22094c0c480b700b204d400b8043027634940158393047611f4203423b85ba00ac1c983bd08e60a2a015c6c3106a13c4259400f80be072c007808106820fc4332802b0c0104b6422825d105100ae0208639005619ec120823d04760bbc46e84d3069618ec2a5826706ce04b21a5c2170082010c31c867b09ea08f42f188dd0a52134c31d85450a96022c1a5870e8833048415c80ef05590d06007880f06820fc636c85348683239c12f88ca8477010412082ef0bc503be28885b50681007e15c8d4c801f003c1c5801e816321ac16588d8803f35c4007c1cb1b322fbc02f833f0992134c288800f01a602cc18d801f00f61fc4058818909aa048c4808d67047623941f880ef026e04ec20c80a5060e03ec13b82ef05a21c72077c12300f6349407780f907050fc647382af86fe237a11dc4351a0502c66b381d902761c5a007c05f067e14441d18bef003e36640f381cb12020c6c00784c900f6359c66081d919d204ec09a82b91a4a33bc0588573049902c61b5823b060a1b7a007c05f067e14442648bef02460e8c00f8d9900f6079c4808333063633040e28db119d217e41f88425026e04ec20c8433066235bc3118635091a003c0588903120a166447b40b18ad202c2007c8e7001e15d422440b1894a1bc436786f9055e11242e088d5016223c21f8c5f900f633046d881470246071426a84c91a4a0e540798029077a024c06c837d0ba61b7c1f88d6704761c762b988ba87e3048c182814107e20fcc1b14621832e118432445d386d618d40d886210ba615cc462886911860edc46045f98c7e344421a84b50dbe17e431046df824601ec3108cc1038a346436f8ce68e2f34941d983ad1b151be647680b1119918ce2198d24868b11b40cb834483c30e2c5f741d983c20764319434b8d7a0d9c1a546398df2074c31c46f9969e079459b46df998218840af8d188db3156437c43099ace08f2150c0f50051082e31a82a104160c22366cb83050a2e42360c48d06c90aee15d8c04875f183c18742a5854a0eba34cc44b0919154e5fc8c0b07a62e0a27ac4f50aa62ff2348c2f7060d1a263088d688a4f24242cd89068a4708e435c44bf80720c9c35986470a46149c2848689045e12fa344c5bf185919ee33d81dd03ca2f2a33dcc1703a630c2322c487080d18ee31d81e503a6309231dcc0303ba2f0231cc1dd168d18ce0f08bbf03ba2fb20f0c1e503c112fe35986b50c8e1c4c25f85228bcf02dc12943f7832e1184255422585c2089411543d787ae0fda23fc5e705bd11d623f8633096909a60ee8571045e080c348869904d100b601684748c2f0a141498297171105562d7815489030afc18342e782960b9c0b744598c721162223c63505f612021dbc19708c20edc6d984468bc700540208d808407091410145dd85f2369a2d5c3b30845163617f830c8b1713ec2624547870212ea208c2f906150abe36c86de845308a42fb40ef855e107c0c980ef0fe106fe6d881788023004430f861306fa15f40c88499093e007606c883480232bbc0088acd001a13b42c58a63008e00ec19386b10d76198435a871306c61b1c0088acd0b16298c023803b001a13b4425801d152e28b458282031236097c4cc40e183da01ca00ec84b152e28b41118b0480230034582835515ca14ac516808b062a162c531804d09d2011c07080350022283c4808ad90a8e007454081f31a3900760ce86c0802328b42c58a63008e00d40708b0509d201341aa8ae50a56022c18a849d0936127c208858d15b2013c0ce833b067a191400884d5003a1a2433d83bf037e2bdc14c858904f22a922c6ca2d0b16298c0238035160a11d606384748b1728b42afc297000114fe6dd86ee8823127424f805100a61042070c0e301c214fa2a3c5850b0614fe55288a115ed))))) (q (q (q (ReplayFast.packedGroup 6 0x9c13d82d1058e0c6418d831d040a023427c828d18d62d746198c650116131410f853112561ac2046c31906360c745fa8bff179a2cfc27b84c50d621b1c10d808c840b0c6418f840b040a0a345fb8b4317a2347c606420586320c7418f8c6d17d62d7c61a8c670116087c29882050d1e09aa15dc31b063e0ba4152828d05750ba60f387e28577310c2058c44854b0c6c18f8be108162f72151c31b063e2e3c2058b8a84d30c6418d831f18aa102c629418386360c7c10341298782009c18c8019063e0f841ef4075846a2fc2038c071026a0c6418f807502520f3c1f18c8680eb0c6418e831f17520ffc5d68bb1176a11041e5807482ef021c10b84cf003206da043c071063205dc1518087054a07dc0f98c8d18d2308c2e785c10f020a2463b8c8f047209a461c408782ee133c00c81b5063a021c0bb8071193613b40f981d1054632742b884be810f021c27984ed1949021e0438182854b0ba40bb40878546022c01c8177099e006419386b10d761ad434386610e26027c33481b500e20c6c0e881f30ae2097c64b80871855060e151808b007205dc038831b19320c9c35886bb0d0e198404f818303a207cc6528c2d097e097c04341838186060c03842a382ee133c00c81b502ee01c40fb8779060e01c40f982390b96035a03ac31d063e1f2c1a0807508a21f6430684b5054905de15d8177069a0c6418f834b00e20d1409a82a2869b0aec0bb834d0032009c08982a286cf121c1b1434d80e20c6418f8403026a0d1614684e1004e0c6418e8c4718d209ec13582c705a21ac43638c6f011a30da15dc17705760d121a5c48907f90d16038828d052e318c09a8ba485770a4c0bbc17705760c74600831917f2304c279852b064e1ad438986830a890aee18c8bf900e200ec5c18135060d05de18c8bf9068a0c746008b4501160c645fc8177064a1aec330809f01861ac435e834b05760d8c609847d12ee27642b2836707250d2e3d48177804e0c6400c831f07820f0c2a9811302ee303a1a2c039168901c618c8071191a2c9c18d8c8516ce00b46474071808601c40138021004a137400c83450e120844342434580861e1c1a582ef05ee0be43ce874f0f760d343a0834504be1dac6ca87b4869b03741be838f05961eca1a5c07104810d1612d80d780861e1a038c071099e006424081b480e3133c00c81b7042e06d40e88345063a08e4038834b018e2db45a98b750a5613cc06b86ee86972cac5848b1d165e14ac01c84f3064e035e35886b50d8e1c4c49e844480e301c45848b1d165e00e448d84f301ad01c6019805300e2194c32d80a116ea246c61f4345899e006418d831d1652325401981b7042e2dac64c80c7011613cc29f42a385461ea2176c63709690ba6267801903690b3617b845885470c6418f8ba6853f0c64245836481df0e2418d831d01dd055e091834481030e2c1ba4043853e020402184e1004e0a8c6de827b016e008418c84d7063e079c0c28d93039a094c308830f19da04ec09a840302ad0a8e2678019036e0a8c15f807f03fd0a8e0428d69016e094c151802109ae0734164c2b9030a0b4418342a3804a137417f82130d120c3214fc0430102058468582f3004a13741b582131ad2187c05b855d0c6a0c3c01384d702ca064c6c482a2853b0ba468b40438086020211dc319063a045e245836280871384013802509ba045c11d827900860a7211dc117004a13741a4823b05e20a761098299810a35a211dc0b7004a045c3ae802109ba135c18683070c221a6c6b480430425045e26b8691057202dc39d80d50d2218441a6825281031c440408da10476045a021c2f1008508ee242815906320c7411d41178e8236843ad811704ce1d2a08bc2bf099e009426e8019022e1d8c1648411042606dc2b9874c822f0b042cd876081031c441a5874102b2020405587c703ce166c3e24081822e36f43a0845b0102138401381e704f606143cc859b0f35061615c8121075e0aaa040c159030a36f4040814b0f4a079c14f418586360c7c2488495092e1f043df8435040d020614c8dbd032a056401084d701021bec0f38185022a046c14e82ed039a0f4a14ec1e70746166c3fa85470f89061618181850d421aa414e87a5053f166c3d1429d853e2004159829c853f09bc166408186060a646de819502b2008426b86730cee045408d829f039a0f4c010829909ae07340f38373099e00640da802106360c7c20e808108661a343b6866b0ecd0f4e01084cf00321dd40da80810d190e8e0f3811b022a0d141b9c59b0fc50d1618d831f086a107214fc2ed053e0c6c18f8d8f1b1209843ee42ed86360c7c3f282611b110a7e18d831f1b2a36241b9860f08460b2c3cf42618c1e108a08bc1170f06135c26e84cf09c2079c2cd829e822f1d0408b82610ed5045e6ca8116843b0c7418f879d02c61eba08bc74108b605641e98265013a059c18e831f0f861ff421b82ed022e1fa40b183a30f421fb42eb8345043a1aaa08bc195029a05bc67b86f3022e363c3f643d387a61d0221bc319063a10661be835e87a70994130877086970dac1a5833f1aae009426e82c9042615ca1a5c74107a618d46c4834a87e318d418743d38c6a356a1d1c63f0b190e0e1c187f50c5e1fea1c1c62b0c5a1fb2185c2fb06150dce1c083850f850d2e3b282670ef90d0618e831f1621) (ReplayFast.packedGroup 6 0x101c02583fc836b0144029804e83372b244508a9e830710b46a5408d9aea0434046406780ce0e820c0c48902ef05440bd4095812a14e41084167850e2f6a0b0c1cb06ee01a2066c053019a17644ab415d81c60e9a009c013096d0566009815c82af004c0df4153802612c20a8c0131b61053600982488253004c35141278026071208fc0130fdd046e0098152822f004c28c411580261fc2089c0131b3d03fe00983b081df004c07f40d7802632e2060c013024d00a600980288153004c27240a789e61ca202ac15b00a9027615c870a810f047c21e4081832e1922038c21704c5007e0d481a5003d01ae0d181a50d19016627181a309a2137c26c81a70ae615540e44057802603746db87ee80ab09c416f404391fe015201fc9a7111a119c4cd40278a1213bc0eb8524804b1194237846b13b5008613782548027079c0094019871e0372009c0190e9e060c009836b0ef1004e02b87b900261ecc01f821d036a1bcc67b819703761ea4232814d0539006611d81828027055c009803f0376010c3d44013830600fc0dd80270042009400c831f1aca120c3d4821d0e821e7400984bd0e9e1c24232809d16e5010e3d68397043900fe0c18161037600fc0218d65071a01ac3a1836b00b101ae01f80430f5e01ac3dc8071071a11940ab85db09260c043da87ad0c56153c2d386410e4101c601f80130e9d01ae3d38043070e00fa021c03f06320c74241835c807f015c01f863100d6010c04381bb06360c7c040404386320c7402185910e89010e02182570f1d01ae01f82c70376009c010802509ba03bc03587cd02ce0e440218215018201c40538165198210fa040c8090da501ae03581bb0f5101ae18c831d022e01aa038c48b0376015c18d831f088e0c2c30a86d300e101ae3a7845d0f72015c0cb806b036900fe3da8383037600fc3e587e700ae08ec3ab819708d6352c035c6f319ee19aa01fc7b3070601ac3a08081007e153c2a88268807f0e0c3dc81bb06360c7c05480d70b4e16a401f40d78602015c1f6823b0ea502a61c1806b0e8202a41bf85db09260c0402b845d094a1bc438085a50376015c18d831f0da6021c0bb866e815302042ed849306021ee40dd80570f7a060422e811b0b521c041f686f10ea212941be829e80d705442ed849306021ee40dd805703320e1403586f10152169c0cd80d6815302a43dc40d78e02153c2a882910f7902a6249812900ae01ac37d86f103320c6c18f80d702b21c042d28423022a19dc05480ab022505662a785510227046c0ac811281af015c03586f10b521c042a880d68377060c18c831d06cd06d6316836c83071eec2cd87b882cf0c6418e835e81030c6c18e808082c715044ee411b86360c7c3ca85f70f7d044e18d831f0f0a17dc3c640a780ae021c0bb868480af10940c1811b084a015c05382ed0f65029e08980a70f59046e3d684270f52044e18f842500ae155a053c7b908521ea2046c1870281015e02b84cf003206d42128113011a1284212818309fd0236053847d011a13fc02b8425099e00640da8113858a173a053c7b30f52086c0dd84290f72059c02b80a702c6044a053c02706320c7c1f483de80af06ec1518427014e087c24a840900ae09b418c831d09fe1ea468a8487091211dc3c987bb0e9e1ebc181811b0c520d7c0a6819706fa0e241c883f70f4e09ac3a042a3843e1eca053c21f0f6a029c3d9416385c21162053c21f0376015c13682a30c5e109c24a840909fe1ea468a8487091211dc3c987bb0e9e1ebc18185ad0976065c2ea86f102c6029c38042a386360c741be837f070a1e9c1ba874084d734f437840a78aa215343048607092a0c6c18e814d076e103432780a706f609a6021878882c718bc1bf854f02c5087e0dd805704da1254241847d090a11cc3dd87a90e9e1ebc2608429029a1bac3dc8d150d921e4c1c783870606046c3a087a7032a02ac33b41638e0a1bdc1fb412984be058a02bc08d0f5a04a402b821b043e12243ac842b08b21d8210fc459043e109c21487f4843f11643a987d7084a10ac3e6810d1a91086e242874e825304a40dd84290f5211f409481bb085610a43e684870b361fda0ddc08d0f59058e021878c8253023402b812902c5044e1e080270632006410d821f02262e82094c12900ae06ec134826a852305643c5426b82ce138401380191a26044c13582b904f109ae1518291054909a623e8128837704a402b847d02ce06ec3d4821f804e006418f83c104360f140898ba284370c6418f83c907ba31d20ddc31906360c7c63a840b18e504a604680570251058e22c87e28253116427f408d884a060a02bc425030604a43d484251a92058c094802109ae010c04681cf00ae04d415f830509c2009c13c802109ae010c0e7816302520c6c2ce859b037610ac13482a5007a0ca435d86570436074c3ba852f0edd086e58b8c1b040b078c2e841bb890e1f9202bc4e1004e09e418c831b063e170c60c8c4116ae310c6228bd900ae142c2c5840b0671023601384e1057206142fa808d0b361f920b1c163040a04d4270802109ae0afc15c82c300861dcc0e68cb30f321f8c3c882a50376078c58b4205884a35220b1c12905c210942708027063a0c7c24482bb04f209ec0b1808d0fc616bc6a487db0eaa053418c831d01fa17343f986230fba1064310408d89c2)) (q (ReplayFast.packedGroup 6 0x34275804314ba00ec1ad8a56807701340eb80070022126424f803b0a021aec35b86b30cc21c6c32385a30a3e15941c980c306ae285c535816314b5010e02680e307aa27b40eb804714ae140435886b70d661b5438d864702ba0e942d1851f081e010a023c0070022127c1fa835912f20da452d40438c4e1754003848f0ad615bc084403d8376062c51983d5004e0ccc012808b03de001c00884990c3a1b4c1fa813b0096295c4fd84f700a60ca435d865700de031c50b4033827607ba013c18b004d00c60038011093a127c018402783760c5c01280070022127424f81d714b20e7c519890107aa00344fd84eb004e1ac42388a5700630e641fa84c901bd009e026819d043d009603980250116001c008818f027e02ac1e083fb004e00c452f8a5713f613dc01983290d621aec35b86430daa195c37081db00b500c60c7813f000e00441fd83c1007a28145648031015a10c402186e2807b0f0427d803d06521adc3708047141a02b42184047878213ec01e83290d76010e32b8204804f0094055807300a2063c09f800700220fec0218a05059e011c32b870d004d010e27c83c1007a0ca4359864701c21a9c02140e1878e009e00685bf004d01460c78025027e001c00880ab07f601cc24e849f14ae29644fd839f00660d0c1ed80510d76195c0d540ad8b7e0032055c0730c26126424e861d0b921b5a039c0ad02f900960f78135000a009430f861300e60df42be8499093e01fc41a40738932127c349807f072601ca012c6130c3a172401280ab015b0a5c53040ab8932127434b4073852e2972012c0ad000207bc0c881d1004a002c02e8110800302ac0004047806201440ea80728003011c52a8297000102ae02380e080b727b42c18007091e0e7c0e5805308620e9419a842f00de16f407280e701560e040cc805b0955038614982950205022e0038011072a104c0dd40898a6611c2023c047052a287c24d849d03de110c0df8c51008e0a5455e83d501c6160c18b800d09d6013401a808b1516067c04480e10dfa19e4358864b036a280c0fb8d1d156e129c56040e18a5a2b02045c49b093a07bc22181bf18a2011c01a8295157a038c2c18317001a13ac026884b1576022c0708ab71a3a14f40fb800b1582280c0ce80510d15038624d849d03de110c0df8c51008e0a544258abb006a2af400684eb0a0e1ad438980e1140607dc66a821712862b02070c00d036a1aec32b80e1001906fe0d08a9d052a28e20a4c089033e01440a441a1850e068400241498292080a0d5c1bf00e506860d58443038a0a1400380110886104c0d08a5f0b120724221800d09d6088c09a89fa844707b411141c983560722111c0070022104c52f8317009a16fc2928707043f1bf410f8a6a8003000450f41ab84fe06aa0e5ca5f08160e7a0d5c1ab051a0a3c51941ab851a03f4081c001142d001e081800703170a5c0024007820603f4000828d000e2872081c1030886062a081c00714a6285c14780008097012c01d803313f1012e51d802f1409010e027800c800f08d4003845b0c32063c3098043026a16540814043808606ac11a800708b608ea021c04b046a010c003845b044614f40e5823b88020e540dd41cb846a298402181b9073e1c640e54223846a001c22d8a570886101a025c0070782010c190845b046a101c02584cd115a298427b83230d6e1c6c2c0800d0b7e131c535418b88b61864309818b044508d6290845b0c32184c0c580fd044705ec081c5fb0205072e52f840b0932127424d89911326072c251835514b908862b88ad083b7102c67541038932126c01f810308c2117c44941bf837e27ec0e989fc837f076c0f18a4c8377126c24e81bb18a206fc52141d78b0616140eb8a5e843f14ac2968a5b1096293a10ec49d09362a8c6288ae084370d4c547416b893a126c5548c5115f5010e021816a83af2284528416b8d26003422d818b03ae00040b580fd02f6157c22d86190c2617ec53585710be622ca0ebc45b0c32184c2fd8a310ae217cc4d5401d8322126424f801d144d010e02181f70886011c0c88499093e1a4c0eb885701b7064424c849f01b620d450541d788b6064424c818b093e05ec06a8393106a289c0b580c7100d010e0058443000e116c68e84071a3a04ec00680070782064424c849f0d2603541c98835158e17a4505402583ba0032004c499093a010c47d4007843a001c01280090bf9009624c849b004a075c22e8463115d075e24d8499004a22ac23488a68013001c24c849b0012226444d40098932126c23684671379001e22d818b02f600242218c8101fa116c30c8613093600040eb80070bf625c451841d7990203f400083cd145105f60008a2a8013002422d818b02f5002610f817d01fa320400482fd03ae0882004cc8101fa086c1118463043e00241104223843e086c0be8499093624e417e849b093216844ed4221800228a210fc21b02fa126c234845d05f60bdc49f421b8936261c0be821b043a0bdc499421d88b6199a10dc45f093226220bec45b031605f20ebc499093a126c49a8939072e24b2004c499093a126c4eb89db072e2722003c1d7000e212c0048a6b0446293a003c007046a072a0ebca31142e28a41108441068d072e52d844114bd07265308415146507161428a52837f0a5c52f41bb815a28cc1428a388097) (q (ReplayFast.packedGroup 6 0x4c32f4025842e0094018c0850a6900ae09c817a804b004c0128665067e079c055802580560b0400980251a1a00c2012c02500261abc06a85ef0146085c15b804100e2011404e402580261abc19f80bb01aa02d42b380130146085c17f82bf061e07f430681cf004a132426a80af05bd02ee00986af01aa159c10b81fb004a15ca038c30f0c1e18d415482ab05fe09c408a4041856e07fa018c71504b2254c2cd8950805b00c40e3402b80261aba012c6d109a60072009cda1002601c40128217053100960098059042e00ac00780850a6a009416482b9030a00b46998d2b061e183c69b82470086181404880f502a601040734025842e021429a801300e2085c0f380850056004c05180b700f603a41298cd51a7e134c10985050122026c01e8cc10cde04bc695802480b72f641438b7c805733b410b80850a6a004c038400180020cf2012c69703d608b2009cd950025006e366805b0431004e10b80250026006c05f802b03fa02140e182511b2e085c042825101760164089401b808207cc127801b036d02fe0098025042e0d2401581fd03860b0469582171abe0164051808504a206240c680bb061e183c306863505fe0b7c67780691b2e050c07f86d2817b171c6b44013804a028c10b80bd05e202fc02081f3002502fe05e8ced0582343405540bd8692009402c80a3042e0afc06f81fd0082038c00980b7017602f417982d1058202fc07f80c881bf085c0128349057e07cc67680a301f636240f3863505fe0b4405fc0df01c20acc05f40fb842e009412380a3008a3624074863505fd004e02c81b70996006c009821281e7112c37640bf817e0a1c625822f16ad038e02081f301c606da076c00d077502fe599822f173d01f634c835e805707c4042824e804b364c15f81f903fe34ac0e180bf1a56039c2b980590146085c6c4807d0c6a03a417f8d33004a00ac30240e980b2083c16a80d7000d039e1c98835044d02ae06f859b015502fe05f8247072620d408040e58c5618b44d140e192ba099441840df908e09944d440c981be032442982651395032634a82650191037e2d0859f10ce09944f440a38902085c05180df0a6a006c0d840df81c2037a071c01b04a503866d084810146085c0388cd519d9037e24086ae81b70fd41b040cd8ace05e2057c5e5036d02b61478b8080bf017c034820a8157212413289aa814f0a5c5ca40a38456089433a409b8262001a04bc0ed0051022e26d8276811308f416a824080e7085c2b980731a65004e011801280e71154376406f8022001c098840080db08cc033c23116e9019608a8029077e05641a8809680c304340c0405b852e1b32029c0d9082e014607d8114809f19fc0a0404d924e24842158922809711b422f888a8093057c0ad8028808f01dc08d80070166044c0bd40438242001a012c123004a330409e807d02a100f605b80068077185c0b38b7e8067239c40788e506f20aba018c06500c2001a017c5e105e617fa016c121030a02dc6b48007012203d408f40018002019a013c00102fd0096000814c803b000415e401580020f62008c0011991003600080f2801700043964009800203a2003c0010325001602980a6800300440028025000207bc30f819103ee148c1cd800b04a20b5a002c005004a110c0c7800700da04fa003c009006600240dc81910c3e094c0028025000207bc3098499093a187400881f70a4600342e480070af2077412288d311aa2344467857108562c02008c00501460092004c00503de0094221818f09fa0e6c09f4007800a07bc01284430342184c24e861d09362a5454389ff18a207dc201800d0b92077400440058062009424e849f000e00141998901002200bc41581b68023001424e849f066d00160f7813b000a139c00380310c3e184c2bc885b032203540068499093e20d406d801d158e06d4008400583de00941cd8007006200340028add1462284c56884eb00a6004606381ed1261001600684e9009a07bc012861f000e00440188443000a064424d849f005a1ae40d881b703a207c400a800b04a60674013803b015e1bf4294852b0422086a01dc6b10e0e14045618221128d009e02681a10b06164c0cd83d7004d00b600082f70059004618883131585001e012800700220fd4452403183de009422180050342001c008803306b2012429e800d042e002c026819d07aa13ac2d08597007500b60f78001004a110c00281a30342001c008861f0c32126430e849b005a0f0424685ed006600c41ac84fd009214f428b800d042e08e4005804d0a760674054858107aa13ac01dc16b043a0c543284033804a110c00281a107aa0f9c0cd402d805a00cc006804f0322187c0dc82530c2615e40f782bf004a07bc35c819101aa1802019c1ef027600b400380110932126c01783f506d61232017c00d009e01340128443009600cc5098ad109d600ba019c0250886012c0278001047200140d08033140a066c5108a8d062e038c0a44033809e0c44274804d0002009411c81a1005e009c4fb89ff0b06026a017c1dd011100b600684eb007600942218005006600b45098af3005e07b4066402d807600cc30f86130aee007401680da807707bc30f86130af204ec42d4027893a126c5008c51141900960f780250272009400082e1000e00440dd8027031628cc1ea803d0b6e) (ReplayFast.packedGroup 6 0x2001c1fb034a063a000c6e7026610ec2198017078236640618029009e085c15f82b901ba0dac186804d0ace18340008061000a062c16d8cef080a0d5c02d800316d22c2c33e8d270141000e03584a700721aec33089dd000605a45d7406b852a2eaa030c7150ae21c0c030851d03050186055870280b715b4641404f805210ec36e802d802607d2002cc8318f22c8c0028c7a805310ec21c8d99004e33b406e837d00520afc177855b005a00de2cd80da805b23ac4d5825d12a500ae05880db0a3a1952014c36b004f366415f8ced0249006e06a80b5016e0ae40e3868d02cd005e013801700361224046401b804e005c00d807b00ee04341fa817680370434015814507ea0ed200bc06100fe0cb46b380170036018403b823d0aaa023a00dc02d004e0504090812300c201fc2e78025002e01ec03b867f06b608f420080290326076400d402d804e018400b83f508720fe41f5802d065a01ec01b80d9016e02bc07a869c806f009c030801707ea10e41fc83eb005a01ec2aa8052805b04c41be80d306aa070403d80770aaa02fc11e802d033e010c0738036805b08f4100807f005a01061b881eb03ca016a016c36b02f1005e016810700c2005c03d80e301b100b60168017004e013a00dc697003500b600b832d00c2009c1fa83f907d6105c06c80b9016e01fc03d80af00e622ec0ec8075034a00b408a805307e206f200bc061004e034c1ad838f002e061c091812b0262048403785cf19de068200bc38f07160d6c03080d3004e01042e78141020e0fcc0358207002e0fc4003806d80da0bfa00bc1bf002d01b602c809280d72fbc2a585b30c65010603080d300f601dc01383f900d6010403a406b80b20122030c0270bde00ae0a183f90279009e015807b004e01dc02c80608057009c08686e7004e0fd42b3802a80cf01ac3b4402f89d600ba013c027026a0146083810f00b2063a01bc091014d005e3018067002e06740af8cc50291009e013813b006e074468e82b90d1a01362b38ced005900de01383eb027604cc01b82b9057e347467680d50ace02cc197855500a203d404580fa806f0afc0b3402f8b7e168a013c6e700fe34741618027005e01ec1ad847d00b20c340a880130482183c060804d0335009e03f8d1d00fe00bc1f781bb004e00bc02c83ef00f60d6c0294027857201fc03b812f1b320b4c01e81c705860c141b780d70972009c17782d11b32030c2b9804d006d017603f805c807701fc01d805d907a34fc02e803d09a6028a01dc03b0356305201dc1e503ba2f1a017c40100fe347401782b9007500be03f82c31a3a10040368475005e0ae417c873d003606e439781638026058c45d406d80fe0b0c68e840105720a2c67781c307521cbc01f806d0ac616fc0b188e883871004677828b00fe01ec03b81c305fe06640c9cd3f0a1e064c02e41c385160bbc0d0c1b9003505de02c817682bf1ab40d0409382be024a0e0c08901ad06fe12081b88377003c10341b980260132060c023075a03020dbc1c105b906d635f88c8836322044b2895b0596259a0d5c1d3185d031e0f181ed018e2d1a047c08f01fd06a611c8db480e3128403840978352025a042c189010906864a2893908ce21da03ac075051a0a241478b7e80eb01d4149829516f9067e07382748337066c14982951705067663e8293181d066e5d2829717e1066600d81630d2d064e0e38247001a045a0c8c98b0a3a2632000c36f000102c647580b111c904b6096826704b6253a0c7c11501a9062e0c585c51125062e17582e312d9060e4d682eb11210466244811880e301c4314862f13d105d60ba8006804f09dc340802682ff100c01dccef0075005e0bf8281002d05fe627828517e105f63728bb307a22eaa0bcc8e511b223ac355886a82cf004c45d416582ca059a078c06901e103a607482fe82d71a5c33788ba82cf231c15988b682cb0ad4158891881e3029419d83b90a220ab2053c2d902c901d60538be680db316c5da8283181d019e033806d046e01d201dc2a10075039e07880e682c70dc40f281dd0c15057645d89270a3a24920adc05d0af5056611e824105ea2372089c64d073a044a04ac09505de23720abc2f71b5904e62658d668133085c09c40378756026401b415381ea09ea019c37d0065054608a80d8829b0dbc0598365020201f20a4c35508a104e604a857281e70d7c07983648053069c07c827d041a00a2092c013121a146c45d411387ca324202ec05d107a02dc39b411180b2055a038c62b00e104260cb873e805f18d401741038c5a060a047c08f01220042054c0a9105d04061af835308ee0d9207dc23d042a03d611e82d10481039e07a800681c7016408a40df81be2242070c275024a09da060c0c1083d037e2cd889281b726b444882cb12d5035e0698006810b02140d482de819300341de409382b6047a025c0430126047a01fc03f0096224c23089a08093012404d40bf82b2114a029c67f00a50026004800d080501b65a2806d16c502ee049815906a502be06d8cbc815b035c01480090281019e63f8067182502ae6108b2503be320a054c28d0159028e0488212813b365c06a4085815209cc08a40718c5a18944f2404187e20bfa012c38f0985004e0128013042e01040188600808300940098d990d5d00966ca802500fe010400985b88083)))) (q (q (ReplayFast.packedGroup 6 0x1ec00b800b0002003c0908015802a0502007c0170032003c005807f0002366400dc5cf0026057420d816518e1003e00c80d30016003c0918421040e16c402c802e801f005c00c80d3001e0904000807b002a002c0a08121023a01fc03d80870b9e34ac18782ef0c2209d408b883d0331003e00c80d30016068c00781230842081c2d8802e801f0064069800100fe359c26680ed003201fc00580d3000201ec00a88a5174e005c04381a3015a008c0a081211ace133413c85cf1b3234ac0074019802e002c3744017803204bc06b80d3002e0afc097800105720b0c66a801b00b2344468581270126123401f803b0e05006e66a82c3057204d46cc82d30026093200cc017057e002c2f7813f0a86006a007c02b001e081c36b85ba802f0004161800d86d605ca005c00b1a1e079c006800b0cfe105c1b780351a56006400e800b01b202cc06e813700f619fc01a8001087e002405281d90346229402b80170766014c18382ef01c10036005867f082e0dbc0f380190ed2007c006801d0016036405980190002015c01c80370cfe03746cc80c3087e00cc00b861b0b5500e600580dd0032003a00fc00d1b32006400580d901ba000406183310992092c03180370065003600c87690002006401a800b01ba04dc006801f006f359403c401f8016007402b80010032037406c800f016610fc00b83b30da6183c6b740178d820d7c0ac813906a5003645280a88017079c01a801d00020e2c1c7843f0246002c00b80f1199e17dc0d2801f01f2163c36d811f0cda063c02281528017007400c8035071600041c7843f0016048c6cc800d00ee01ec069883d007207640d188a5006d00e647288e911be21ac47388e10ed2235c24880e50206153c02485a90de2236441d836b11d500360008019001a23a42cf88e0806f0dac6b380d7024e132c24680bb06c5003600c8035000210fc09181e901aa19b40228cbb19fe1324187806304c1002e091800119da02dc02c812700be007c0ad8209023e0034211860f0c2a186c00585e6806b0b0c01a800102e500d61b5801c80330b046c880b9016e02d4059818d00fe000415f813d003210fc0ff8045012e32ec66781fd039e01a428986d2804b166c4c7401d83ce007409d8d2b004900ae0c888e0804b366400e807f004a04dc098813b000210fc004801302ba0fc448f802b03b2346c089807d02f900ae01588c6801301fc03d81a5006a02dc08a8515107a161c004403580fe069403b8127006a073465b84d50a2600bc211403580fe06940008ccf003e039c0258160804b007403f8cd5004900be0008127019100960f3801d01a605b41c5801d00fe004c000843f026204ec01281d9118e22fc1f8802b8b322322012c0d701a600040d280690126049c02e801f8452333a00ec1e7003a035405b8d990249007606e838f01aa02dc05a80b30bde159c00f82bf027a00940228da503fa025c2648ccf0039009615f81fe803f000421f4017814a055421f400780b2046a000c059000e01dc000810d00f60602003c0010ace06b2000c00700020c1a003c025000d00460ec876880130a9c15585130d89001e00f802f001200040158037008600bc03f8077003e000401580370012001c08e807b061e184408b81c701b20df42aa801105de0dac00b8035016204a411c81d8806f01dc0c680b30282155407f403586ae101a015c009005e04c401e807f003e005c04d80d706de02cc1af8101012a132c184401f805e01ec0048001006e00d4090801f008600ac0a04035806e00bc03d8077000200d41f8830f01b219fc30680b3028203fc17f81a709b2137c2688084806b00bc03d800101a60fc401a80e9017900d6004802f01ae01ec03f803703ce00040698cc1023a004403b8017038e00d40ec816a806b06a401a8402806f00bc03f807b00ee002400080170262026c01e80d706de02cc1f8830f0c1e183401b80b3003e34dc08a89e300aa0bfa01bc1c706be04042658d6703b2026445d4035834606cc2668064805f0144000809c8057041c08a40098012009621c8024801300242b3807f082e0df46b384cd069e132c0d1809300f601dc0a382e10002005c6cc838b01760d9c1b1845b03ce0c3c0c28623005603f406f80810ab500ae058802b056a0ac40d8402b80562e741438c48805700ac2ad40098ace01fc03b81890002105c1f8837d00da155411e8089011e024408f80e7008202c2000c00102760094000812f005e04d400b813b0012100c03f8d6719aa132c1b58034805f000400481a3026a005c09d840301ee047c048802f00fe08fc66a402f800204ec0128001001201fc6b384cb026a005c09d8403025e00bc01a8017027604d43224035800e035c0a6402f8002002403f8d67099a1ae410b82e1002e04ec09a840708b6100c0d183c11b32030c0a38417012603dc1a7837d023e020c161836b0ab6037c0388081032e12ac3798cf702de00d404f865d0cc21c6c35d832501b60a1c2c9803718b200bc62b40098072090401c8017047a00040978009007a035c04a835e801300e400b823d0aaa000409d81890122002408f4039800204ec15c8135002e05fc02c8001025e04d400b813b08060ae4677803905fe024c06b800706de03cc059847f020100e600b840319de01fc179805d02c500a6033818e800b068c0c7400180a2) (ReplayFast.packedGroup 4 0x97c4a54015906a0afc348863505de0054311805903a2090c1a48cb1001a156c0cb8019095a1bd4378869f0d9e166c42489ab12be260c4b6832b05660a6c0a781ae8033109421680ef0049005e6c4863503ce00b200ac0db1349004617b82cd1a1a04640b9400f9356212412f8952801b0be406f4007800e0422005c0131176004c00582670002206a005c00300262492004c45b02e1001e37886a519b63402002c47b02ad000e075863d1ab6079c6d3800300621774177850d071a03ac1be8d990ab6036c2cd884904b6254a001cd9503ce004c45d85dd0e050006002800300fe01ec0058001025604140078011008d0006001807f001a33540058007000a19fc0a080010616079c695843f002600240ec81b4800f000c00580d3000a01fc0008d99001a016408d809b0086330400d40058006001406c80b700fe36640928077001604d403d82f702210016001812f0016001c06b400381ba000c0058005020a042c014400380160014082810b000500460d281a30021003e0718174800b079c373800b000200146a2866d095e05ea002c00b019a009c17b800a80070014001400b8016343c007807f1b320494006c1e700020032007c0dd00170064069807b002e002c000800f02460052007c01903c2005c005800f075e1082007c01901a6)) (q (ReplayFast.packedGroup 3 0x264228013124a001c473812d1b7a25a43388663001a00444478195059600244d18d11070e08e44c080c701a100360098925000e239c0968dbd12d221141be80cf0012004444740098296140c17380091345001e6ca8d890c6a079c00981f5002a362431a848105c2363c15f81e700b21a44177855b001e06dc6588d5f001a080411c8017000e26ac4d6895f12da0e1400c8020800f001c2cd896a800f01641658007003214da00bc6cb108d003e0f3800f00360074165859b0a6d00566c486351b1e0afc24081e7106a005c34882ef002a003c00d801d0596268c421825f12990076403888f04be21f200dc969106e) (q (ReplayFast.packedGroup 2 0x1c005800506d61c0a002c007001600140f3826706d6005a002c013124a079c002871505f208fa002c013124a00141b589aa800b004c492800711ce04b46de896905ca004c492800711ce04b46de89690402079c4d48845000a1aa400480cb0022223c1658599134603144c540059a02361c44780051339) (ReplayFast.packedGroup 0 0x800303ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19711 : (runProg 6 (evenMask 217) (s19711,get4 s19711 0) p19711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h36 h58 h70 h76 h88 h90 h96 h100 h102 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4732,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z5980,Z1023,Z1023⟩,⟨(R Z2185 u122 122),Z7267,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3227 u118 118)⟩,⟨⟨(R Z190 u100 100),Z5125,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u58 (R u26 Z1295 26) 58),Z6280,(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2387,(R Z7727 u116 116),Z2387,Z2387⟩,Z3491⟩,⟨⟨(R u26 Z478 26),Z5302,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6684 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2594,Z3769⟩,⟨⟨(R u15 Z727 15),(R (R Z5765 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2039,Z7046,Z2039,Z2039⟩,Z2912,Z4308⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1083,(R Z6064 u70 70),Z1083,Z1083⟩,⟨Z2240,(R Z7351 u118 118),Z2240,Z2240⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R Z271 u38 38),Z5178,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1369,Z6416,Z1369,Z1369⟩,⟨Z2454,(R Z7828 u118 118),Z2454,Z2454⟩,Z3578⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5376 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1712,(R Z6826 u116 116),Z1712,Z1712⟩,Z2669,Z3854⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5782 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,Z7118,Z2104,Z2104⟩,(R u58 (R u26 Z2984 26) 58),Z4504⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4863 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z6144,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2300,Z7568,Z2300,Z2300⟩,Z3317⟩,⟨⟨Z349,Z5203,Z349,Z349⟩,⟨(R u96 Z1438 96),(R Z6528 u118 118),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u49 Z2515 49),Z3647⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5412,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1815 u100 100),(R Z6910 u70 70),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2768,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z948,Z5845,Z948,Z948⟩,⟨Z2136,Z7180,Z2136,Z2136⟩,(R u58 Z3086 58),Z4636⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4899,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1194 24),Z6216,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2352,(R (R Z7630 u116 116) u118 118),Z2352,Z2352⟩,Z3380⟩,⟨⟨(R u1 Z414 1),(R (R Z5270 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1500,Z6608,Z1500,Z1500⟩,(R u113 Z2537 113),Z3729⟩,⟨⟨(R u79 Z659 79),Z5636,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R Z6980 u70 70) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,(R u127 Z2852 127),Z4184⟩,⟨⟨(R u24 Z981 24),Z5868,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u58 Z2153 58),Z7221,(R u58 Z2153 58),(R u58 Z2153 58)⟩,(R u127 Z3154 127),Z4685⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4766,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1052,Z6000,Z1052,Z1052⟩,⟨Z2189,(R Z7276 u118 118),Z2189,Z2189⟩,(R u63 Z3245 63)⟩,⟨⟨(R u1 Z200 1),(R (R Z5151 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z6304,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R u102 Z2392 102),(R Z7756 u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3500⟩,⟨⟨Z492,Z5311,Z492,Z492⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z6726 u70 70),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,(R u49 Z2598 49),Z3794⟩,⟨⟨(R u79 Z748 79),(R (R Z5770 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z2059 102),Z7096,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u49 Z2932 49),Z4340⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4803 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1089 24),(R Z6080 u70 70),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2245,(R Z7380 u116 116),Z2245,Z2245⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z308 15),Z5185,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u95 95),(R Z6444 u118 118),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2477,Z3595⟩,⟨⟨(R u79 Z557 79),(R (R Z5381 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u36 36),Z6851,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2700,Z3868⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5786 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2110,Z7132,Z2110,Z2110⟩,(R u63 Z3025 63),(R (R Z4564 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4867 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1168,(R Z6160 u116 116),Z1168,Z1168⟩,⟨Z2319,(R Z7575 u116 116),Z2319,Z2319⟩,Z3324⟩,⟨⟨Z366,Z5207,Z366,Z366⟩,⟨Z1468,Z6548,Z1468,Z1468⟩,(R u113 Z2525 113),Z3665⟩,⟨⟨(R u15 Z619 15),Z5417,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1886,(R (R Z6915 u70 70) u118 118),Z1886,Z1886⟩,(R Z2778 u38 38),Z4044⟩,⟨⟨Z965,Z5849,Z965,Z965⟩,⟨Z2140,(R Z7185 u116 116),Z2140,Z2140⟩,(R (R Z3118 u116 116) u122 122),Z4652⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5057,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z6224 u116 116),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2360,Z7647,Z2360,Z2360⟩,Z3417⟩,⟨⟨(R u65 Z434 65),(R (R Z5275 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1517 26),(R Z6624 u118 118),(R u26 Z1517 26),(R u26 Z1517 26)⟩,(R u49 Z2542 49),Z3739⟩,⟨⟨Z688,(R (R Z5669 u36 36) u100 100),Z688,Z688⟩,⟨Z1978,(R (R Z6998 u70 70) u116 116),Z1978,Z1978⟩,(R u24 Z2863 24),(R (R Z4214 u36 36) u100 100)⟩,⟨⟨(R u24 Z987 24),Z5872,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2163,Z7231,Z2163,Z2163⟩,(R u127 Z3166 127),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4781,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1072,(R Z6020 u116 116),Z1072,Z1072⟩,⟨Z2204,(R Z7284 u116 116),Z2204,Z2204⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5155 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1305 26),Z6324,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7763 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3519⟩,⟨⟨Z503,Z5324,Z503,Z503⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6752,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2634 113),Z3811⟩,⟨⟨(R u79 Z755 79),(R (R Z5774 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z2072 102),Z7102,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u58 Z2966 58),Z4364⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4828 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1093,(R (R Z6096 u70 70) u118 118),Z1093,Z1093⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z7395 u116 116) u118 118),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z320 15),Z5190,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1396 26),Z6480,(R u26 Z1396 26),(R u26 Z1396 26)⟩,Z2497,Z3632⟩,⟨⟨(R u76 Z600 76),Z5401,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1762 u100 100),(R (R Z6881 u116 116) u118 118),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u49 Z2719 49),Z3878⟩,⟨⟨(R Z912 u90 90),Z5819,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2116,Z7158,Z2116,Z2116⟩,(R u127 Z3056 127),(R (R Z4573 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6184,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2342,Z7584,Z2342,Z2342⟩,Z3352⟩,⟨⟨Z375,Z5218,Z375,Z375⟩,⟨Z1478,(R Z6564 u118 118),Z1478,Z1478⟩,(R u113 Z2529 113),Z3686⟩,⟨⟨(R u15 Z634 15),(R (R Z5471 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1906 102),(R (R Z6930 u70 70) u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u63 Z2815 63),Z4160⟩,⟨⟨Z970,Z5853,Z970,Z970⟩,⟨(R u58 Z2144 58),Z7196,(R u58 Z2144 58),(R u58 Z2144 58)⟩,(R (R Z3123 u116 116) u122 122),Z4664⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5071,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1273,Z6248,Z1273,Z1273⟩,⟨(R Z2374 u38 38),(R Z7679 u116 116),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3456⟩,⟨⟨(R u65 Z446 65),Z5290,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1529 96),(R Z6644 u116 116),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u58 (R u49 Z2546 49) 58),Z3758⟩,⟨⟨Z697,Z5694,Z697,Z697⟩,⟨Z2002,(R (R Z7020 u70 70) u118 118),Z2002,Z2002⟩,(R u24 Z2872 24),Z4244⟩,⟨⟨Z998,Z5918,Z998,Z998⟩,⟨Z2169,Z7243,Z2169,Z2169⟩,(R u58 Z3189 58),Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1077 24),(R Z6040 u70 70),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2217,Z7320,Z2217,Z2217⟩,(R u127 Z3255 127)⟩,⟨⟨Z249,Z5173,Z249,Z249⟩,⟨Z1341,(R Z6340 u116 116),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7789 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3546⟩,⟨⟨(R u15 Z529 15),Z5350,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6776 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2652,Z3817⟩,⟨⟨(R u15 Z767 15),(R (R Z5778 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2089,Z7111,Z2089,Z2089⟩,(R u58 Z2977 58),Z4464⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z6120,Z1107,Z1107⟩,⟨(R u76 Z2281 76),Z7448,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z335 79),Z5196,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6500,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,(R Z2505 u80 80),Z3639⟩,⟨⟨(R u76 Z607 76),Z5408,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1789 u36 36),(R Z6902 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2745 113),Z3882⟩,⟨⟨Z917,Z5835,Z917,Z917⟩,⟨Z2131,(R Z7167 u116 116),Z2131,Z2131⟩,(R u58 Z3073 58),(R (R Z4584 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4891,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1186 24),Z6200,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2347,(R Z7594 u116 116),Z2347,Z2347⟩,Z3372⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z5248 u36 36) u100 100),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1490,Z6588,Z1490,Z1490⟩,(R u113 Z2533 113),Z3703⟩,⟨⟨(R u79 Z648 79),Z5506,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1955 102),(R (R Z6968 u70 70) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z2840 127),Z4176⟩,⟨⟨(R u24 Z975 24),Z5864,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u58 Z2148 58),Z7215,(R u58 Z2148 58),(R u58 Z2148 58)⟩,(R u63 Z3136 63),Z4672⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5086,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1285 u90 90),Z6264,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2382 102),(R Z7694 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3465⟩,⟨⟨(R u65 Z452 65),Z5295,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1541 96),(R Z6664 u116 116),(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u58 (R u49 Z2550 49) 58),Z3763⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z5761 u36 36) u100 100),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z2028,Z7037,Z2028,Z2028⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z4276 u36 36) u100 100)⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z5960,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2177,Z7252,Z2177,Z2177⟩,Z3213,Z4721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4751,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z5988,Z1046,Z1046⟩,⟨(R Z2186 u122 122),(R Z7269 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3228 u118 118) u122 122)⟩,⟨⟨Z194,(R (R Z5128 u36 36) u100 100),Z194,Z194⟩,⟨(R u26 Z1296 26),(R Z6284 u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u102 Z2388 102),(R (R Z7730 u116 116) u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3495⟩,⟨⟨(R Z481 u12 12),Z5308,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6692 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2595 49),Z3773⟩,⟨⟨(R u15 Z732 15),(R (R Z5767 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2040,Z7048,Z2040,Z2040⟩,(R u58 (R u49 Z2920 49) 58),Z4312⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4796,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,(R Z6068 u70 70),Z1086,Z1086⟩,⟨Z2241,Z7357,Z2241,Z2241⟩,Z3264⟩,⟨⟨(R Z272 u38 38),Z5179,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1375,Z6420,Z1375,Z1375⟩,⟨Z2465,Z7833,Z2465,Z2465⟩,Z3579⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5378 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6836 u116 116),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2670 u36 36),Z3858⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5783 u36 36) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2105,Z7122,Z2105,Z2105⟩,(R u58 Z2986 58),Z4508⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4864 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,Z6148,Z1129,Z1129⟩,⟨Z2303,Z7569,Z2303,Z2303⟩,Z3318⟩,⟨⟨Z353,Z5204,Z353,Z353⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6536,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,(R u49 Z2518 49),Z3649⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5413,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1817,(R Z6911 u70 70),Z1817,Z1817⟩,(R Z2774 u38 38),Z4024⟩,⟨⟨Z949,Z5846,Z949,Z949⟩,⟨Z2137,Z7181,Z2137,Z2137⟩,(R u58 Z3087 58),Z4640⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4901,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1195 24),Z6220,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2354,Z7638,Z2354,Z2354⟩,Z3397⟩,⟨⟨(R u1 Z415 1),(R (R Z5271 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1506 26),Z6612,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2538 113),Z3732⟩,⟨⟨(R u79 Z660 79),Z5639,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z6987 u70 70),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,Z2855,Z4188⟩,⟨⟨(R u24 Z982 24),Z5869,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2154,Z7222,Z2154,Z2154⟩,(R u127 Z3162 127),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4768,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1053,Z6004,Z1053,Z1053⟩,⟨Z2191,Z7278,Z2191,Z2191⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z5152 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1302 26),Z6308,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u102 Z2394 102),Z7759,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3501⟩,⟨⟨(R u76 Z496 76),Z5312,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R (R Z6728 u70 70) u116 116),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,(R u49 Z2610 49),Z3799⟩,⟨⟨(R u79 Z750 79),(R (R Z5771 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z2060 102),Z7098,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u113 Z2953 113),Z4344⟩⟩,⟨⟨⟨Z35,Z4807,Z35,Z35⟩,⟨(R u24 Z1090 24),(R Z6084 u70 70),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2248,(R Z7389 u116 116),Z2248,Z2248⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z309 15),Z5186,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u95 95),Z6460,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2478,Z3596⟩,⟨⟨(R u76 Z593 76),Z5395,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1737 u38 38),Z6858,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2706 49),Z3873⟩,⟨⟨Z864,(R (R Z5787 u36 36) u100 100),Z864,Z864⟩,⟨Z2112,(R Z7134 u116 116),Z2112,Z2112⟩,(R u63 Z3036 63),(R (R Z4565 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,Z4877,Z88,Z88⟩,⟨Z1171,(R Z6164 u118 118),Z1171,Z1171⟩,⟨Z2326,(R Z7576 u118 118),Z2326,Z2326⟩,Z3325⟩,⟨⟨(R u24 Z369 24),(R (R Z5212 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1469,Z6552,Z1469,Z1469⟩,(R u113 Z2526 113),Z3666⟩,⟨⟨(R u15 Z621 15),(R (R Z5444 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1894 u38 38),(R Z6923 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2779 u38 38),Z4124⟩,⟨⟨Z966,Z5850,Z966,Z966⟩,⟨Z2141,(R Z7186 u118 118),Z2141,Z2141⟩,(R (R Z3119 u116 116) u122 122),Z4656⟩⟩,⟨⟨⟨Z139,(R (R Z5063 u36 36) u100 100),Z139,Z139⟩,⟨(R u24 Z1205 24),(R Z6228 u118 118),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2361,Z7652,Z2361,Z2361⟩,Z3420⟩,⟨⟨(R u65 Z437 65),(R (R Z5276 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1519 26),Z6632,(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u58 (R u49 Z2543 49) 58),Z3741⟩,⟨⟨Z689,(R (R Z5670 u36 36) u100 100),Z689,Z689⟩,⟨Z1983,(R Z7004 u70 70),Z1983,Z1983⟩,Z2865,(R (R Z4216 u36 36) u100 100)⟩,⟨⟨(R u24 Z988 24),Z5882,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2164,Z7232,Z2164,Z2164⟩,Z3175,Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1074,(R Z6024 u118 118),Z1074,Z1074⟩,⟨Z2210,(R Z7285 u118 118),Z2210,Z2210⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z5156 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u58 (R u26 Z1306 26) 58),Z6328,(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7766 u116 116) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3521⟩,⟨⟨(R Z510 u90 90),Z5325,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6759,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2635 113),Z3813⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5775 u36 36) u100 100),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z2081 u100 100),(R Z7104 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u58 (R u26 Z2969 26) 58),(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1094,Z6104,Z1094,Z1094⟩,⟨(R u76 Z2272 76),Z7425,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z328 79),Z5191,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1398 26),(R Z6484 u116 116),(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R Z2502 u80 80),Z3633⟩,⟨⟨(R u76 Z601 76),Z5402,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1765,(R Z6889 u70 70),Z1765,Z1765⟩,(R u113 Z2738 113),Z3879⟩,⟨⟨Z913,Z5821,Z913,Z913⟩,⟨Z2122,(R Z7160 u116 116),Z2122,Z2122⟩,(R u127 Z3061 127),(R (R Z4576 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4887,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z6188,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2343,Z7588,Z2343,Z2343⟩,Z3353⟩,⟨⟨Z386,Z5219,Z386,Z386⟩,⟨Z1479,Z6572,Z1479,Z1479⟩,(R u113 Z2530 113),Z3688⟩,⟨⟨(R u79 Z645 79),(R (R Z5472 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1923,(R Z6941 u70 70),Z1923,Z1923⟩,(R u63 Z2826 63),Z4164⟩,⟨⟨(R u24 Z971 24),Z5857,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2145,Z7197,Z2145,Z2145⟩,Z3124,Z4665⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5073,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1280,Z6252,Z1280,Z1280⟩,⟨(R u102 Z2376 102),Z7688,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3458⟩,⟨⟨(R u65 Z447 65),Z5292,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1530 96),(R Z6648 u118 118),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u49 Z2547 49),Z3759⟩,⟨⟨Z703,Z5700,Z703,Z703⟩,⟨Z2024,(R Z7023 u70 70),Z2024,Z2024⟩,(R u24 Z2875 24),Z4248⟩,⟨⟨Z999,Z5934,Z999,Z999⟩,⟨Z2171,(R Z7246 u118 118),Z2171,Z2171⟩,(R u58 Z3194 58),Z4715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4789 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1079 24),(R Z6044 u70 70),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2236,Z7323,Z2236,Z2236⟩,(R u127 Z3257 127)⟩,⟨⟨Z258,Z5174,Z258,Z258⟩,⟨Z1363,(R Z6344 u118 118),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7809 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3547⟩,⟨⟨(R u15 Z531 15),Z5361,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6777 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2654,Z3823⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5779 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2095,Z7112,Z2095,Z2095⟩,(R u58 (R u26 Z2978 26) 58),Z4468⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1123 u70 70) u88 88),Z6132,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨(R u76 Z2284 76),Z7469,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5198 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 Z1427 96),Z6504,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u49 Z2509 49),Z3641⟩,⟨⟨(R u76 Z611 76),Z5409,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1812 u100 100),(R Z6905 u70 70),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2750 u118 118),Z3883⟩,⟨⟨Z922,Z5841,Z922,Z922⟩,⟨Z2133,(R (R Z7170 u116 116) u118 118),Z2133,Z2133⟩,(R u58 Z3082 58),(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4892,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1188 24),Z6204,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2348,Z7623,Z2348,Z2348⟩,Z3375⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5252,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1496 u95 95),(R Z6592 u116 116),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2534 113),Z3718⟩,⟨⟨(R u79 Z656 79),Z5596,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1961 102),(R (R Z6969 u70 70) u118 118),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u127 Z2841 127),Z4180⟩,⟨⟨(R u24 Z976 24),Z5865,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u58 Z2150 58),Z7216,(R u58 Z2150 58),(R u58 Z2150 58)⟩,(R u63 Z3140 63),Z4676⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5087,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1286 u90 90),Z6268,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u102 Z2383 102),(R Z7702 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3467⟩,⟨⟨Z455,Z5296,Z455,Z455⟩,⟨(R u96 Z1542 96),(R Z6668 u118 118),(R u96 Z1542 96),(R u96 Z1542 96)⟩,(R u49 Z2551 49),Z3764⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z5762 u36 36) u100 100),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z2029,Z7040,Z2029,Z2029⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),Z4288⟩,⟨⟨(R (R Z1019 u88 88) u116 116),Z5964,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2180,(R Z7254 u116 116),Z2180,Z2180⟩,(R (R Z3224 u118 118) u122 122),Z4724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1048,Z5992,Z1048,Z1048⟩,⟨(R Z2187 u122 122),Z7273,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3229 u118 118) u122 122)⟩,⟨⟨(R u1 Z195 1),Z5136,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z6288 u118 118),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R u102 Z2389 102),Z7736,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3496⟩,⟨⟨(R u76 Z486 76),Z5309,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u96 Z1645 96),(R Z6696 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2596 49),Z3774⟩,⟨⟨(R u15 Z741 15),(R (R Z5768 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,(R Z7050 u116 116),Z2050,Z2050⟩,(R u58 (R u49 Z2921 49) 58),Z4320⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4797,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1087 24),(R Z6072 u70 70),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2242,(R Z7374 u116 116),Z2242,Z2242⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z273 u38 38),Z5181,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1381,Z6436,Z1381,Z1381⟩,⟨Z2475,(R (R Z7846 u116 116) u118 118),Z2475,Z2475⟩,Z3589⟩,⟨⟨(R u79 Z551 79),(R (R Z5379 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6837 u118 118),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R Z2671 u36 36),Z3861⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5784 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,Z7123,Z2107,Z2107⟩,Z3018,Z4512⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4865 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1130 24),Z6152,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2313,Z7572,Z2313,Z2313⟩,Z3319⟩,⟨⟨(R u24 Z356 24),Z5205,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u76 Z1440 76),Z6540,(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u49 Z2519 49),Z3661⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5414,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1871,(R Z6912 u70 70),Z1871,Z1871⟩,(R Z2776 u38 38),Z4032⟩,⟨⟨Z950,Z5847,Z950,Z950⟩,⟨Z2138,Z7183,Z2138,Z2138⟩,Z3088,Z4644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4902,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1198 24),(R Z6221 u116 116),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2355,Z7643,Z2355,Z2355⟩,Z3412⟩,⟨⟨(R u1 Z421 1),(R (R Z5273 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1507 26),Z6616,(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2540 113),Z3733⟩,⟨⟨Z669,Z5648,Z669,Z669⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R Z6990 u70 70) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,Z2859,Z4192⟩,⟨⟨(R u24 Z983 24),Z5870,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u58 Z2155 58),(R Z7224 u116 116),(R u58 Z2155 58),(R u58 Z2155 58)⟩,(R u127 Z3163 127),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4769,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1057,Z6008,Z1057,Z1057⟩,⟨Z2193,(R Z7281 u118 118),Z2193,Z2193⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z5153 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u58 (R u26 Z1303 26) 58),Z6312,(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2397,(R Z7760 u116 116),Z2397,Z2397⟩,Z3505⟩,⟨⟨(R u76 Z498 76),(R (R Z5317 u36 36) u100 100),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z6745 u116 116),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,(R u113 Z2632 113),Z3800⟩,⟨⟨(R u79 Z751 79),(R (R Z5772 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z2070 102),Z7100,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u113 Z2956 113),Z4348⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1091 24),(R Z6088 u70 70),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2254,(R Z7390 u118 118),Z2254,Z2254⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z315 15),Z5188,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1392 u95 95),Z6464,(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2479,Z3613⟩,⟨⟨(R u76 Z595 76),Z5399,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u102 Z1755 102),(R Z6875 u116 116),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u49 Z2707 49),Z3874⟩,⟨⟨Z887,(R (R Z5788 u36 36) u100 100),Z887,Z887⟩,⟨Z2113,Z7147,Z2113,Z2113⟩,(R u63 Z3037 63),(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6172,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2327,Z7581,Z2327,Z2327⟩,Z3326⟩,⟨⟨(R u24 Z372 24),Z5215,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1470,Z6556,Z1470,Z1470⟩,(R u113 Z2527 113),Z3668⟩,⟨⟨(R u15 Z622 15),(R (R Z5469 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1896 u38 38),(R Z6927 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2806,Z4128⟩,⟨⟨Z967,Z5851,Z967,Z967⟩,⟨(R u58 Z2142 58),Z7193,(R u58 Z2142 58),(R u58 Z2142 58)⟩,(R Z3120 u122 122),Z4660⟩⟩,⟨⟨⟨Z141,Z5067,Z141,Z141⟩,⟨Z1235,Z6236,Z1235,Z1235⟩,⟨Z2364,Z7661,Z2364,Z2364⟩,Z3451⟩,⟨⟨(R u65 Z440 65),Z5285,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1520,Z6636,Z1520,Z1520⟩,(R u49 Z2544 49),Z3745⟩,⟨⟨Z694,(R (R Z5671 u36 36) u100 100),Z694,Z694⟩,⟨Z1990,(R Z7011 u70 70),Z1990,Z1990⟩,Z2870,Z4228⟩,⟨⟨(R u24 Z989 24),Z5886,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2166,(R Z7235 u116 116),Z2166,Z2166⟩,Z3177,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4784,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,(R Z6032 u70 70),Z1075,Z1075⟩,⟨Z2212,(R Z7287 u116 116),Z2212,Z2212⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z239 65),Z5166,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z6332,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7771,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3524⟩,⟨⟨Z512,Z5326,Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6761 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2636 113),Z3814⟩,⟨⟨(R u15 Z760 15),(R (R Z5776 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,Z7107,Z2083,Z2083⟩,(R u58 (R u26 Z2972 26) 58),Z4440⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4836,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z6108,Z1095,Z1095⟩,⟨(R u76 Z2275 76),Z7428,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z331 79),Z5193,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1409 26),(R Z6488 u118 118),(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R Z2503 u80 80),Z3635⟩,⟨⟨(R u76 Z605 76),Z5404,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1787 u36 36),(R (R Z6898 u70 70) u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2739 113),Z3880⟩,⟨⟨(R Z914 u90 90),Z5824,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2125,Z7163,Z2125,Z2125⟩,(R u127 Z3063 127),(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4888,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1183 24),Z6192,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2344,Z7591,Z2344,Z2344⟩,Z3357⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z5220,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1481,Z6580,Z1481,Z1481⟩,(R u113 Z2531 113),Z3697⟩,⟨⟨(R u79 Z646 79),Z5492,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1951 102),(R (R Z6944 u70 70) u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z2834 127),Z4168⟩,⟨⟨Z973,Z5858,Z973,Z973⟩,⟨(R u58 Z2146 58),(R Z7199 u116 116),(R u58 Z2146 58),(R u58 Z2146 58)⟩,(R u63 Z3127 63),Z4667⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z5083,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1282 u90 90),Z6256,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2377,Z7691,Z2377,Z2377⟩,Z3460⟩,⟨⟨(R u65 Z449 65),Z5293,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1535,Z6656,Z1535,Z1535⟩,(R u49 Z2548 49),Z3760⟩,⟨⟨Z704,Z5703,Z704,Z704⟩,⟨Z2025,(R (R Z7029 u70 70) u118 118),Z2025,Z2025⟩,(R u24 Z2878 24),Z4252⟩,⟨⟨Z1004,(R Z5942 u116 116),Z1004,Z1004⟩,⟨Z2173,Z7248,Z2173,Z2173⟩,(R u58 Z3195 58),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4791,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1080 24),(R Z6056 u70 70),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2237,(R Z7329 u116 116),Z2237,Z2237⟩,(R u127 Z3258 127)⟩,⟨⟨Z261,Z5176,Z261,Z261⟩,⟨Z1364,Z6408,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7810 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3572⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5374 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6788,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2665,Z3842⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5780 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2096,(R Z7115 u116 116),Z2096,Z2096⟩,(R u58 (R u26 Z2980 26) 58),(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4860 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z6136,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨(R u76 Z2287 76),(R Z7472 u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u79 Z343 79),Z5200,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1430 76),Z6512,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u49 Z2510 49),Z3642⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5410,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z1813 u100 100),(R Z6906 u70 70),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2755,Z3885⟩,⟨⟨Z940,Z5843,Z940,Z940⟩,⟨Z2134,Z7175,Z2134,Z2134⟩,(R u58 Z3083 58),Z4624⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4895,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1189 24),Z6208,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2349,(R Z7624 u116 116),Z2349,Z2349⟩,Z3376⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z5256,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1497 u95 95),(R Z6596 u118 118),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2535 113),Z3719⟩,⟨⟨(R u79 Z657 79),(R (R Z5614 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z6973 u70 70),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R u127 Z2847 127),Z4181⟩,⟨⟨(R u24 Z977 24),Z5866,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2151,Z7218,Z2151,Z2151⟩,(R u127 Z3152 127),Z4680⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5092 u36 36) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1287,Z6272,Z1287,Z1287⟩,⟨(R u102 Z2385 102),Z7723,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3488⟩,⟨⟨Z459,Z5297,Z459,Z459⟩,⟨Z1546,Z6676,Z1546,Z1546⟩,(R u113 Z2577 113),Z3765⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z5763 u36 36) u100 100),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z2030,Z7041,Z2030,Z2030⟩,(R (R Z2910 u88 88) u116 116),Z4304⟩,⟨⟨(R (R Z1021 u88 88) u116 116),Z5968,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z2183 u122 122),(R Z7255 u118 118),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R Z3225 u118 118) u122 122),Z4728⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4758 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1051,Z5996,Z1051,Z1051⟩,⟨(R Z2188 u122 122),(R Z7275 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z199 1),(R (R Z5149 u36 36) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z6300,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R u102 Z2391 102),Z7754,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3498⟩,⟨⟨(R u76 Z489 76),Z5310,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R (R Z6704 u116 116) u118 118),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,(R u49 Z2597 49),Z3793⟩,⟨⟨(R u79 Z747 79),(R (R Z5769 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z2058 102),(R Z7065 u116 116),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u49 Z2926 49),(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4798,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1088 24),(R Z6076 u70 70),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2243,Z7378,Z2243,Z2243⟩,(R u63 Z3266 63)⟩,⟨⟨Z300,Z5183,Z300,Z300⟩,⟨(R Z1388 u95 95),(R Z6440 u116 116),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2476,Z3591⟩,⟨⟨(R u79 Z556 79),(R (R Z5380 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6843,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2673 u36 36),Z3866⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5785 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,Z7131,Z2108,Z2108⟩,(R u63 Z3024 63),(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4866 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,Z6156,Z1167,Z1167⟩,⟨Z2318,Z7573,Z2318,Z2318⟩,Z3320⟩,⟨⟨(R u24 Z365 24),Z5206,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1447,Z6544,Z1447,Z1447⟩,(R u49 Z2524 49),Z3663⟩,⟨⟨Z618,Z5415,Z618,Z618⟩,⟨Z1885,(R (R Z6914 u70 70) u116 116),Z1885,Z1885⟩,(R Z2777 u38 38),Z4042⟩,⟨⟨Z964,Z5848,Z964,Z964⟩,⟨(R u58 Z2139 58),Z7184,(R u58 Z2139 58),(R u58 Z2139 58)⟩,Z3096,Z4648⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4903,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1201 24),(R Z6223 u116 116),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2358,Z7646,Z2358,Z2358⟩,Z3415⟩,⟨⟨(R u1 Z424 1),(R (R Z5274 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1510,(R Z6620 u116 116),Z1510,Z1510⟩,Z2541,Z3735⟩,⟨⟨Z671,Z5652,Z671,Z671⟩,⟨Z1977,(R Z6996 u70 70),Z1977,Z1977⟩,Z2860,Z4208⟩,⟨⟨Z986,Z5871,Z986,Z986⟩,⟨(R u58 Z2156 58),Z7227,(R u58 Z2156 58),(R u58 Z2156 58)⟩,(R u127 Z3165 127),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4774 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1063,Z6016,Z1063,Z1063⟩,⟨Z2203,Z7283,Z2203,Z2203⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z5154 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z6320,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2401,(R Z7761 u118 118),Z2401,Z2401⟩,Z3517⟩,⟨⟨(R u76 Z500 76),Z5320,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z6748,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,(R u113 Z2633 113),Z3810⟩,⟨⟨(R u79 Z753 79),(R (R Z5773 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z2071 102),Z7101,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u113 Z2958 113),Z4352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1092 24),(R (R Z6092 u70 70) u116 116),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z7392 u116 116),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z318 15),Z5189,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,Z6476,Z1394,Z1394⟩,Z2491,Z3620⟩,⟨⟨(R u76 Z599 76),Z5400,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u102 Z1756 102),(R Z6876 u118 118),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u49 Z2712 49),Z3875⟩,⟨⟨(R Z911 u90 90),Z5818,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2115,(R Z7149 u116 116),Z2115,Z2115⟩,(R u127 Z3051 127),(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z6176,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2338,Z7583,Z2338,Z2338⟩,Z3327⟩,⟨⟨(R u24 Z373 24),Z5216,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1471,(R Z6560 u116 116),Z1471,Z1471⟩,(R u113 Z2528 113),Z3680⟩,⟨⟨(R u15 Z632 15),(R (R Z5470 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u102 Z1899 102),(R (R Z6929 u70 70) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z2814 63),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z969,Z5852,Z969,Z969⟩,⟨Z2143,Z7195,Z2143,Z2143⟩,(R (R Z3121 u116 116) u122 122),Z4661⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5068,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u26 Z1236 26),Z6244,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2367,Z7662,Z2367,Z2367⟩,Z3452⟩,⟨⟨(R u65 Z441 65),Z5286,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1528 96),Z6640,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u49 Z2545 49),Z3756⟩,⟨⟨Z695,Z5691,Z695,Z695⟩,⟨Z2001,(R Z7017 u70 70),Z2001,Z2001⟩,Z2871,Z4240⟩,⟨⟨Z990,Z5890,Z990,Z990⟩,⟨Z2167,(R Z7236 u118 118),Z2167,Z2167⟩,(R u58 Z3183 58),Z4713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z6036 u70 70),Z1076,Z1076⟩,⟨Z2214,(R (R Z7290 u116 116) u118 118),Z2214,Z2214⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z244 u70 70),Z5170,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u58 (R u26 Z1308 26) 58),Z6336,(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7788 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3525⟩,⟨⟨(R u15 Z525 15),(R (R Z5342 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6766,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2645 u116 116),Z3816⟩,⟨⟨(R u15 Z762 15),(R (R Z5777 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2084,Z7108,Z2084,Z2084⟩,(R u58 (R u26 Z2975 26) 58),Z4444⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4839 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,Z6112,Z1096,Z1096⟩,⟨(R u76 Z2278 76),Z7429,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z334 79),Z5195,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 Z1425 96),Z6496,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R Z2504 u80 80),Z3637⟩,⟨⟨(R u76 Z606 76),Z5405,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1788 u36 36),(R Z6901 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2744 113),Z3881⟩,⟨⟨(R Z915 u90 90),Z5833,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2130,(R Z7164 u116 116),Z2130,Z2130⟩,Z3071,(R (R Z4581 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4889,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1185 24),Z6196,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2345,Z7592,Z2345,Z2345⟩,Z3359⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z5237 u36 36) u100 100),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1482,Z6584,Z1482,Z1482⟩,(R u113 Z2532 113),Z3701⟩,⟨⟨(R u79 Z647 79),Z5504,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1952 102),(R Z6959 u70 70),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u127 Z2837 127),Z4172⟩,⟨⟨Z974,Z5859,Z974,Z974⟩,⟨Z2147,(R Z7200 u118 118),Z2147,Z2147⟩,(R u63 Z3128 63),Z4668⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5084,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1283 u90 90),Z6260,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2379 102),Z7692,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3463⟩,⟨⟨(R u65 Z450 65),Z5294,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1540 96),Z6660,(R u96 Z1540 96),(R u96 Z1540 96)⟩,(R u58 (R u49 Z2549 49) 58),Z3762⟩,⟨⟨Z716,Z5705,Z716,Z716⟩,⟨Z2027,(R (R (R Z7034 u70 70) u116 116) u118 118),Z2027,Z2027⟩,(R (R Z2906 u116 116) u118 118),(R (R Z4274 u36 36) u100 100)⟩,⟨⟨Z1010,(R Z5956 u70 70),Z1010,Z1010⟩,⟨Z2175,Z7251,Z2175,Z2175⟩,Z3201,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R Z6060 u70 70),Z1082,Z1082⟩,⟨Z2238,(R Z7340 u116 116),Z2238,Z2238⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z270 u38 38),Z5177,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1366,Z6412,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7824 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5375 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6815 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2668 u36 36),Z3847⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5781 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2102,(R Z7116 u118 118),Z2102,Z2102⟩,(R u58 (R u26 Z2981 26) 58),Z4492⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4861 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z6140,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨(R Z2289 u100 100),(R Z7481 u118 118),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u79 Z346 79),Z5201,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 (R u76 Z1437 76) 96),(R Z6524 u116 116),(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,(R u49 Z2514 49),Z3644⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5411,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1814 u100 100),(R Z6908 u70 70),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2764,Z3886⟩,⟨⟨Z941,Z5844,Z941,Z941⟩,⟨Z2135,Z7176,Z2135,Z2135⟩,(R u58 Z3085 58),Z4628⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4896,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1192 24),Z6212,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2351,(R Z7627 u116 116),Z2351,Z2351⟩,Z3378⟩,⟨⟨Z406,(R (R Z5269 u36 36) u100 100),Z406,Z406⟩,⟨(R Z1499 u95 95),Z6604,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2536 113),Z3722⟩,⟨⟨(R u79 Z658 79),(R (R Z5616 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z6976 u70 70),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,(R u127 Z2850 127),Z4183⟩,⟨⟨Z980,Z5867,Z980,Z980⟩,⟨(R u58 Z2152 58),Z7220,(R u58 Z2152 58),(R u58 Z2152 58)⟩,(R u127 Z3153 127),Z4681⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5100,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u26 Z1290 26),Z6276,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2386,(R Z7725 u118 118),Z2386,Z2386⟩,Z3489⟩,⟨⟨(R u26 Z465 26),Z5299,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1551 u90 90),(R Z6680 u116 116),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R (R (R Z2593 u116 116) u118 118) u122 122),Z3767⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R (R Z5764 u36 36) u100 100),(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z2038,Z7042,Z2038,Z2038⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),Z4306⟩,⟨⟨(R (R Z1022 u88 88) u116 116),Z5972,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2184,Z7257,Z2184,Z2184⟩,(R Z3226 u122 122),Z4731⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19711 ok19711)
