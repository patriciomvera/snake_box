import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s40003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 111063023042616) (lf 57349)) (node (lf 121508719730829) (lf 1135014320159031342) (lf 121508719730829) (lf 121508719730829)) (node (lf 112713432342661) (lf 85769960390684) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1004400582834143244) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3162443) (lf 8117414167024857743410) (lf 110511187370119)) (node (lf 1400875) (lf 918817891967762448) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 963870381587218472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 122609103208522) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570207763) (lf 3408255) (lf 1098986069003436100) (lf 5570207763)) (node (lf 103916265447603) (lf 963880277192015888) (lf 103916265447603) (lf 103916265447603)) (node (lf 630857) (lf 1080976068271767596) (lf 630857) (lf 630857)) (node (lf 13724936101522781798452) (lf 1044909887320686600) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48929945346057) (lf 878304192388087836) (lf 48929945346057) (lf 48929945346057)) (node (lf 138001394393267) (lf 7527082313574408159256) (lf 138001394393267) (lf 138001394393267)) (node (lf 12691900403601495359512) (lf 963870383869182006) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 139105067245757) (lf 103364025614356) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1204363) (lf 3408159) (lf 108864805060676) (lf 1204363)) (node (lf 1826977) (lf 918841538581725238) (lf 1826977) (lf 1826977)) (node (lf 113812943986823) (lf 7600959364060951412764) (lf 113812943986823) (lf 113812943986823)) (node (lf 134155989721284) (lf 1099000914557960212) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 9597722763) (lf 3359067) (lf 891813888537444408) (lf 9597722763)) (node (lf 59927477723149) (lf 1080949679992307728) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 927853678659469352) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 76974940848136) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944596496403) (lf 112163272884240) (lf 1099005860212736104) (lf 15944596496403)) (node (lf 1499191) (lf 1080981565829988368) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 7527082325669036064814) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 115458116829196) (lf 16577880279) (lf 16577880279))) (node (node (lf 6789122479188201341064) (lf 100066497314856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723570860085) (lf 7527172385566955733016) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675210) (lf 9298077857433082495048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007679) (lf 846758099712180244) (lf 1007679) (lf 1007679)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 120959835799626) (lf 10000375941)) (node (lf 1319065) (lf 927851487487967304) (lf 1319065) (lf 1319065)) (node (lf 5973286983) (lf 8855419025868775440412) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266164902) (lf 16376389748) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 3260771) (lf 9002893916859104002108) (lf 42334217805837)) (node (lf 131403384971407) (lf 98959536521232) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315496973) (lf 900815587817930796) (lf 7315496973) (lf 7315496973)) (node (lf 7584211049) (lf 103363220307976) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339658901) (lf 107212584615960) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418967) (lf 702645112806801432) (lf 135801968418967) (lf 135801968418967)) (node (lf 120960373522580) (lf 7527172400960118521908) (lf 120960373522580) (lf 120960373522580)) (node (lf 113643749955258445950812216) (lf 8560117989505461846028) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111123) (lf 107214061027372) (lf 14698111123) (lf 14698111123)) (node (lf 16980091037) (lf 927825094175735832) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 7896134317226884448332) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 115459861659686) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 16375513196) (lf 11208417415)) (node (lf 100617059360903) (lf 113262784872526) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 138546786959400) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 1004413779926663224) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5301723147) (lf 3252619) (lf 8560280145480326545468) (lf 5301723147)) (node (lf 8929061901273753084066) (lf 837768490630152208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5302214727) (lf 1080963973643681836) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 7748434226463977652232) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838659591) (lf 83570937061400) (lf 5838659591) (lf 5838659591)) (node (lf 66524279119897) (lf 819738698689380376) (lf 66524279119897) (lf 66524279119897)) (node (lf 118211661586583) (lf 963869284357554228) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 909804096448970764) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 10939727916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 918820090991149084) (lf 565315) (lf 565315)) (node (lf 876645) (lf 9298239990318203011150) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 11409391658) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 127555697705016) (lf 155655)) (node (lf 8117414157133615939724) (lf 878304193998700596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13758931077) (lf 7527082315773431414812) (lf 13758931077) (lf 13758931077)) (node (lf 1990819) (lf 990868890009985036) (lf 1990819) (lf 1990819))) (node (node (lf 109960357789828) (lf 3162451) (lf 990889780731117618) (lf 109960357789828)) (node (lf 102816082649227) (lf 1080947480969019408) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813212455051) (lf 900822184887795752) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930605) (lf 122609640079442) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82814444134824463330082835) (lf 107214597963811) (lf 1044943972181147718) (lf 82814444134824463330082835)) (node (lf 134702859460787) (lf 1135017065582231568) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583932433) (lf 113257751363628) (lf 7583932433) (lf 7583932433)) (node (lf 16443662517) (lf 1098953083654602760) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846101) (lf 927848736091652124) (lf 48932092846101) (lf 48932092846101)) (node (lf 102816351084699) (lf 8855247886883911794712) (lf 102816351084699) (lf 102816351084699)) (node (lf 50033349713947) (lf 8855337977568157040698) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224522429) (lf 115458653700116) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597587) (lf 3162407) (lf 120959433146436) (lf 1597587)) (node (lf 1237135) (lf 100066497855542) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 900805695434719260) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927751) (lf 12348547128) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3539291) (lf 909828287046959160) (lf 11476787339)) (node (lf 61026049810447) (lf 98959536488464) (lf 61026049810447) (lf 61026049810447)) (node (lf 5167996941) (lf 1080977167783411752) (lf 5167996941) (lf 5167996941)) (node (lf 7449731119) (lf 7231754255613330292744) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182728842672787832836) (lf 131952334995472) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855654) (lf 131949449314320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929206034056095482002) (lf 7896107279136445759534) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 9396125708) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635278472) (lf 112163272884264) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661785629) (lf 8855337958876459368472) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956382669815962) (lf 927851482454802504) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 909808495837659156) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1105927) (lf 3227955) (lf 14093582418) (lf 1105927)) (node (lf 1368227) (lf 1080973869248479299) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 1134992876326813724) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738601) (lf 122606687289382) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112710479093899) (lf 3211625) (lf 8560181066288524214332) (lf 112710479093899)) (node (lf 1466419) (lf 112155286667280) (lf 1466419) (lf 1466419)) (node (lf 59929625468941) (lf 95665565057068) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952553) (lf 115457848393736) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147957909) (lf 878300893584719896) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675685277846) (lf 810731499300388888) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 134155184144532) (lf 900818889574252596) (lf 134155184144532) (lf 134155184144532)) (node (lf 2056315) (lf 8117414146134136815628) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 107214597963820) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 9298122867041077215256) (lf 516151) (lf 516151)) (node (lf 16980353229) (lf 9298086866831360507980) (lf 16980353229) (lf 16980353229)) (node (lf 17249050865) (lf 11140956198) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3547567) (lf 909818391442309158) (lf 1122313)) (node (lf 819750800901554310) (lf 1135024766928781398) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127556839325892) (lf 837768490630152232) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449976939) (lf 1004411581171810364) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706443) (lf 3506553) (lf 891820484265033796) (lf 13892706443)) (node (lf 1482805) (lf 963869282075574288) (lf 1482805) (lf 1482805)) (node (lf 131405532717255) (lf 1080966172666970156) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 7748479262460251439112) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268893319) (lf 1134996726496591896) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974297) (lf 927825091356885016) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 9298239976024551850036) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 945832894810177548) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 810743601377476654) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 85769960357916) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 9298239994716249522262) (lf 942187) (lf 942187)) (node (lf 3522827) (lf 107764085456946) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1138821) (lf 3326235) (lf 108864268189756) (lf 1138821)) (node (lf 221207) (lf 981883680853491747) (lf 221207) (lf 221207)) (node (lf 47834058006599) (lf 7527091322972686172188) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 1004393986301149204) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3293523) (lf 846777892263657528) (lf 1138699)) (node (lf 837765199679471754) (lf 85764859985936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129207314800843) (lf 1135009369000722472) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630988) (lf 1099000918718709842) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161191059) (lf 10939105296) (lf 111057922883658) (lf 14161191059)) (node (lf 134702591025301) (lf 1080976068271767568) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716463577138528272) (lf 1135024762163740716) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16443547829) (lf 91268860657676) (lf 16443547829) (lf 16443547829))) (node (node (lf 84628054252200188107210760) (lf 1134996726765027356) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846779546229620890) (lf 7600878297068635340824) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 138003542139091) (lf 8855401027962940342330) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 9932996628) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 111063962566726) (lf 1409359877)) (node (lf 2214830105) (lf 918841538850160698) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 8043699236229295472668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 14966898758) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3375457) (lf 990893080339775544) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 112155286634512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625469003) (lf 1135024762163740712) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194287) (lf 81372987424776) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931263069331460) (lf 138551552344080) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107957927) (lf 702645107706527768) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443400389) (lf 1135002771931463726) (lf 16443400389) (lf 16443400389)) (node (lf 70926621122649) (lf 6936723446222775697420) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 6107144219) (lf 119859854393384) (lf 6107144219) (lf 6107144219)) (node (lf 12685107381) (lf 7896125281440327368728) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 963880279473832008) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 9003056024455457079316) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 15570108504) (lf 4764917767)) (node (lf 30239724216359) (lf 927853686511222860) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899512329) (lf 102258474057768) (lf 4899512329) (lf 4899512329)) (node (lf 66527500509225) (lf 1004418177033715754) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112159649513604) (lf 3244397) (lf 909830484728037436) (lf 112159649513604)) (node (lf 102816619602099) (lf 131948911886352) (lf 102816619602099) (lf 102816619602099)) (node (lf 121509793800333) (lf 927840484519739436) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255348851) (lf 9127690248) (lf 8255348851) (lf 8255348851))) (node (node (lf 12147925125) (lf 878304192119652376) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813353) (lf 918817891967893528) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106587159) (lf 8043699249423435006004) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255332443) (lf 882782498684698636) (lf 8255332443) (lf 8255332443))) (node (node (lf 18143888187405) (lf 112163272884268) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248526521) (lf 1080947481506611224) (lf 17248526521) (lf 17248526521)) (node (lf 1135028616763637916) (lf 981896877006602316) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3187075) (lf 103365502009386) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 7305739408983605051434) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 702645106632753168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556839325832) (lf 963869282075574312) (lf 127556839325832) (lf 127556839325832)) (node (lf 8255266891) (lf 1004423676336767044) (lf 8255266891) (lf 8255266891))) (node (node (lf 927837190347636870) (lf 3375485) (lf 909834882774548548) (lf 927837190347636870)) (node (lf 33538661834773) (lf 1135006070465789968) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071978770998050958) (lf 963880277192015916) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 9002857859474782650376) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 89620667007004) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1134990677302935576) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 7527172402059630149686) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366077) (lf 1098955282677694476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521223348365) (lf 918841538044854318) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 819740897712635932) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1135039055815180400) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 11946098738) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 120958896275516) (lf 1138823)) (node (lf 10551816850932691550222) (lf 107214464286772) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 98531217785703672605851654) (lf 7379535384781250838556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1004418175557320724) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3424599) (lf 8117450199120411656248) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 900805692213133328) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 981894675969933352) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824868412175078228012) (lf 134155384815704) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14161240211) (lf 107214463729680) (lf 1098993765584666706) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 981897974504865808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12470512451469747699730) (lf 131949449314348) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 103363488743436) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954912905) (lf 4496654376) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126002723126591642) (lf 7527109335172172431384) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138003542139035) (lf 7600977402648716738632) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056887) (lf 801722103438393364) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630683653) (lf 3375405) (lf 13288439878) (lf 4630683653)) (node (lf 270361) (lf 102265521111098) (lf 270361) (lf 270361)) (node (lf 4899528773) (lf 8855364982673246896156) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 14967079004) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3490145) (lf 7305793462074738245692) (lf 15944059559941)) (node (lf 16040452267) (lf 131948911853584) (lf 16040452267) (lf 16040452267)) (node (lf 7315497029) (lf 131949449314344) (lf 7315497029) (lf 7315497029)) (node (lf 16040911023) (lf 91268592222216) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339626131) (lf 107212584583192) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 7600761203478323494936) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832672917) (lf 7379535397975390371892) (lf 14832672917) (lf 14832672917)) (node (lf 70926621024345) (lf 7231952416195958210572) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537361547) (lf 13087211560) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021045) (lf 9298077831044803428376) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369885) (lf 9298140907827865796680) (lf 8389369885) (lf 8389369885)) (node (lf 1958111) (lf 103365233573926) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3326265) (lf 14764834908) (lf 11208302727)) (node (lf 56628540203047) (lf 1135019269370642508) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 117653515894824) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 1004413779524010034) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3482023) (lf 990895278289256508) (lf 1171471)) (node (lf 133603213615283) (lf 918829986595848208) (lf 133603213615283) (lf 133603213615283)) (node (lf 120960038027404) (lf 1135006070465789996) (lf 120960038027404) (lf 120960038027404)) (node (lf 8255332403) (lf 8560036922513145774088) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677910023) (lf 927848735823216664) (lf 1677910023) (lf 1677910023)) (node (lf 66524279136297) (lf 1080947480969150488) (lf 66524279136297) (lf 66524279136297)) (node (lf 12618104419557713788950) (lf 8855364995867386429492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599003) (lf 9002893890470824935436) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 119857706909740) (lf 51131384569869) (lf 51131384569869)) (node (lf 2105529) (lf 810733698323644444) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 8855401038958056620110) (lf 761945) (lf 761945)) (node (lf 3293443) (lf 115460130095146) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 990885382684606506) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 810731499300257808) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979623499) (lf 837769590141796392) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846250187) (lf 122608834773062) (lf 16846250187) (lf 16846250187))) (node (node (lf 1204243) (lf 3506557) (lf 1044942872669519940) (lf 1204243)) (node (lf 64325524332597) (lf 927843783054671888) (lf 64325524332597) (lf 64325524332597)) (node (lf 647241) (lf 1135017065582231596) (lf 647241) (lf 647241)) (node (lf 68727597867061) (lf 882780301003620360) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7896026202252887867526) (lf 878300893853155356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 8855220865286147522584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 7600977392753112088630) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 91269397528596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 1080959579020197934) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940559313576148996) (lf 927827290380140572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925351) (lf 1004410478170505224) (lf 1925351) (lf 1925351)) (node (lf 3391763) (lf 134152364916786) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 115461069619256) (lf 90117)) (node (lf 6936696433977169445004) (lf 819754099167117364) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15369576645) (lf 1134992876326191132) (lf 15369576645) (lf 15369576645)) (node (lf 1925315) (lf 1004411577950584844) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3195211) (lf 9002857882564526833714) (lf 110511187370117)) (node (lf 32438747504683) (lf 927825091356721168) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233316286277107722) (lf 1080963973643681832) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792478765) (lf 1004423676739420234) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5570224147) (lf 3441023) (lf 909835983628353606) (lf 5570224147)) (node (lf 101716973740181) (lf 981894675969933328) (lf 101716973740181) (lf 101716973740181)) (node (lf 5167980561) (lf 112158239719468) (lf 5167980561) (lf 5167980561)) (node (lf 13724936103172250566708) (lf 74774039166984) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 48930482233365) (lf 918820090991108124) (lf 48930482233365) (lf 48930482233365)) (node (lf 103916399583387) (lf 7600869289869380583448) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 1080963974181027894) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 107762072190996) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335435) (lf 3440927) (lf 111063828348996) (lf 1335435)) (node (lf 1269911) (lf 963877534855512118) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 7896107269240841109532) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 14966636582) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 3391835) (lf 909828285704781880) (lf 10403029131)) (node (lf 1351112876580225036) (lf 85769960259600) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5167996997) (lf 1080976068271767592) (lf 5167996997) (lf 5167996997)) (node (lf 7584211023) (lf 6124949611188743929864) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944596496389) (lf 113260637044752) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772796967) (lf 117655797940240) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309248211) (lf 810743598491795502) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 9395961868) (lf 16577880247) (lf 16577880247))) (node (node (lf 720660063086346376) (lf 107214597963816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064438813) (lf 7600959361861928157208) (lf 33539064438813) (lf 33539064438813)) (node (lf 8191345281055680184474) (lf 7896134315027861192776) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 8117414150532183326740) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 127556905664586) (lf 13221601413)) (node (lf 319523) (lf 963880277192015907) (lf 319523) (lf 319523)) (node (lf 7047028807) (lf 9298140883638609985564) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1004396186532397094) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 3309923) (lf 7453376421863937851452) (lf 81000833945388945089052676)) (node (lf 1071952929991475342) (lf 100059182366736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59929625468997) (lf 918829986595848236) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194665) (lf 107761266884616) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537345173) (lf 783715955561054232) (lf 10537345173) (lf 10537345173)) (node (lf 135801968320663) (lf 9297861658262689251352) (lf 135801968320663) (lf 135801968320663)) (node (lf 134155184259220) (lf 7600959377255090946100) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643491687329514818043960) (lf 828739304498331660) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627467) (lf 98966985670700) (lf 12550627467) (lf 12550627467)) (node (lf 139100905971869) (lf 9298086838244058185752) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053766861) (lf 8043708269816829296716) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056893) (lf 11140792358) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 7748434242956652068902) (lf 13355901063)) (node (lf 127005875364007) (lf 1135020368882270286) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 819750793317302312) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957033582792) (lf 1004418177973239864) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5301723143) (lf 3375481) (lf 990895279363031100) (lf 5301723143)) (node (lf 8929043885775664726162) (lf 900818886352863248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449731143) (lf 100063611633708) (lf 7449731143) (lf 7449731143)) (node (lf 16443662515) (lf 7231952413996934955016) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 89620399194136) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 837753097467297816) (lf 66524279021593) (lf 66524279021593)) (node (lf 135804116164759) (lf 8855419039062914973748) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250171) (lf 8117477196528920117260) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 13087211564) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 963856087935942684) (lf 581699) (lf 581699)) (node (lf 942181) (lf 1135020364117508174) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 134151828045866) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 12348915768) (lf 155659)) (node (lf 8117414155484147122316) (lf 927848737702264884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369543813) (lf 8855247889082935050268) (lf 15369543813) (lf 15369543813)) (node (lf 8929278100447367282850) (lf 122604942622732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803497552822404) (lf 3195219) (lf 846777890921480248) (lf 900803497552822404)) (node (lf 129205167055019) (lf 83570936971280) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 918836583665713192) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 1004423677276291154) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 107212584452112) (lf 108858899628102) (lf 10134659219)) (node (lf 134702322573461) (lf 927853678659469328) (lf 134702322573461) (lf 134702322573461)) (node (lf 925769) (lf 1135020364117164076) (lf 925769) (lf 925769)) (node (lf 16980549861) (lf 81373255860236) (lf 16980549861) (lf 16980549861))) (node (node (lf 48932092846089) (lf 963877533110681628) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001260109995) (lf 810731503863889944) (lf 138001260109995) (lf 138001260109995)) (node (lf 12765696388745191374874) (lf 900822188109135930) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104664395965) (lf 9932832788) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 127556503011396) (lf 7158066364012550996100)) (node (lf 1826967) (lf 107214598504502) (lf 1826967) (lf 1826967)) (node (lf 127007486173319) (lf 9298059818845317169180) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 14966784056) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3244381) (lf 9002920936257845018680) (lf 13624270987)) (node (lf 61026049777679) (lf 100059182333968) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458688581) (lf 113257751363624) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194347) (lf 630578720528236552) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182836931263069331474) (lf 131954482479120) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123407855638) (lf 1135039055815114768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832787653) (lf 8855337970971087274030) (lf 14832787653) (lf 14832787653)) (node (lf 1112522164304265398) (lf 134149814779916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 828750302635262088) (lf 117658683621416) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570810925) (lf 900803496411463704) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 9298086864632337252424) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 990873288056700948) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 14093746258) (lf 2617319431)) (node (lf 1400995) (lf 1080973874818842696) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 95660598984744) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 122606687453222) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093893) (lf 3260777) (lf 891816087560699964) (lf 112710479093893)) (node (lf 32439284441139) (lf 113254932512784) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793849541) (lf 819754091852234796) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753663541480) (lf 9127526408) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339626117) (lf 819744752580083736) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986675685179542) (lf 819738698689347608) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1761367) (lf 9298059832039456702516) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 846753703007846412) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 102265520603180) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 8855419023669752184856) (lf 516143) (lf 516143)) (node (lf 14832738461) (lf 8043744298613848326220) (lf 14832738461) (lf 14832738461)) (node (lf 2105597) (lf 134151559610406) (lf 2105597) (lf 2105597)))) (node (node (node (lf 22541129293829) (lf 3178821) (lf 990883183661350950) (lf 22541129293829)) (node (lf 1035927981531652258) (lf 119859854639194) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 110514207752328) (lf 900818886352863272) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315742795) (lf 1004413780731969604) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222791) (lf 3539321) (lf 8560181070686570725444) (lf 11745222791)) (node (lf 33538930286643) (lf 981883680853491728) (lf 33538930286643) (lf 33538930286643)) (node (lf 113813078204559) (lf 102262634922028) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 846751502642413576) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 1135014318682636312) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 963853888912719896) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 1135006070466347060) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084845) (lf 990868890010189836) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186381) (lf 878300895061114926) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 1134992876326158364) (lf 1630403) (lf 1630403)) (node (lf 876579) (lf 1135024762164019286) (lf 876579) (lf 876579)) (node (lf 3178765) (lf 108863597101106) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 111063291478076) (lf 1204357)) (node (lf 221199) (lf 981883685752750132) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 8855256896282189807644) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 1004410478975811604) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3342675) (lf 9002857885863061717048) (lf 1006739467)) (node (lf 1053944579064422562) (lf 783712100156669968) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129206509461643) (lf 918844280247222312) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630630956) (lf 122610311200856) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013723795) (lf 13086588944) (lf 990902975944425546) (lf 12013723795)) (node (lf 134702859460757) (lf 112158239719440) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 1080983764853276716) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 93467883945996) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84122774184073) (lf 1135014318951071772) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126003273486450858) (lf 8855256894083166552088) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 121510733439131) (lf 963872582892437562) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606779068) (lf 134150351650836) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4630585349) (lf 3522857) (lf 115462009143366) (lf 4630585349)) (node (lf 2214830097) (lf 963872585778118714) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 8855355975473992138780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 14966931530) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 9003002001051137835064) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 113254932480016) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132458688525) (lf 1080983764853276712) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 6936642379230459625480) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321931657363) (lf 734172511369134104) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957911) (lf 6420169582758764707864) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161584277) (lf 7379517383576880857140) (lf 14161584277) (lf 14161584277)) (node (lf 66528306077785) (lf 8560036924712169029644) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107389979) (lf 131948911853603) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 8043699234030272217112) (lf 12685107357) (lf 12685107357)) (node (lf 68725718605853) (lf 9298122893429356281928) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 93469628776486) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 884824) (lf 4765048839)) (node (lf 56628003282983) (lf 963882483530252364) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333745221) (lf 109955994976296) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820872) (lf 122606955724842) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112160656171146) (lf 3260781) (lf 9002920938456868274236) (lf 112160656171146)) (node (lf 100617462112403) (lf 8053424144) (lf 100617462112403) (lf 100617462112403)) (node (lf 120960038027460) (lf 963869282075574316) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679251) (lf 134149546344456) (lf 7852679251) (lf 7852679251))) (node (node (lf 6641530511650192507012) (lf 900809545872900120) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 927825091356852248) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106488855) (lf 8855355988668131672116) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 8117450174931155845132) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 113262784528428) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548449) (lf 9298239960631389061144) (lf 1548449) (lf 1548449)) (node (lf 1827035) (lf 9298140910026889052236) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 107763548586026) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 9002839863767970807850) (lf 40134926016521)) (node (lf 31338833174537) (lf 83565568262160) (lf 31338833174537) (lf 31338833174537)) (node (lf 127556839309448) (lf 1080962874132037672) (lf 127556839309448) (lf 127556839309448)) (node (lf 7181262891) (lf 122608700719172) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973577) (lf 3391869) (lf 909834884116725828) (lf 1140973577)) (node (lf 64325524299827) (lf 918834384642424848) (lf 64325524299827) (lf 64325524299827)) (node (lf 1071978770998018190) (lf 981894675969933356) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867123) (lf 7305793433487435923464) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159239) (lf 107212853051420) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 7527055291976643887128) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901719) (lf 7896107283534492270646) (lf 8120901719) (lf 8120901719)) (node (lf 68727329235005) (lf 990868891083964428) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638229) (lf 963865988708352046) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940561512800755778) (lf 837755296490553372) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990885) (lf 1826879) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 120958225186866) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 127555966140476) (lf 1204359)) (node (lf 1319067) (lf 1135006073083625524) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 8855274910680699322396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 122605479329812) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033287691) (lf 3490135) (lf 8560172056890246201400) (lf 5033287691)) (node (lf 33538124898317) (lf 918820090991050768) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 1080973869248479272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623227781164) (lf 122610311331932) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14161436819) (lf 100066497314832) (lf 120953527566424) (lf 14161436819)) (node (lf 1098979476296319124) (lf 1080977167783411728) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12470512453668770955282) (lf 1135039055815114796) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896983) (lf 107761535320076) (lf 7986896983) (lf 7986896983))) (node (node (lf 101715631349909) (lf 95668450738216) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548349) (lf 7600896311467144855576) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 7896125307828606435400) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 6936804515414115024916) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 134153707094086) (lf 9463472261)) (node (lf 270353) (lf 107214866939962) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 927827293198991388) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 15571083368) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3514795) (lf 7748515319844572790844) (lf 24740957921293)) (node (lf 11745419407) (lf 8053391376) (lf 11745419407) (lf 11745419407)) (node (lf 5167947789) (lf 1135039055815114792) (lf 5167947789) (lf 5167947789)) (node (lf 16040714415) (lf 93467615510536) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537312403) (lf 83565836787736) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 7895909108658213191704) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482261) (lf 7527109350565335220276) (lf 16443482261) (lf 16443482261)) (node (lf 66527500640313) (lf 7453313345080875483148) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550643867) (lf 138549404860456) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 7896134288639582126104) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492372788972978204) (lf 1080973869785677896) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1153058960071049438) (lf 107763280150566) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 134155183489116) (lf 13355786375)) (node (lf 56628540137479) (lf 963883583041880142) (lf 56628540137479) (lf 56628540137479)) (node (lf 5973286921) (lf 119852807585832) (lf 5973286921) (lf 5973286921)) (node (lf 132506789388489) (lf 1004418177570586674) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973579) (lf 3178869) (lf 1044938474623008828) (lf 1140973579)) (node (lf 133602810945683) (lf 927837185984806928) (lf 133602810945683) (lf 133602810945683)) (node (lf 990904631520952460) (lf 900819985864507436) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 6789167505832317108232) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691192343) (lf 963859940656201752) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 83570937102360) (lf 66524279136281) (lf 66524279136281)) (node (lf 12618104419557713690646) (lf 927840487338524724) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980598971) (lf 7453376395475658784780) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 119859854393388) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105505) (lf 819740897712603164) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 963883578008715342) (lf 1056857) (lf 1056857)) (node (lf 3326211) (lf 11409227818) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760605869319544422404) (lf 3227975) (lf 6936804531906789441586) (lf 79791760605869319544422404)) (node (lf 1333122668064743462) (lf 819738698689216528) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 58829979639883) (lf 900819985864507432) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 122608834936902) (lf 16846250155) (lf 16846250155))) (node (node (lf 1543675923) (lf 3539325) (lf 107759388000324) (lf 1543675923)) (node (lf 64325255864341) (lf 1135009369000722448) (lf 64325255864341) (lf 64325255864341)) (node (lf 925775) (lf 927853678659469356) (lf 925775) (lf 925775)) (node (lf 13724936103172250681444) (lf 9002893888271801679880) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1253401) (lf 819744752848519196) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 783709906099617816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 918834387595395126) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672121417788) (lf 93468420816916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386137229) (lf 95668451344430) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940561512599404548) (lf 963856087935975452) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 1004418174752014344) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 103366441533496) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 12348751928) (lf 155653)) (node (lf 8117288054694580748428) (lf 878301994975412276) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490495621) (lf 7527055294175667142684) (lf 13490495621) (lf 13490495621)) (node (lf 1925283) (lf 1004418175020449804) (lf 1925283) (lf 1925283))) (node (node (lf 83572078723204) (lf 3244363) (lf 9002902918560800620594) (lf 83572078723204)) (node (lf 90068884478223274941366282) (lf 963853888912556048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 100063611633704) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722662957) (lf 122609103372362) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5570256915) (lf 3506559) (lf 945864780647383110) (lf 5570256915)) (node (lf 134702591025331) (lf 1080973869248479248) (lf 134702591025331) (lf 134702591025331)) (node (lf 925773) (lf 1135019264605519916) (lf 925773) (lf 925773)) (node (lf 16980549875) (lf 1098953083654438920) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759285257) (lf 918820090991370268) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393259) (lf 7896017195049270280216) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398278219) (lf 1135007169977974838) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719069) (lf 108861583835156) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3490079) (lf 115461874925636) (lf 1597579)) (node (lf 1269903) (lf 981884785264377910) (lf 1269903) (lf 1269903)) (node (lf 118210990497927) (lf 8043681221830785957916) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 14966669354) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3440987) (lf 8117477220718175928376) (lf 11476770955)) (node (lf 1433647) (lf 1134992876326060048) (lf 1433647) (lf 1433647)) (node (lf 6241755211) (lf 112158239719464) (lf 6241755211) (lf 6241755211)) (node (lf 7449960495) (lf 6789032397843495747592) (lf 7449960495) (lf 7449960495))) (node (node (lf 29139004497941) (lf 113262784528400) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 1135024762163740688) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 7379517380278345973806) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 120955675049996) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302635278484) (lf 102265520603176) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860077) (lf 7896107267041817853976) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675162) (lf 8043708267617806041160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889000144529899582) (lf 846758101054357524) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 13556875338) (lf 13221666949)) (node (lf 352291) (lf 963880284506996808) (lf 352291) (lf 352291)) (node (lf 4899528713) (lf 1080949680529866780) (lf 4899528713) (lf 4899528713)) (node (lf 62129454243881) (lf 1004413778718703654) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000834017446539126980612) (lf 3506535) (lf 7748524327043827548220) (lf 81000834017446539126980612)) (node (lf 1974447) (lf 102258474057744) (lf 1974447) (lf 1974447)) (node (lf 51132458639373) (lf 927837185984806956) (lf 51132458639373) (lf 51132458639373)) (node (lf 8657969257) (lf 108860778528776) (lf 8657969257) (lf 8657969257))) (node (node (lf 99516071190661) (lf 878297595049787416) (lf 99516071190661) (lf 99516071190661)) (node (lf 828762948696850582) (lf 83565836828696) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 134154513055892) (lf 7896107282434980642868) (lf 134154513055892) (lf 134154513055892)) (node (lf 113643749955258445145505848) (lf 9002839847275296391180) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111115) (lf 107214463729708) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429913244) (lf 8855401009271242670104) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 121510733389981) (lf 8855365009061525962828) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056889) (lf 120957419880486) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 9002839861568947552294) (lf 13356032135)) (node (lf 127005338427527) (lf 981902379597906006) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595147913) (lf 95665565057064) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033566408) (lf 122607895412792) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5301985295) (lf 3424633) (lf 9003056046445689634876) (lf 5301985295)) (node (lf 8929061900174174208146) (lf 918833285130780688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 61028197556295) (lf 900822184887795756) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 828737104132898824) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 83570937323544) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 900803493190008856) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 981883682867068980) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 909804097791148044) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 138549404860460) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 981870486713860124) (lf 614467) (lf 614467)) (node (lf 876647) (lf 981902374564741206) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 101167015591986) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 134152767569976) (lf 77978150488493595035746308)) (node (lf 8117414157133615890572) (lf 963869287243235380) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412634141899923931268) (lf 810733702887145500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1099000914021089292) (lf 1876069) (lf 1876069))) (node (node (lf 109961364447366) (lf 3227987) (lf 8117414170323392626744) (lf 109961364447366)) (node (lf 129204361715851) (lf 1134990677302771728) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410282221707) (lf 1080966172666970152) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792429613) (lf 122609640243282) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10403094675) (lf 89620666875920) (lf 945866979670638666) (lf 10403094675)) (node (lf 103916265447573) (lf 963882476215304208) (lf 103916265447573) (lf 103916265447573)) (node (lf 598033) (lf 1080981565829988396) (lf 598033) (lf 598033)) (node (lf 139104664461493) (lf 666609716570521612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84626873552489231146975240) (lf 981891931620196380) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109979) (lf 6863008534118911098904) (lf 138001260109979) (lf 138001260109979)) (node (lf 12765696388745191309338) (lf 9298059835337991585850) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609606975708) (lf 120956211920916) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1089541) (lf 3375401) (lf 13154222148) (lf 1089541)) (node (lf 999887088542466190) (lf 1135007172595253302) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8486466157489772093634) (lf 7600977378459460927516) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108203214782563847118569510) (lf 14966816828) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11476885643) (lf 3293533) (lf 1044936275599753272) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 102258474024976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551710789) (lf 1080981565829988392) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 8117197971152999383048) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836929063844724740) (lf 13087211536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407757334) (lf 138546787581968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443482323) (lf 7600977388355065577518) (lf 16443482323) (lf 16443482323)) (node (lf 66528440393817) (lf 6272640659568023879692) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1269787) (lf 117660831105064) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 9298059816646293913624) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241869901) (lf 8043744296414825070664) (lf 6241869901) (lf 6241869901)) (node (lf 2105567) (lf 81371108933652) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764803079) (lf 3326259) (lf 134154512400466) (lf 4764803079)) (node (lf 1466531) (lf 109962102505544) (lf 1466531) (lf 1466531)) (node (lf 5973286981) (lf 98959536521256) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642281) (lf 1099000915765919782) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85771370446980) (lf 3309929) (lf 9002902924058358759484) (lf 85771370446980)) (node (lf 92487031301390908245950482) (lf 117653515894800) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 112713566560397) (lf 900818886352863276) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 120955406614536) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 878301993096364056) (lf 10537312389) (lf 10537312389)) (node (lf 1107986125593821334) (lf 837753097467265048) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106587207) (lf 7600977391653600460852) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 7305793435686459179020) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 112155286667299) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548473) (lf 981868289704280088) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 8855401037858544992332) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 97867943788586) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541666164741) (lf 3195205) (lf 91266713583654) (lf 22541666164741)) (node (lf 1035923583015338118) (lf 1135026965952036954) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 918833285130780712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 1004418178778546244) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3187075) (lf 891820485607211076) (lf 13892706439)) (node (lf 31339638579221) (lf 1080962874132037648) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978770998051014) (lf 918844280247222316) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 8117414143935113560072) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429659287) (lf 89620666974236) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 1080947480969183256) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553853078) (lf 8043618185729653817398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558125) (lf 1044912086343942156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572230797) (lf 819750800632234030) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 783712100156801052) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 9298239996915272777818) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 111062620389426) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 115461338054716) (lf 1335429)) (node (lf 188431) (lf 981891933230809140) (lf 188431) (lf 188431)) (node (lf 98531217821735768226848834) (lf 819740902141902876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 1004411578487455764) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3359063) (lf 7305793459875714990136) (lf 2885787659)) (node (lf 1053937981793255562) (lf 810733698323546128) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129207314768011) (lf 927851479636181032) (lf 129207314768011) (lf 129207314768011)) (node (lf 110016382146554406048989228) (lf 127558314950744) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161207443) (lf 95668450738192) (lf 1044946171472969802) (lf 14161207443)) (node (lf 846777897163571348) (lf 1135019264605519888) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 50033618214931) (lf 119854821228588) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 97865930522636) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 2953117731) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126003273486450842) (lf 819738703118647320) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003542139083) (lf 981886981401952314) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548161054572732) (lf 6936741465019331723284) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 13288276038) (lf 1409392645)) (node (lf 270365) (lf 963877535123947578) (lf 270365) (lf 270365)) (node (lf 8486466157489704943750) (lf 918820093944234012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 14966997074) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3440993) (lf 1044936275868319800) (lf 1155085)) (node (lf 11745452199) (lf 117653515862032) (lf 11745452199) (lf 11745452199)) (node (lf 59928551710733) (lf 119854821228584) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 8117233999950018412552) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190675) (lf 878287699444989976) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 7379400274593406222360) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443400341) (lf 8855256909476329340980) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 6567806579146423091212) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85232590957988797898440714) (lf 131948912074792) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980091067) (lf 8855355973274968883224) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 8855419050058031251528) (lf 8389369933) (lf 8389369933)) (node (lf 2023663) (lf 97867675353126) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 16375513176) (lf 9597689991)) (node (lf 30239321546759) (lf 981896882039767116) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933166948361) (lf 112155286667304) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 1099000916034355242) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918820095354028164) (lf 3309933) (lf 945859281747066940) (lf 918820095354028164)) (node (lf 133602945179827) (lf 138546786959376) (lf 133602945179827) (lf 133602945179827)) (node (lf 990904631520952460) (lf 1080962874132037676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 6272640657369000624136) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 918823944382414872) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 963853888912687128) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003847) (lf 918833288083767348) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 8560172032700990390284) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 117658683621420) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105533) (lf 1134990677303558168) (lf 2105533) (lf 2105533)) (node (lf 1827031) (lf 1080976068808933452) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 108863060230186) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 909820589123387434) (lf 40134926082057)) (node (lf 57728185999399) (lf 83565836697616) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 98964099989544) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1004413780866187334) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957193) (lf 3416479) (lf 9002920942854914785348) (lf 1140957193)) (node (lf 64324987412501) (lf 100063611633680) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 1080973869248479276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415221) (lf 882780299661443080) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429642887) (lf 783715955829489692) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232299) (lf 7600842268271616311320) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973401625) (lf 8855337975369133785142) (lf 5973401625) (lf 5973401625)) (node (lf 68726792364093) (lf 9003056020057410568204) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682645) (lf 981880387217866798) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953832472922519257092) (lf 900805692213264412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876163) (lf 1004384089891045384) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 127555295051826) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 12617351228) (lf 1335431)) (node (lf 1319063) (lf 1135014320561684532) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 837755300651417628) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 1004423673115541524) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033517067) (lf 3211609) (lf 882806689282687032) (lf 5033517067)) (node (lf 59927477723179) (lf 927827290380009488) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634058123378647646346) (lf 109959216431144) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 134155384815724) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 102265520603152) (lf 1044956067077619804) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 113257751363600) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14698602707) (lf 138546787581996) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 108861046964236) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094446217) (lf 98966985670696) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064504365) (lf 8855274908481676066840) (lf 33539064504365) (lf 33539064504365)) (node (lf 138003407855771) (lf 8855355999663247949896) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007735) (lf 7231970434992514236436) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 115462277578826) (lf 10000343173)) (node (lf 10805813401) (lf 1135009371618508858) (lf 10805813401) (lf 10805813401)) (node (lf 57729259987013) (lf 8043744272225569259548) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 884799) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3539297) (lf 882808886963765308) (lf 42333143965709)) (node (lf 16040452263) (lf 138546786926608) (lf 16040452263) (lf 16040452263)) (node (lf 7315628109) (lf 138546787581992) (lf 7315628109) (lf 7315628109)) (node (lf 8855513644349823500462) (lf 97865662087176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12147925139) (lf 89620398571544) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 8043483061248158040088) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443285653) (lf 8855274923874838855732) (lf 16443285653) (lf 16443285653)) (node (lf 113643749955258445950943320) (lf 828739303156154380) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698127515) (lf 138551552344104) (lf 14698127515) (lf 14698127515)) (node (lf 12685058205) (lf 8043708241229526974488) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 9298239987019668127816) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 108862791794726) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 15570141288) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 1080977171206242382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028745) (lf 131948911886376) (lf 7047028745) (lf 7047028745)) (node (lf 131957033582820) (lf 122607492759602) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3154255887) (lf 3277173) (lf 103361341489212) (lf 3154255887)) (node (lf 133603213598867) (lf 95665565057040) (lf 133603213598867) (lf 133603213598867)) (node (lf 120960037978252) (lf 918834384642424876) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577896691) (lf 6936741458422261956616) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838675991) (lf 963877532842246168) (lf 5838675991) (lf 5838675991)) (node (lf 31339638497305) (lf 1134990677302902808) (lf 31339638497305) (lf 31339638497305)) (node (lf 12618104419007622332438) (lf 8043744285419708792884) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16846315739) (lf 891789699281633292) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 131948911886371) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750106329248) (lf 837755296490520604) (lf 140750106329248) (lf 140750106329248)) (node (lf 1585337443753328672) (lf 981897976518230094) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3350935) (lf 120957688315946) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014209030) (lf 3260743) (lf 9002839868166017318962) (lf 79791760605869320014209030)) (node (lf 10920940896786378440712) (lf 837753097467133968) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 50033081278475) (lf 918834384642424872) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 1099000917913403462) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812111379) (lf 3359103) (lf 1098986069003272260) (lf 1812111379)) (node (lf 64325524299797) (lf 918844280247222288) (lf 64325524299797) (lf 64325524299797)) (node (lf 647185) (lf 963882476215304236) (lf 647185) (lf 647185)) (node (lf 13724936103172250681396) (lf 891787498916200456) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 48929945346069) (lf 878301993364799516) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399648939) (lf 6715425574329711493144) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901657) (lf 8855364996966898057270) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 97866467393556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 107214061633582) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758963909) (lf 981870486713892892) (lf 13758963909) (lf 13758963909)) (node (lf 1892547) (lf 122604674023432) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 107764488110136) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 120958627840056) (lf 90119)) (node (lf 8117414157133615939732) (lf 837768497676632116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15369609413) (lf 7379508363183486566428) (lf 15369609413) (lf 15369609413)) (node (lf 1990851) (lf 122604942458892) (lf 1990851) (lf 1990851))) (node (node (lf 900803497552822404) (lf 3211601) (lf 9002956961756329164850) (lf 900803497552822404)) (node (lf 90068884532266470469812234) (lf 981868287690473488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129206509478091) (lf 1135007169977434152) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 1099000918181838922) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5570453523) (lf 95668450910254) (lf 990900775847395398) (lf 5570453523)) (node (lf 103915996995733) (lf 109959216431120) (lf 103915996995733) (lf 103915996995733)) (node (lf 630801) (lf 1080977167783411756) (lf 630801) (lf 630801)) (node (lf 139104664576181) (lf 9003001974662858768392) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48929945329673) (lf 918841536836894748) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393243) (lf 8043591147639215128600) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398278171) (lf 7600959380553625829434) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224719037) (lf 111060607123476) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1335443) (lf 3522847) (lf 13154058308) (lf 1335443)) (node (lf 1826971) (lf 981891933365026870) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 8855337961075482624028) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 14966734898) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3490139) (lf 8560199078488010473528) (lf 13624254603)) (node (lf 25841409253391) (lf 2953117712) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315497035) (lf 1135019264605519912) (lf 7315497035) (lf 7315497035)) (node (lf 7449927727) (lf 6936606350433440595976) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465157) (lf 117660831105040) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 1135026961187029008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309182611) (lf 7527172397661583638574) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 127552744914956) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 109964249595944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860061) (lf 8043681219631762702360) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 8855365006862502707272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 9002857866071852417044) (lf 2105595) (lf 2105595)))) (node (node (node (lf 882786900221427845) (lf 3162419) (lf 134153975529546) (lf 882786900221427845)) (node (lf 417827) (lf 1080973869248479267) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 9298239962830412316700) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500754985) (lf 1004418176765280294) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017453136196747268) (lf 3178857) (lf 8117459208518689669180) (lf 81000834017453136196747268)) (node (lf 1966254) (lf 109955994976272) (lf 1966254) (lf 1966254)) (node (lf 59928551661581) (lf 1080959575597105196) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 111059801817096) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268876933) (lf 810737553325326360) (lf 10268876933) (lf 10268876933)) (node (lf 1107986675685277862) (lf 783709901133512728) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1098999269451923604) (lf 8855337974269622157364) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 113643749955257345633878072) (lf 846753701665669132) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698373275) (lf 100066497314860) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 963853891194765336) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 927853681478058060) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056881) (lf 127554489745446) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 8117414160427787976742) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 117660831383638) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 819754091852234792) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 891816085010505788) (lf 1925227) (lf 1925227))) (node (node (lf 11745222795) (lf 3449251) (lf 7453376426261984362564) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 927840484519739408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 43435743043599) (lf 918836583665713196) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 7231970428395444469768) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893331) (lf 107212585238552) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 918817891967926296) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 1080962874669400116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298289549712696230074) (lf 9002920912068589207564) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 138551552344108) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 1080949679992406044) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1080981566367072342) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 103366038880306) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 107764756545596) (lf 1106053)) (node (lf 516129) (lf 963877534721294388) (lf 516129) (lf 516129)) (node (lf 1630279) (lf 9297969746852769595420) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 14966489108) (lf 7315726437) (lf 7315726437))) (node (node (lf 109961364447364) (lf 3277139) (lf 8560136028093227171896) (lf 109961364447364)) (node (lf 129205167022219) (lf 85764591550480) (lf 129205167022219) (lf 129205167022219)) (node (lf 129206375243915) (lf 102262634922024) (lf 129206375243915) (lf 129206375243915)) (node (lf 68726792233005) (lf 1098993765584617535) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 10939072528) (lf 990902974870650954) (lf 12013707411)) (node (lf 134702859493557) (lf 981896874993221648) (lf 134702859493557) (lf 134702859493557)) (node (lf 925713) (lf 117655797940268) (lf 925713) (lf 925713)) (node (lf 16980549813) (lf 666609717912698892) (lf 16980549813) (lf 16980549813))) (node (node (lf 84628054252200188107210772) (lf 107212853674012) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260044443) (lf 7527091320773662916632) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 9298077849736501100602) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975676) (lf 127553281785876) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 872488965) (lf 3424553) (lf 134153572876356) (lf 872488965)) (node (lf 1318945) (lf 1135014320695902262) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 7896125283639350624284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040927463) (lf 14966882372) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3318163) (lf 101162318233656) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 109955994943504) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 42336231399437) (lf 117655797940264) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 8559919828922833928200) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836931262867980292) (lf 138549404860432) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730988573316399126) (lf 702645107438092312) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832787605) (lf 963865985822670894) (lf 14832787605) (lf 14832787605)) (node (lf 66528440295513) (lf 6789149493632830849036) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959660571) (lf 119857706909736) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 7600977376260437671960) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389369947) (lf 8855401035659521736776) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 990873289130475540) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617368583) (lf 3375413) (lf 14764703832) (lf 2617368583)) (node (lf 1368103) (lf 109964249989192) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 100059182366760) (lf 7047028805) (lf 7047028805)) (node (lf 62129453998121) (lf 1004400584847409194) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918820095354028164) (lf 3178861) (lf 7748542341442337062972) (lf 918820095354028164)) (node (lf 92487031319405306755432466) (lf 119852807585808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121509793849485) (lf 918833285130780716) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986913395) (lf 127552476479496) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147990677) (lf 837759151089598488) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 900803493189976088) (lf 1515577) (lf 1515577)) (node (lf 65426915254355) (lf 7896125296833490157620) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615675) (lf 7748515293456293724172) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 112155286855724) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685090977) (lf 9298140881439586730008) (lf 12685090977) (lf 12685090977)) (node (lf 139103053652125) (lf 963882478497087564) (lf 139103053652125) (lf 139103053652125)) (node (lf 3162371) (lf 101166478721066) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 6936777505910978658346) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 138551552344184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 927840484519739432) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960523) (lf 122608700555332) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892968591) (lf 3219847) (lf 7748542345840383574084) (lf 13892968591)) (node (lf 64325255864371) (lf 98964099989520) (lf 64325255864371) (lf 64325255864371)) (node (lf 999912930287337614) (lf 927851479636181036) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 8560136001704948105224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 107212853018652) (lf 12282159251) (lf 12282159251)) (node (lf 101717040857240) (lf 83570937135128) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798001593970114710) (lf 8855274924974350483510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 76973062422540) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730843) (lf 837765199141748782) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 810733698323677212) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1135026961187274842) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 115460666966066) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 12617187388) (lf 1597573)) (node (lf 516119) (lf 98966986227764) (lf 516119) (lf 516119)) (node (lf 98530627489893313900199942) (lf 9297978754052024352796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 1004413777510744084) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3408215) (lf 7453367412465659838520) (lf 5033271307)) (node (lf 1053944578863022218) (lf 819740897712504848) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478226456770) (lf 963880277192015912) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630434348) (lf 14966161496) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12013756563) (lf 98966985670672) (lf 1098989367538319434) (lf 12013756563)) (node (lf 1098981675520925874) (lf 963883575726948368) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 63228026183699) (lf 1135026961187029036) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 101164465455116) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094462601) (lf 10939105320) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126003273486385306) (lf 9297978751853001097240) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 121510733373595) (lf 1135009369001230394) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609204125884) (lf 6936777493816350752788) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 127556637229126) (lf 4630618117)) (node (lf 2214797329) (lf 981891933633462330) (lf 2214797329) (lf 2214797329)) (node (lf 1646665) (lf 9298077833243826683932) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1826904) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582155) (lf 3473761) (lf 1098979471933669432) (lf 24740152582155)) (node (lf 11745452175) (lf 119852807553040) (lf 11745452175) (lf 11745452175)) (node (lf 6241755205) (lf 1135026961187029032) (lf 6241755205) (lf 6241755205)) (node (lf 16040911055) (lf 666607518889443336) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876947) (lf 89620398538776) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 7526974227183351070744) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482309) (lf 819754096281436212) (lf 16443482309) (lf 16443482309)) (node (lf 66528305946681) (lf 6789167508031340363788) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537361555) (lf 10939727912) (lf 10537361555) (lf 10537361555)) (node (lf 103916399665309) (lf 918817894920978456) (lf 103916399665309) (lf 103916399665309)) (node (lf 6241755165) (lf 981894677983346760) (lf 6241755165) (lf 6241755165)) (node (lf 2023647) (lf 101166210285606) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 127558113624156) (lf 10134560903)) (node (lf 56628540153895) (lf 112163273244748) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259970569) (lf 113254932512808) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 1004411580500721714) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112160656171140) (lf 3285391) (lf 8117513251714218213436) (lf 112160656171140)) (node (lf 102816485367955) (lf 810743593928343568) (lf 102816485367955) (lf 102816485367955)) (node (lf 112713499443340) (lf 98964099989548) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986896979) (lf 6789149491433807593480) (lf 7986896979) (lf 7986896979))) (node (node (lf 1677910035) (lf 918841536568459288) (lf 1677910035) (lf 1677910035)) (node (lf 31339772715033) (lf 981868287690604568) (lf 31339772715033) (lf 31339772715033)) (node (lf 47834326425623) (lf 9298077846437966217268) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 882782500026875916) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 117660831105068) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515681) (lf 85764860084252) (lf 1515681) (lf 1515681)) (node (lf 1827023) (lf 1135019264605880396) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 111062083518506) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 945849386142416938) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 783709901133381648) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 1135006070465789992) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1004418178912763974) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035172900632860393480) (lf 3441021) (lf 945863681135755332) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 900822184887795728) (lf 33538930286613) (lf 33538930286613)) (node (lf 647245) (lf 109959216431148) (lf 647245) (lf 647245)) (node (lf 68727597867109) (lf 8560172030501967134728) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429905047) (lf 810737553593761820) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 7895990173451506008088) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882073) (lf 900819989085880374) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658419804) (lf 1098955282677858316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914654638221) (lf 981891932828155950) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926681079912863791333380) (lf 918820090991181852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 14966390792) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 11946262578) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 134153036005436) (lf 1597575)) (node (lf 1319055) (lf 837769597188259894) (lf 1319055) (lf 1319055)) (node (lf 127007486189767) (lf 7527172387765978988572) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 122605479493652) (lf 16443547845) (lf 16443547845))) (node (node (lf 80396297311661228071944203) (lf 3277145) (lf 8560181064089500958776) (lf 80396297311661228071944203)) (node (lf 59926403964941) (lf 981870486713761808) (lf 59926403964941) (lf 59926403964941)) (node (lf 8634058124478159274122) (lf 1135017065582231592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 5460866824533992112136) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 109964249595920) (lf 1098999263142969436) (lf 1220629)) (node (lf 1098981675520925844) (lf 1135020364117164048) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16309215443) (lf 7379508373079091216430) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 111060070252556) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715631349897) (lf 107214463729704) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064504349) (lf 837753101628162072) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407790235) (lf 918844283200045128) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 7305757411287486660628) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 13556711498) (lf 13221568645)) (node (lf 1319069) (lf 1135014320964337722) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 963856090218020892) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1826924) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3162467) (lf 8560172059089269456956) (lf 42334217707533)) (node (lf 96218744414351) (lf 95660598984720) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241755149) (lf 810743593928343596) (lf 6241755149) (lf 6241755149)) (node (lf 1974385) (lf 101164197019656) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657349) (lf 83567380365336) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 8855139800492854706200) (lf 135801968418983) (lf 135801968418983)) (node (lf 134155184259268) (lf 837768494790950964) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643749955258445950943288) (lf 8117396131735627300876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627475) (lf 95668450738220) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 8855364980474223640600) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 1135017065582624840) (lf 16980353243) (lf 16980353243)) (node (lf 8658067577) (lf 111061815083046) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 134155988795496) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 1080977173353726030) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745161) (lf 8053424168) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 1099000916571226162) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301739535) (lf 3309941) (lf 1098981670956761148) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 819754091852234768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695823) (lf 963870381587218476) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 6936777487219280986120) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691175943) (lf 981891931351760920) (lf 3691175943) (lf 3691175943)) (node (lf 66524279119913) (lf 810731499300421656) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116164807) (lf 8855401024664405458996) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 7748542315054057996300) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 131954482479148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 900805692213231644) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1080977168320561230) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 127554758180906) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014209028) (lf 3293511) (lf 846774592386596914) (lf 79791760605869320014209028)) (node (lf 1333122668064743432) (lf 900803493189845008) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 99739700883462732043010058) (lf 927841584031383592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1126030764498567338) (lf 1004418179181199434) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3422724115) (lf 3383707) (lf 990899677409542212) (lf 3422724115)) (node (lf 11363716799950966136882) (lf 927851479636181008) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583948817) (lf 981896874993221676) (lf 7583948817) (lf 7583948817)) (node (lf 13724918087124272316468) (lf 8560181037701221892104) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759301641) (lf 837759151358033948) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399648923) (lf 7379508360984463310872) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426767385) (lf 8855401025763917086774) (lf 66526426767385) (lf 66526426767385)) (node (lf 139105067245789) (lf 101165002326036) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730837) (lf 1135002774548742190) (lf 121508719730837) (lf 121508719730837)) (node (lf 125907840344261) (lf 1080949679992438812) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 14966423564) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p40003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a766068fb700b2335c5778085017600ec78b529b831e4a6645a880b91ce202a948c5d5252238da94bd17325214a568a2826f0c6a11ba941c53b0a724a0c7e552938286068a136c63f04d94a0e9418fba9043208410c52918aea3582947c12f251b47ec1fc528b82024922944c61b0cba4a1e2fd8712908f211c47688db0dfd20be473882ea50b01bc75f524382da490c0d1489b9176226a429c8e710a54a0e01992818dfe49fe1fc927d90e6237a93dc0ff249149e615b80a9052920b641e882ca4ef200446f527580ba49b48e3527380b20194237527180ca18fc21a526f849a1d6c3aa82e6a4db03ac073802a87f30f841fc526b8bfa007c8e3526982d60d228e9c50523a5499e3ac85c70f2149960b69244a4c706bc0ef481d90d22072930c75b0725497e1458392a4bb18d4330525b8d5a1aac305525982d60d1292bc1b700553ace45a88e591ce239274fceb324ae075c0ec8e9ea4af3ad40e98eaca4ab18d432e4eb39d663a9c0ea8eeca4a70164928c03d0109493e15a8292a49b2d045cf83a316dd3d9e25684c71ecd492e3d487af0f1949261f08039025a47ec1fc524787de0fa42a252458baa1c94211856ca48717548a2922f0e4a15b2920c9b912ce01bc496523f975601bc583523d87da19f4305523b8082458a91cc017003e021291bd22d245d48d600d8084a4670b9c015828903860e5a918c7ab0f2548be02c826ea45b18f431c87ba859b091c16641a1847a0682915c75b072946c63e491b0919b1f2c1ee47e5919a22bc3f25229849218d4135522784820efc1ee522581ba0ac2911c75b072d48860dd8208a43f19f40588296a43b1efc37c8778a437184c32b52198d721ad430552178a9a160290ac245012a0a1a87ccafd183e02ec676443f887e43e422590e88fa30a7c3e8443f88ae10fc884521388ae184c1fc5211a2a21faa907c7c10ef148360b6856aa41712cc25790fea41300dc1fd52078436088c0d15205848a027414343fb8c2e0fea3e8c4c70c2e19b41f08245012a00dc3e84873915e21ca901c21b044606a2400c8af1001480636486c70f7547fe1268169022609bc2fd82e2a3fb0d8c37f51fb90ea200e4338802a3f317e42fd8766a3ef17c42f98766a28b18fc8a251f58f621ebc131834d04520b0a132c7b104ca0b0a8f9c5b116ad47c63e58792a3df0f8425c861707ed47b630a87710d3147ae1f585d70baa10d28f4c1870259479e4768846a3cb3ff41398fba835740b430a902e834f069c10e81aaa3c7046c294432b87920caa8f0c03307ee01dc8efc7e110d9477601983f6a3b70fac02f80ef086909b61248065057a09b28ecc3312289475e0538498a3ab06f40dc8498a3a7143c27d8b0a907b23fc41e51d19166205647a8814a39f09048e6c16d0351472e2be9168a3931d5c3aa860a99ff16c467f40d78cea1af2069c0d30022035a8e3c24904d94716053849aa28b09248a251c38c3619728e0c7590b8e1e4a8dfc1b10b1913c62eb80ef09e146f6053849ca3771d7429185a4917322ec45c51b98082042c01551b782d609041b581a8a36b1d4c0d98378a3671d8c8d8c6ab0f7546be2e987650f7546b6022840c841b1bb408d82e28417082c10d820ca3570bd407f812ea35318ac029841a8fc323bc3f051a7854a0b1a8d2c75b0f75468e10080d4a3431f243c6519f912a23fc403519d8ede132434c519b805e130407a80c4a33321dc43543f387c20fca8cbc5ed119e23b445f51958cd61a528c9c03b01a146461f083faa31f19b414f8694a31b08f40d2518b819a07940f8822ca3130fdc34c918790de234647088d0a30b1afc163518383ee03328bec7710e0120d68be8834a30309040d247d78fae237438047d1850e20d43e8886b07f545fe394817706912206440917d91da21aa8bdc199032608b28bcc61900720fea8bbc6eb0eca0b928bac101025d45ce39481770ad545c611a82190bba207c47f88b08fff235c3ff516f808610328b6c15d0e2e06443a2916b901e22ec47451698792056c38c832d22cf1d1442888ff11c545963ac85a4a2c70294066408f84963aea046c08f001e02328aec3ed22b91a6e31a833700c209ba34bc69b0bc21a5a8b0d15f0336054a8afc10b045a06540a9515d8cfa02c424d515b8ec60e4a8acc0a5056a0a52086c15300420332085c10d021608b22b2c5650e5513c635d84f0a2af175c35d84f48f2f0a747ee47958f2a1e9c3cb513d849a0c2c89e487f8bae13c2415c82b115e21fa8aac2b5058d454e476888090ef1f4443b4fd78cda19ac7eb515191da20d2464c879110521660b6822c8fbb1f7442c488f8fae223a3e9c7d3119121e63e98878907720ec46c8818905323b44144849909220de4708836a29f189c32b47f591b21fd28a6c17102ea00aa8a5c17302de00aa8a4c16902ce00aa8a3c759037a16928a2c06504dd450e2e9848509e14506181810f05c544fe05d80f6857f092415f8290a27b043c37182e2a27708741118208a2732edc2ba8dcea26f06e40de849ca263087c1128208a25f10f422b84531df944b6896912f2262407a89ac73b03162eda896d12d05f20bac7fc513383760e52898c2ef1fcd44be7fd912da01a0bcc7f2512b8a1e2bf2894c5071609449e3d6912580ba018411643f587c20fd2891d123224a00bc78551259d62448e01880351d41) (q (ReplayFast.packedGroup 6 0x2ec12082350736473c0d481a7236e35840aa811f1a6e1c6c95381e304e6205c40d885311f24aa41975225879a46745c58d49181a35ac2dc900719ae090457780bb1e2e034c26784fd0a1e356c6b386af0d9613b443f846523d308a40d4519d879a35248f48c0d1ad616e466b817b244a467457752b78bba1dec93cc8bf116547a61e68d4902f630346b585b924f24892439c6af255647a443f480590e6201295ac1bd1ac94a7e904849ea4870f346a49243253e4ac69588aeea56702c443f52b1847e286450b8143034e069404182232292141c6aa85cb0192081294fc3cd23ba490a948c05500ae08b2941c13b00551f663ec8804a3bb2e2c11f83b31ad631d450c8a1725224a0c8ee85ab0b6a16bc6aa8d65037a46ec2ec900506ae34dc94f820500760324042914b00aa08b294fd253007a04ec04282e500ae0d128eec3b319ae2bbc9488a1725620d5c69b929f1ac215d482782010b96477479152b1a00e08042e591dd1e2d4a0e94883b318ea285c577806f1d7e3b2c1ab85751a6e4a7c6b05243879a490c1208d6b1a9230342dc8c75046a4a0c034808115de4a9c08f81a502aa05ac69b83c919ae02ec2878d67058a348c13480dd04a203dc7e28f110fde034c3ed92af836216f46b252ad84322092953c2350736335c05d81e310321fd4473850f01ba359c1628d22a50735ac60682410b72069c8db81a902d24a0c162929d95de4a562878d66a50734dc63a8d2304d209447e28eb90a7614e49418fcb0c324792921c3cd1a924a5492152978d5e13ca94acc0d15de49e466b919d81764674791929380760334940c0190109467663a8b8b06ae467469b5279971631d46b59005253a467469b82511a460b146b38cd724eb1a248055243879a490a927c6192501490e6068d6b0b722e2c912cc75244a34dc1ab8ebf00de2bba91bc2511f6d489663a922515de01bc7658ecd0aea06246b08eb1246714bc8b95225a522401c75f9005030e3dfc2979296a42708f4949520b819200aa904c6af0d9547fe20e856ca3d3359423a91e18e9a46fa8eec0bf1aa9472e0bb872922e6147c1a6811b05c946c63e191ab8b7217728ced19d0aea17546b0519d95de15d46b081770e524a9a8c5c11b0dda0b928c4c7790c2a1dea8c1c24d246545b6020810ca2d301048c5515987c2462289fc2492529241612492429207092491b490187c2478247fc57722d923f6124927491eb00c48f448f386b645a2477c615233923b61ad91ca91cf08cc89f48e1896a482a46ec4c724112366019921291af1d5c8d848c58492493a461c3cb244923060b591fe87f70f841fd48bb87c24772457c03b2305229e01c91aa90d3092c8ac42af87960aba143c245050d0a161228284882b0f8c20a441b87c6106a196c3c90659097e121825e84bb090c12e42b187960ac2156c3cb055912061f28480865f0f24197432987920ca2193c3c9064d0dde1e3837685670f2c15942cf848e0b3a1fbc3e107ed146601c83f487cf0f9c28c441787c6105a20cc3e308311fe643487f8813f21a404f486590d2219242bc86910ad20ce4348832843322ec10c481b9176206a433c8bb114d1fde45d87f6901f22ec40741b590ce06d20b2c86702c90036433800c8fdb219c3f647e790ce1f9a426c86710991f6645787d8915b22bc4564891915e2242421c8d9108520c646c88309133239c44c410991ea042245fc8f511e5228e47a88a290bb23d442e481f91fe207a3edc8ff0fb5228647f88a0912b23fc44a485b91fe216a428c8ff10a122ae46b88dc913f235c44f489d91c222aa442c8e111092226477889c910f23bc443481191da20423e7c8ed0f9d209e47688888f4b24043d24825920a1e92411c9030f49207e47e87a48c5b231431645ed918217b2408c8bf0bd9201646185ec8433209410c47f9904e08623f4c82304311f6e40f8218836b20440da4165900a0592084c7f90211027e3f4809e801b1f6c00647d98fb200323eac7d500191f3e3e7800c86f30f1c1bc437b878e0dea23fc3e508fd120e1f284828a370f9c28d523d849649e28b2c5d322c948c63d89230a45f0924917520d8baa4832913c24b247948161b69226a3b318fc8ec42658ce64812075c0eb04c947561f691d4a3af0fb48eb51e38dda478a8dec3ed237945e61f09178a2ef09348bb51b5878e46d28e2c3ed238946a61f191a8a35b0fa48d6516f87d245ba8ddc5d32375451e2e3914689eb175c27a429184960a4214ac24b05290a4e1258292881b0fa420645a18ba6168224fc3ed093d12661f68498892f0fb424b5141849a4502277c5d709dd13b62eb84ec89e7175c279426f849209ba135c24904d509c61248270852f092c14b42bf81520afa16fc24d05bd0b8e12682e28a530fbc2944269849209a2219c3eb086515be2ea856e8adb17542b6456b8baa15aa173c24d05cd0b8612682e085cb0934172429984960a6221ac3eb086910c61f58430885b0fac216442f87d610ba24dc3ed093512761f6849c8acf17542b345698baa15a2955c6af228516a62e985a88b4b174c2d245a38ba6168a2d3c5d30b4d44de1f69136a4e30fac938521f8496487a8b9c5d522e50836126820c8d37092434d52a98daa1de2953c56d083a13f46ad52a58daa23d44798778a54700f491a8152a543186c389529fa2e645fc290851f05c9) (ReplayFast.packedGroup 6 0x15f45d253858ae615d45d553838af215c45e353818e2e1d029bfc1b704054df62be9138822b046408a822ca6f715cc59d5379a2223dbc25790faa6ef1a2c3438d1c988716d42db85ad18854dd628e8566a6e74dcc2da85b9166d4dce5dc85b716854dc60a78202a6df06ec1db8202963b141c27b8b1ca6db06ec116532981da1abc994536b83760e5a9b4c5cb0196102426e53679b7613e46ef53658f8e1a243a685af0ef5303614a86b318194d8e9b18b2909fa377a9b1c50f09f62c729b0c6bb01de13ca9afd3591a31495e0b19256a6bb032424484d4a6b70ba4993912ca6b3143c569531987764c6296fc75325bd4d5e9ab8b1d09f22c1a9abc50d09fa36a29aac4f70a0e140457f5351a6a22ca42828b12a6a706ec91553518a0e143c6ea534f844a48f41cb534d835e1d4c2d8837b1a9335240f0466587fa172496946638cc617bc332534b82c61c7c10c885506554d2609b814700554d1e01d80cca68b14742b5425f8096097a9a1c67b052d4d06108837aa67f1d343bd533d9a92077a99dc5b90b6a30d299cc03d010d4cde0b78344a66b0d1439182e4a6570b2c1bc5327821e0b7a978c1770ad94ad60b6856ca4f3177493c8778891b123428e87af0b494a761f783ed0b454a0e0dd8206a417172c111816902ce4afc978920aa4af1c7c195448d8a3a168c2b5848d22993bb600d81529b2b34fc0c84d6b8b4e089443f4d5b8e9e1d346ca4d55903a07826a4c81b10c534fe40587e89a6f0104066458d86f6163443388629a4708942d34cd78a3a45ca577c03707ee28660628a178fda21d23f8c7d310d9078e57787f11a6e35ac11f87f126564a7427e8d5b0bae141c6aa81e31432285c66b8d3f0376488410380cb01921f3416283dd264e08b4076802b021e0e541c887630529335e69183a519ad348e94e8aef1a92348c6b54d498fe208fc3f8932b253a2bbc2838d551dda032406584fd1ab61abc2868d4903c6286450b87cd07ba4c9c92b822501da4a0c10352578bae13cc116842124ad3bb694e87f1265613f46ad86af0a1a35240f18a19142e082c8988209256a3d2427981b7037203d4210802b007a3bb2995caef2656141c6aa532b8b961fc2798c03d252200aa753c7f501ed359e0ce803d1ac34a440424c75a4f21772606c67d10fd2e2e289854490e70ff426a47f1981a2bbc119850f1ace34dc6b5887315de30342878d6703c61f3469b8d6b19ae0ebc3f88c750b72406457784fd1ab61abc2868d4901a6078c267887f09da1b2c11480e9083a11940668d610082068c5c5806f0aea3baa69bc50f1ace348e3e681e31432285c28684fd0a0e35246ad8d550d5e1b2c32c865b23924caa3f8c50f1ace08cc3f88873843e09045c5850d09fa141c3e185b91a92356c6aa86af10e613cc450841d116235842ba85dc8fe3078c66b80bb075e1fc42dc8f488fe316ac2878d67058a348c06e8cd7075e02ec119850d0a0e35246aa87f10a1e359c0f187cd19ae0ebc05d8c75058a348c1ee8ea700de2e2c1b58d3704a23cc4999d22926634514238532f82864cb60b581a4a65717243c95329884213ca993d14922960dba992c757052d4c8e3e48792a643172426e52ff835e4bfa98fc1b7037200aa97fc3a725fd4c760de8208a63708b419e82c2a63306ec9115317847a050c0d25315847a050c9038202a62706dc09d8206a6231ea43d78792a4cf499c29a8206a61f1d6c3c9530d8e421eea985c6e70f754c2635482aea60f08fc9105305806e031a981c763072d4ad60f185ab0b5e4ad4104471d874e1c72980c1af25ff1d3c1bd48598baa216297ec3fd09a54bee09f813300554be6141837aa5ef0ff423952f5a556121407680e90b46149401552f38286069a960c1bd25814bc6065814d04094bbe8a5834aa5db1d942d452eb8a3a16a28c4c71f02c6156a38ec74f035e0f1c2dc87c3046a22c4459885b102a22fc1bd837903be07843bd87792312025433686d501fe02f434a88cf22a2479c4088285059a1c74353881ea5d3010406742dd8ebe06fc16e8398a5cf228440952e5902a208240ec81d11f54b8e382878ca5c30ff423552df8366163296ec5cb1ac94b6e1fe84d6a5b3087c11481a2a5af05ac1a552d58c6a4aba969c48509a54abe02c91c68fe301a447387f1102a4abc0f052d18d621b2a967c635238d4b360ae8190a33b467407b52cb837a169a0f1c3d503c54b2631f8432a58f06c42d992c58e9a1632961c86711f14b0624285a6a57f08f40a18204a57b12142785295838e1d942d3483b883a13cc3da856c83c7078c1e0883a9acb0ff426e483b83c6286450b8c0d107616ac2db85b11aaa35943ac929515de4a743c68705257a14346a452bda4b60ff426986cb0916196430552958e161e3241dcc0d046a078c577883b25294aee8e881e090770e6c1da82c519ae34fc69180bb035e0a0c0f0883b05454ae60468ecaa563186c33052a9835e0782953c0a701a94a963e7886aa4874a4404441e383c6143457752258d520ac28eec635245d46763fa88188e97223c438471b8e9a162a0f1c3cd03c6352495883cd23ba078e6b583cd181a490c6a4919d171648943a587c30b72335c12086cd18ea0e6c57781e300d2020428792a71ace047c16281a51a4605ac0b380dd1a6e09a417188e704a23ed495287f083c71d2c3e185b919ae))) (q (ReplayFast.packedGroup 6 0x22e01e819d00b2022a702c6130bce189c3128e05006e17542eb946b10e222ac37d876f1c9649c473d4e058baa175c72692711cf911ee26280370c260f8405a85d50ba639cc7438e9928d621ac8a98e050a7e0fbc8f18e5f048e204423d84d51ba111ee2ea85d708f6376c2d885751876050ca374e058baa174c2f486cd282638147484e73806e184ca358871115639cc29f5491821e0b92739c6130baa174c08885290d9a1bec3b78e3e9ce317542e985d71bca36c46ed83fd08ee373a470c8e11c1d39b62c294249cd71b8c087830b05c9238629a853d016a17542e984db1ce6524c7378e6d1cd639c42c288e12921524e71c83e111ba21ac8a98e330cd6504c71a4e73816a136c2ea85d31d0a3a6c74b8e8d1ce612bc2c294919b9615cc6e8548f87ea52363a59424a46b004c91a548b8bd2120aa44c31306220f72a43c4cf23ad5216029862b0831520e36d83e6a60315f46ed48a9910a50ca452c2390f8a1774432ceb30e891b6614f93ce801b1b54401861907c20bd445380ff0e021bfc11881b10db20b3c16685b30b160e9c0ad88a51152214c43287f922420034980529b82ba08e42ba87c325361772a40c36311fd000e256866b111a223c44288710906000c1fd51eb80b647aa217c5d50bae10ba3ebc7d710e110be02d8463085d51fe257919091df0a7c477547d8baa174c2eb8499092e0084a3dc6010a5150bea178874a8f314ec3c754778ba6175c9c1c0b10cfa127a2abc6e305c91556365938289cb155c2aa84e709ca4ab2a3ac019019951be2eb946ea8e713dc27d8bb481c72ebc2828bbe81c3038407187cea8e322ac37d546f8ae62f02a36c5d50ba65182a35c4c5232151a61de8206967b2cf42d885b9179d519e11582210a720692984c0e52611518e387878c964317542eb94631bb213f45904889911221b29dbc5d70baa4edc58084fd1b4551960fe80d2962f17542eb9465161a13dc58b54658baa175c27e85071b81518e2ea85d709f6143c58b4e958af23a5422e8dfc9c0b04442944e019c0a3804a30c3ef23c5517e02d842ea8bb1d940e38396a83719ac9c8c61728351b6636c874f059d4e262be85b50e823acc2ee52c980ca4b229c1d3912706308259ed389167946963e491a48caf114c309873b04ea195a9f8c57d27e1516e30893d8a8b30dc414b545780a60972a2ac635286d514e15a91c6a827025c2599412a8a33af417a8eb0a89f18cc218544d85ca512e300829691230df490f484b9122212aa24c7b50d95511e3ac85a0a88b0a54a21c5f9238d510633e849ca87f13043618694a87b024c10c543b86fa0b92a19c0970cd650caa1cc6250896013420c517d85fa45f40e988df100245d290ac66d053e4852a1bc33104dd50d63ad878e8cab11743618654a86712d4240543186620b8aa17c803025950b6386878ea7171ca49c5542b885a10d402d8472a8530e9c38054278486095412b87d8a84b041c36d851aa84712b43358698a7bf061c03d48d380160b3a04cc8ab11a5013e26793de801b090c04c804f00195086414825ca83f004c01080d0a83b006406853e580764f92a0dd191230e1a52a0cc74b07cd505e009802101a945f6369917ca82b1cd437f48ef8cda23baa09c5850905504601082e691932324240540f820204b2a06d1df07f1502e0bd9248a81321dc43583f8a43709e4019887510da1f9c3e9807b06b6486a9f3c29327ce0a42a03c8530fd150160ae9381280745ac0c754018c021c4a9ffc09501894ff633e80b105314fee3368810a6fb49dc9be8bb0a7f319cc24053eb85d20b8293bc54b0ae644e247ac0ff05ea4fac93b88f4a7ef040436983e6a7d7184417a93eaa7eb0f9c9f9c88f10f94fc6591857515154fbe2a68bc6a7db039410c53eb8daa4f629f4c63f00ca09c29f3c5f9003209c29f2c08727c7006406753e1831601ea9efc58f23794f7602d8432a7b702743398482a7b31ccc37f53d782361bb417353d588ce4f4e01f840ca3fb47f409653d18dc60b829e7c095018d4f3622a83f8a797029414853c9809a106a9e3c63308654f1636d810707cd4f0e0c4812ca7831b5437f53bf829206929dec05904d115662bb8558a7770f1c3a7881ea7734ee428784fb15fd4ee658284fd1b4d34e66038d4b074e34e29dbc50d09f22c5a985c6eb26154ed63a7877aa767187c8b753b18e0a1c2c90c53af911e17b29d6c16d03454eae05580a109ad203e38b815d0f8a08e40c78807101e2254474855b0e8a103c321846ca753071c3b285a4a4f31f0c93c53a7835e1d3c1bc53a58e4e0d329d1c3fd0a8d1c7e38f816306594e861d7828326014e7e2dc81e08ab3057438b8558a73b214c42f539b85924e66378831ca72f0e942d790e2982f31241ac8c169a9306bc1d38d492601215e42b88bca72b15f42ba8deaa727452c01582d3069146e6052824b23714d9e9b3850b09f636a29c8c50b09f230e29c1c4fb184d4aee11a81b10b624aec2ee534d846a4d32890c35b02b61c641964f0d9e1a42d439b91209e1b1ccc39d90b6974b4e0c5d24d1783ae07647864c03a722345c2d88c02a72316bc2dc8bfca71f487c12585a9015a070414b860300554e369c6938f0ae636dc2d78dbea71f308c2dc8db2a71b15e42b88de50b5e37aa9c1c57b27054e2e0bb856ea71316bc5a15387847206425d2d3851b62) (q (ReplayFast.packedGroup 6 0x1ec43c64dad835e0e7c3e282350b62177445a88b11166239442d88150e8e46d417a81de987b08fc1ee4c2383621ce23f5c23503bd1ce611a81e08e5f1f149c04555894e13846e245158a563a4a259ce8728ee395220dc6d50599022e17a8e2680a319541f18221044e174c2eb864300a214c4045841b1c0e3a240618035023e14dc1028e9303aa155439c84b31d0251dc24c8e5301223a5c122829f0992031c6188c2d0a2a1faa259c585096630c22aac64301863a4c0ea86430aa9106e02885371c721954223808b00a2088411385ab08361534397853d040a1ce42ea85d30b6e16c46e547398baa174c61785ad18791cbe2a685ab0baa088411387390e5e14f410247398a9a17542e983fd0b6236b2397c3fd1845106e02885311c69022e02885310caa14dc20d808a894b16bc5dc441b9cde1ee43d685d50bae190c36585d91d163a0c74d86c309c215346ec408b80a214dc7498e6f1d0214c474485850caa103c0458e6f1d020ff46d8408b8ba6175c27084a51b85014671b872f0c86014470785350caa38bc20784691c1e195471183e30836022c7138e350e7215346f9c6db020e5062521c82707cd1d462a693c48e7323646fb472f8c8601440618dff00a2383c711913d066238ac32a840f0c86014470785351c4644f4198841b292638dc71a8e3322b2161421ec53b1c71106e21e8e370f721eb42eb86430d96106c39d936688371ee43d686430d9617547318e650a9a1b0c6d740519c5e195421e840f0c8652b471b8469290651b402881011c69105618282e280a351b4309803907f221c444f8875100621ac32a882710ee0f8c46385d50ba637cc71a854d242e105420d8dad14860f9c39780e100a21d4439c54838caa38dc717843d0c2600e41fc886b104e389c07f94830a5a176471c54839c6a1534a4154b3820203fc72d47a18b161e843ed54b186d60692a57c6e10a5152b671b85751c5e195421e861300720fe443687d310d621dc46384150afa13ec32954ab89fa01daa54c6e30e25529e8fd812ea94b4e04a51c89511c552860bd949b8076526aa4fc7c52575527671382f11c59526e02c8084a933029415a82908aab1ee43d685d707fa1552a4bcc2d07fa308239cc4470252485c39c81b1046a08642718824a92b008400980cca92739bc234546f856a0e5aa35c3fd01a119562ea85d70ca951660fd8d36a78704049e15429a3ce091c40882cf0cce5162a12c03b0111504e2948544a7f721bc46886909cd30f34734538590521f7a463c5d50bae231a90dc0a5052936c66d88e78a3c715cc2be8b84a2b317542e9873b0a9a379289cc05b08d13a560ce92529ce7029c24f4e6f8ba6175c26691d6887b111c21e8e6e9c9721dc8d44def848a183c9fd4ded9bda311a685c5ad1bdd23be27e8d0a8187383c71f80c328ee38ec7128e951c72392c71785331c6a38dc477853d1c8123be30787330da623bc04c8e729c9738dc7258e41006e1324336829f012a183c229915907ee1f44435887506e2209c3f68e6b018e389c2d994250a6a38d274ad4771c4a19b414f860f0a7238bc01b84c71c6e114c1fb886f11a250fa340c6810ca539ce3b786fa9ce30f843368245100a2372725c3e111de461c46e4e218da61bfa70ec02102a537b62d88dec9c37043c0a94e1989c2521270bc39f2851285e8c88a17018d384622b88ba9bfb189c025827704b937ee29c8e2e9b6f184c6db40c3818638fa23dc4572435030e71984b508f6030c05a8e3b0f721eb42eb86c30d9614e426b8ddd9b8a13f45884dd1833a02126dbc44f07ed231e31386250cab388c9388e308a2f285c1fb40c388f638ec70b80c30a2e384c3098037095e10f41fb886b22a61384a198e1e8a2f38ec28b85371c42386c399852b1ce2153470c4517888e386a061ce1708f638ec70a8db70186384c70f85d70baa49c4708842f1bea012c13b802f0a563864121809707ca3744307866b0a2e231c32a45178f9e145c40840c39c76385c25780370c26464406187691c3e21bc46884af0c2619ac361869091c3135c2e840c39c2e238423d8e171c7612bc01b8613232221ac8a98097090221d43f683f1016a174c26b80c30ba136de70a8e3b0456175411085d31c3636dc709842f034614dc71087331bca15d45e64db79c76386c04b8613006e12bc22983f710d6454c24188e18cd6387a23dc0b50442089c470847b1c3a385c1028db70a9137462ea85d70c4e189470892711c2936de2598e211c76386c3998db71bba37441fe8e949bbb117c2238df5085e38526e8c5b1185136de2ea85d31bca37442b883fd1b6d36c62e985d7088613846d2447b9c7211ec7258dfd096614cc71d8ddd0a66175473985851bf636c41fe913902863a562d88c349bf7117c2238dfb085e39da739c5d50ba637446f283fd0ae236c26eec4b30ba6175c74485851ba237741fe84f91b6d37f671c88e108f6392c25985331c7639cc3998e890b0a3a542e985d71b86138473c85d3085e37f407a8b0e9d2b16142e985d707fa3a546d284e11cf210bc6fe80f516053a5671d8e95085e110c73c4e739d323a442c285d50ba615cc2bc8dad07fa372a725c5d91d0136c62ea85d31b6e36c49c285b1028630a228ac51508261f3a061c1cb09fa030a702c40f08d911ee71788e11c7238ec720847b0e6638da23dce0508f5) (ReplayFast.packedGroup 6 0x4e7aaeec6770525500e38b815d28061d12aedc6890d16355aad3c5c12b4d219638b8864abb350ac23455d784a21c7aaeac62f0cbd574e286958685ab0da416a55d18bf6180435e55cf83be207640e921cab9b056c38c957aab97334427b8cceab930fbc1f5938b13ad571e1a4834702e6471aa61c39329860e52ae2c1c3052954ce3e181250b7254caae1c51f0ad556c63df95b083bb047c0ee55b1846a56c294cd2990bb957061fe8548ab7f10742b355bd8a4612142d055bb8082054aadcc5cb041556de124824d068d56d633b921aab671ec43d5878eab630eb4ad855338462177445a88b310162054a99818eab6316e437c879d8f3a1772ad7c62f0cb94cf696083a7035e4cf2ad6c41d2b1d372e35b8dcaab57568430555a9802e009406a55a78a4649daad2c7b10f6a147c38486ee93930fbc1f589d727162722ad1c56b0ace05d421855a187de0fac2b3559f849a0fbc376860aab3b24f44a0860a93c727844f1860a85ab0b54934559b85fa4152accc2f51fe1565e031834c9a1f15e42b88d0eab2b192c3288c5cab271bb42a25591830e3de23ccd14d0ad91d1e28f920c8e871d1c3cc8742ab1f147c2b3558d8a3e45caac5c0f10459562666686511899561e56584f9158d1e7645a88b311ca22fc3a0879d243956160548294a33f467c9c355838e9a06c43bc881d03bd56069d081af276955fe9dd8812a76b21744104e0580d2381263acc7527694e263df85b50afa08e493c879d271155f62e7879295b713dc56d557ba8061d02696c4fd0a0e34b2abcc0bd17e955de010801b01e155d6168917eaae705dc1a648f384a223caab8c1af0fd132862838ca0aadf0674239556d8a1e13ec56551d1a3a21772ab2cf8f2aca417aab5c575195d55a61d882e70635559e02d84eeaacb0bd47fa5563887240aaab0c3b5077e0b92aafd19f032155760ad835b2a9a4102aadc6f921c955660ad9418aaaf08d4954c3a32551377e6ef84f71ba9555638b855aaa7b056c0c74ef5aa7a201a21fc43f1de9554e38c835b0e895546201954f8e22188269fcd3f031d55368b58190a1671dd43b890b2aa9704041f355498afa1f14aa3c19122d61d02aa2c1770695550e00d8086aa830b2c56254578c56515a8b3d1670e3d54fe2be94feaa7b2144196437f822e0dfaa9dc5cb257d54e60d88d55267d54de1be831aa85b1ec43d5942caa6b14b48b955338422077aa98d51700ca1aec77f47f18fe20fcaa97cbd10aea379a6accd5909fa2bb2a96c5cb09b554ae55c84fb156554a6030826ea8770c24a1d54bda97a4142a7ec0a329f9549e6e183b322c554968c5834caa47015c2b7552187664d1aa6bd4d7205a12ec794551f8a4200aaa8ec5c30f19546ea8d845b089a3b0aa8dcecb08a2409a6e6cdd50ae63732a8cc1c7073140a68149045205a12ac82c551780ca471aa7cc06129f15456344868b194d51462be8a88963751447694b11963613dc58853a38a264e8a897c6f927013bd6780912f1de9544e0e381bd07890dfe1bf82e4aa2315ec2be8dbaaa1f16f428e853eaa1b15f4a4f550b8a5a159aa84c7bf0df21d02a83c05900ae0d32a82c00f28e92dae2b98b6aaa070d8462655019ef20bd47da54ff96de15d468754fd83d60332086c041021953ee8c383faa9f30cdc13754f7a1d253d6a7a8ec308763b12a7ac44908aa4082a79c383052d53c61ad8363189d53be2bc8b64a9db33643438ccea9d7043c17154e9989e317c1ad8b44a9cf080406954e58216054aa71c5c90b9a034a086c1fb0219538608a8528a0831c643a25029a08240a42589022a08312b42619040a9bb00cca6e4805900a45e2a6fc46500b6513a683c4fd1a0d537603c94dba3be22eaa6cd4d9204612d478d54d9898e12b478f54d78972130478d54d5814a03427bbd101222e12bc7bb54d382260b8aa68cc5d19461a3c65d54cf8daa493aa66c05b0861532e90f84d6a9931b5407f82cea98f03fc20d54c580320a52a61c0ad052953065488ac5074e2b52a02c5772809505630894149ce3185c738517d8c2a45f2a1fc60f287d506e256941aa73f08d49cf520b843a482a58cc61716313a6e2868e9a9ccb045c732495d846a2572611c5b1184551fe01b947e8caf189c32b54238c2e508a9f6c3cb27d952ee3e288eca74f0a7ca5d52c1874e4e9a2e2c5c52581497e3b1925e91bb0f8446e48d987c22362902c7cb2409451e2e99146a97f110c2279020a97b116422190349c23184c70852a7808613349534ca189fa3282a5dc095297319b414254b78c324f32a5ac58f093952b624480e909dd4bc639492f0a92718bc31887baa8a718d4a2953d58c3a4f52a41c61d22dd36962e08da4a8331c641954da58a3a49da58cc4ad07e52c0e58c8b0309fa36929dcd0eb277149de0de85a49633143427c8b18a1d349dc228844521d149de77e84391de9456633a849ea1d7143428584f916353bfe31b84309def017c1164b0b8a02143427c8b0a9de71434285850116213a6e283850f1b393a4e7c582f11fe13a2e7498e9b1d16110c77b4e9b9d363a4e2288e929d373a2c7794e9388ba11148754e8b889e10e477f4e8386060c041034e65844e395698582e492bb16c42ee495b92b625743054bb1a4ee15f45d8472f8ae61cba44ec4ab0b0a39b42dd889d1119372e359860a9b87029414b4db18f56)))) (q (q (ReplayFast.packedGroup 6 0x20a412f4d99ac324d5427e8d98adc757749fe887e84f709ec41988eaa90308dc03794808aff15fcaa9544181625102b6dc0652db55b861e18794a24b44941385579817e55e2b6fcaa900e22d22b6ecb7f00de2b8ab6dc63f08615b6603a807314f15b5e67c8ccd0df233dab6ac7250ad94d0e1c29342ada717e42f88660ada34c2c1704b3597be01bc59a56cf8dd21b943dd56cd8c6a09ba57ecba115fa01bc64956cb8dbe1b743dd56c984660ebc05d81e0ab7b1d74ade484b8daa041c20d884b07cd5b1e09d814d24d9052e09c814b24d94896072922491871aa412888c2ad8b103c9b056c38e2e15dc3a256c1883a47fc11484f2aaab05742bb9554ad7f107423856b181de1aecb5884f0ad7b0ef461e407f883a4d8203ec07f000201f2b5dc14b0196082ab5cc63b0f755ade9038204826704fc099926d045a06e497d56b58c9631cab59c24905855ac690f82c2a95f1524a578540ad5f0fb41f484d2ad5b017c27656ab87de1502b54c143040d5a9e044805500b613cab52c64d06be402482e8fdf079a5a8e14e901a80bf10cc02f887ead43016c044569f84660ebc05d9538ad3b19e424b569b877a0db461e56958b9a1e52af9c7b10f4e1b2aa92c6590cb647229dfc17725e245cca8b952482631734095c70f0f2901460288e3a800b04c4002812aa13f0facb4a509b82da4efa84ad095213610e484f53cd80624f328bec03522f9570e39095c2aab30d6caac558f8e42563aa5bc033296d0b5639182d4ab4f1d74ad355458e525512a8bc63f2a2d4d4e1dd9352901f15cc407448da53a123297ad29d25e9548e02d9522aa6318e4a984c97abe6325aa9fcdb50b62309aa7fd05104ea3f0a79dc4c1094e3cea5b5d4ff2a7e2daab4ac6370c155366b4a8dd49ecb53647b24f39ad3612e42608f38ad37427425d8f42ad331f142ee5697a30e0fca84bc4a7212d5a562be8bb4ad2709d47e255438026550ab48d0f320395a3e305959d0aea2752b46cf1b053e3f4a879d68f2d193d967b284a9097643ca7b2cf5709463d92b47c2a1053a3c4ab46d66f1e313aae7559172ad1702b41c4811703915a2602d8efead0f065c116483190622032b42c41d25e1432621c844f21915a0e02c9656ad03392c43556499e220a6c7d9527f8c3200e493f8702ac8f591cb24566dacda414ab3fcb450afa317ab3ad67520153a7e74f81d92ccd59f60e98f8eaccb5994766567b8c7209aab3cd56b16b615cc5aa556b8afa55aab3bc6d5006e493ab3acfcf053e3c5a751ceaf04ea3a8ab39c149034d59c68058ed104e63f22b37c29f05423f42b35d66b1d4159b67ed829f1e4559ae14f8ebaacd313042538f60acc3598476850ad899657fa772cee508ba42b29fcc09d27f11f661398fca80a7014c3ec56679e4e09dc7885665a0ae09dc7e25663a08609dc7df56619f9209dc82e565f809601347de565d8066533a7e3cfc71d9e3ae413a8ebe9f8f597413c82731f8d59767db82772011596e30b861320b9596625184b92089595e31c91c6acab00cc9274ee181fe040477056538daa1c02b28d02b1f7609dc761564f8da61c02b26cec1203609dc7dc564b8292068aa16c7b10f561e3ca16870724b5325e64e8573192d57ce2bc95f2ac6358c46cf5649993a15f45a756478af215ec5ad56459fbe09dc7d94eefac8a3bbc2278ee6ac8b117422890beac873e2c0c2900481af13a406b5641a29206a2b1fc039249d58f630b9248ac77185c0d556399e8612a48545095889e110c84a48619a0615f45b3484390c2210c98455a38f6a18dcad1907a8fd706c42d887eaac6f15b45d256358e320ca26b6c1b1035e35b2b19cb6f0af633daae2d2612b8a48aab18c57d174153be2be94eeac5f0fac1f4846aac5b046c2a256078e9a06c42d9858aa68b4d142e855abac0e377a3a3c7472b5558ae1118229016645221bcd41904220de2b14c5bf0f19589e57384f915c558962d585a4aa9b0574aa69380ac47053c1055621829e56e28d5c7bf0afa46aab0fc577023e063ab0ec3610afa54cab0dc03b019d573e1d695ceac334d545858afcabd30b44af48394810f00ec04344298852019ab0bc4f9163d504e2de9412ab5b1ed4ad68dca888b3b2c2229034ac2b15d469753f182f64fc2b09c1110a7d58468c58e6b0a81583e2108066ac1b0e8460c52e38f621eac9714c758b7231d2526c557231615124b1ca4d0af6258a99dc2392a91342e99d8dd72676342aa97d52f0afa15cc5e2560b8c6e10d2b04c6e305c5219643285dcac0f141427d8dc6ac0b0d84ad85603ac063bf622e84431df9580e780844522115806b00845308be3b9ab00d0bf08aa3bbaaf1d2f1174941ee31b842c9f37424c7cd82f520f51e66ad08798949f1b8caf14a45949e15e42b98a449a5315e42b98d28949f299c2b88a4e9b631c2c6d855ff8cea126aafdc0a3014208b2650cca12bf62acaafec043019957ee27b8ab0abf313e455955f780be10c2afac677052957ce2b88caeabe302b411655efabde379c2b88dbaabdf15e42b98daeabdb15cc0b195deabd70b248da55e984460d22af3c5410a921b8438955e587de0fa429f55a585b256929f1c00f27c5578eacf8544aa3f0fbca8f4eab82ee567c1a6445788ae3aaaaf0c5bd0b41573e3a685b30362573a3cec6f90f8a1e72aefc5b1036245c28e8c5b923a2) (q (ReplayFast.packedGroup 6 0x5fbebf082c6afdb0fb41f7903f0b0a4122874c7c323a13d862638f60934f0fa41f590e9134d57b61688347068a1ebcaf657eb87d20fb426b57e98bfa1982b17c2771f85269eb178ecb134e17d42fe892524d63f0c330827720a15f9e1e69016afcb14ec26d54dba9b601eabf1c7af0f1d28be517938b14d15f861f583ed2f595f7e1ae836113715f761f483ed2fb7172426957d9867209babebc3ab2fab1be480f57d387563afc1e68ec0afa31a2476857cf8afa2982be6c0bb1e315f2e0e588e187d20fb447049df8a1e277a52fc0bb1d41249616289252f6a297a495c21b07b92496162892b2f6a13ec4924775acc259943ba964caf7b181c2fa83e907de1504bde853eaf9308fc1e088cc94bf13f42878a5eaf8f25f49c5898aaf8b0ea478c57c3a0b63fcc1779006a88f0fb41f79446af830efc095498d8b7216bc4c657bf817a5d42bdec14f0e255eee1f583ef2f7305b42b457b787d20facba18468af6b1aec1f583ed01de13d2bd9c223043a081abd8c91900de267abd7d0190f2f1e5c82c57ad8d5e13b2bd5c1bd2539455e07791569d070e5c1c887a71d065af2bd4c5572316045c8b257a7835e08d43e2857312ba22d445888b311ca216c40a91b503be0bb417a9380827306dc09c8206a8d308fca344857847246ac42b9558aa6f54dc18f57a5802600440f781c8af475e8c7c982f31ef95e8e17882fd1ff15e862bc857d16fd544ea89838723f15e7e31d872927b95e761b59258af370dacaa2579999120bfc64f5797815e127ab44c6af2d1112362de848caf2b15f40ad835b270d562eafd958aac3b0eb4b0e4eab88461ca47555793af0e2d62bc8c4f12e7d341e6838ad0af1f5e3c81684a320895e3e25c84a7204550062f89400995313f4654578d823645ca249c0e90925596eb2d902d0c1e40aabc5c50715d95e26828873520a95e1e65c836118e55e162be8b6caf0708f409981a4af03039c057822caeff2fa42be8b2eaefb14842a2577b96a215f4652577982e215aabbbc72906dd50d63e59434aeeb0a5414897738cf60e52bb8c0b109ad5dbe25d803707ed5db60fd95baaed710d42fc849eaed3163c2e857678ba2163c2a257659f1e5d8e1788ff4ab1b0fac211958d0c155d8601c83f6aebf15f45ac4adb9a5a2b6aa53c4bb1e2d234e804873320190a1e1b988d3050d124e249887e898b00e426294a707ed2efe27e8bbeaabf15dc0ae955f2aa9467e2b9836302ba467caaa575d8d5e582abadc5cf09b95d660b59528a51b4a340025757aeae5d64553807514e95d66039807116895d5e6298ac700de2d92ab9c7292ae520fe85b883f1e894f8602593e0ae7f5cfc93853e184e64f82abcd579158d5d5615293a6aea719e42ca849cad3b02c433e829490431654b4e410982122082a1cc8772871501e0ad94072ab11df61d686f90ef95d460d783a703c154e62d99538aafb1f2c1e0957cadc70a4407496e2ae9f14dc103425ba3ce090c36a80ff10221f3c12d841aae9b17ec2f98660a61b175498656e5a6160b9aa5ac549296a15120e0c1c10a4a168ab70c4af07e957c615d91c6a8e700f4b725443856a510c43447f98792056c3fc40e3a8e6038aaf6c22307294e763e295ec865309cc13b8744864f1d6c8f842b384a20dea10ac251064e0ca410a87a305650dde05a81fb01920a8c14888391f9e3dec42d82ed06ed41ce13582690bf2531241fc29f20e50bfe1d082fe86f70e943a78283107e084c10a837b273a0cb29a0c5cf2dc1210614880a92be120fe1d282830e9e0ab4420883f10a621749a0832cae970d9caa25749ae92078c1b18c6cae930d741b08ca492af255c4aa802a9eaf12fc25e8f56ac33041cb0c57478f6a5a0c1a550bfa17e110c85c573589725cd2b34c4c109723d4288ac4a922294446b348f6f095244429bbd3771a321a3c6f857458bf217c432e57438bfa17d432e57418bfe17dc32e56b384965acab9fd17322895cf697895172a895cee1698344ae73187431984610cc15cde98f8202ad1b5a3481640c7806a074c0635735897612dc7b94e6582d61eec96b834d06d20e3473257338cda1a62b98c3f324fa5052b97c0bb1201014e1218052ae5b0ff45d2572b8baa175c2309706ae531384220854d1b45286650c88baae4f1b4c28d484f80723df21bcc3cd1fcd0bfe1aa82cb0e9e1be41bc884f05fd5c963e686ca86f3214442d8378ae47545c07796daae4316e411a927891470f343c748979146225a35cc6b90f755c7e1e69004ae3b0c248bf57078c6610b20e2c1c52e0d5ba601d96e8ae3705b4b8cc23d03455c5e28e85a29aab35543bc57158a5e4832b89d6fd0c1612442d35711883a5c02b87c1c70eca0e52b86c63327b95c2e30d86caad831eac3d496c0ae131eac2765707838200aab82c51d2b1e4dd42b487af0e4a088c8a6860b092a16a2af0c48b2bc15c0e35795d4ae0315a42b382290f6a13cab7fc4ed09de1ed4114856e9a4713b427787b11a454bb60e392ecadfb1d743b0860aadf71abc43f56f98c621c843054887856a545a441c88711055bde2f38652adeb029c8c948cb913e232ab79c03f08c65a82b78c4eb2bed5bbe05380d08e971d2c1f956ed83fa34dab75c05928a55ba6053802a90fb227c43e56e78142029c43f56e5822200aab0cc6db059911ee335848284bf189c025886b08f6) (ReplayFast.packedGroup 6 0x37e30385f50c0617f406f84770212120c4c585cd0a37299c2be851b12b5139e27385cb0b9a2962273c9870b92264a241c0df0212120c27385730aea181c2fa89670a37050c11e8203248e088c389836d0349139e08485cd090715cc4c7447f87d60fb41f7910d0a9a440a084c1090ae611dc0e797eb14a5073e1f483ed1ec9042623b85ab07da0fbc442810914ca08d497685bf146a29a43a792c10f860e9c99e885b023e23c492386f10ef1042644280df02120fbc0e7854d1e41073e1f58f1c8213146c08481ce882743bc2a690e6839f0fb41f781cf0a9a40f20e7c3eb07da40c2084c1d30ae20fac084854d039e14ec7c241cf8a9a0fa41f59021012e0fac01b84af07ea21ac43891531156120c2f085e92076493c1d686fa82130fac1f7854f0a7640cc04b81d3039e15c411a83ef0aa604241d68413006e12bc1fa904d10d6493c8a9948a88270fa41f7902482130fa41f79025012e0f7c1f78037095e0fd4435887122a622ac241847f0bc217a42f5841309ce1bec3e78e8f0211153e0e983ef1f11146e2b883eb07de1e8404b889d006e12bc1fa886b10e2454c41388ab090611fc2f085e90cde19c428d84e12189146e11a85ab0a9a153c28d8e67020204140ef8f9f102614ec40f90cd0f861bea44ec3e907d60fbc85d854d2171221644281b108ee037c11a83eb07da2494533857512ce27f45308241079624b406e889d2e120f7244ec34f06d64d2c5154885afd622723d0c3eb07da0fbc861854d219d11de06f83eb07da0fbcad085692f761c543d487af0f6a0554111821d045216a427a87a1110a0cac42a847712ce29ac5308919131e08c40d88945a7da24944fe491987d60fbc2b4822907da56843da84f514c2172c44ec4f714ad11de06f83eb07de4e2cbdd95a10f5215a410e87a104520fb43da84f504461ebc2d486070052007c01280170afa257c4ac889d126a172c9b8847712ad2276bdd857d07d60fbc2b4822907da56843da84f512b2088c3d785a912be1c540aa88850656215411a81b127da2236492894488ef0b8c23b8fec910b0fac1f797bb271625342be8a2a8f430d3c1ee40df87d20fbc06f82e90f425eec44688850f161512442c6070bea24623d0c0df05d2181c2fa889d01be14ec3d08885079a181c174802905c626b439b8fe4935b181c174802905c641f44eb835514452216174801703fe00a40a9853b0c0e0dac4ef82e52ac222141be95c914d21be441f835f1359277e1b5892524d649623d0c0df0f42299c442c60705d200a4172837d06e2277c29d89eb07d20fb41f7854d204a3e2481e8f211fb210ec25788850a31277e30382e900520b941be837107de277c502854d209928161f5903a93bf277c4f5c3e907d640847ea8f1d0fa240e24efc3e907da0fbc2a69025207a3c847ec8619095e51fc442c86b22a613849fc47a1910a1e824ebc3eb07de421c2a690848f43277c78a898b07d20fb44eb80c10f41277e06f82e90c0e17d40ff85cd12331c4c923489d9cda491a446c029002e5fb2427c7c32b051e8626b8a5281bf223442781ff0b56037c3d08149061a0c1c08f889d131e15f449a489d9fca0ec41df889d0e6e3fe244ec96714de28ec118933c8f4300a400b81532f76283a06fc39b0c0e00a41f683ef110a0c1c4bc82e525da28544ef81b1023e246411980df03be204c3d087db0aa222724efc3cb124a27aa44ec3eb07de40ca3d0c8a10a9a154c3d0488587d622142a68fea911b491c427c6070bea1e2c29d8713061e0c241f48fe9110a22344278f7d08760fb47f28f151fda4f0c8fd96e0911b0fac7f5488587de3fba424c9d31e460a6c7ed4847a32659b2255c2270f75000e00184ab108e269c1f483ef0a820d3c37883eb07de047c188819d12921f1411c95cd280a28149c58a0e908f12ac4d38607005217d41f4801707de0ba438987690a8206740a981cb07d20fb41f79027207e412444e904e8957274c012860307d2005c1f6900509560bac1768925202e3e2c14a88472cd912ae42480250c060fb41f7903f2092413c25581070db6161428d8893111a213444282cf27b60dc414b8fda908f07ec26980d4848f4354868858521b1000ebda8003048e211c80283e907de078c1888540908f5794123c003048e269c01283df07d217f41f583ed07de277c88c9027207e412481a9055020e186442386ff0642236c9178fc30c562044a1486731fb5446636d86d52231277ea05853b13bd502e1f490270c2e414a4efc0031f1603fc1f49027134e277ca059238ad570fa4b5540038592274c1f483ed07de409c81f90490006405c1d483ab05e63a4c44e90550a76413a001d7b5200a0ba44d38029002e000cbf4905505ea3e2c0ce97ed83fe054abf4c6070bea39b63c5871280070fbc82483ed207e0fa4813904f2fda39b40019052af6b0d3c4dc97f129fe24949bcc9d3004a180c14a89a707d20fb4b36919324720b1c9a384d304821b2410083dca2134d1c8b4918c90930fa481348478c321b54423961884cb041c1b982cf10920992440c43909c25dbc4409432941706ec1c849df94160fac4ef4a0b886e17d4bf449df8872113c88440df81be277c50597b513d543c61f483ed1ec34de47b090f1096a3d42bf8c92524d5277e06e891893a70fac1f6903f206a13844e997e113be244a7b0c4ad1ec1))) (q (ReplayFast.packedGroup 6 0x1f0c11a85dd116a2394429880b095e289c89097952aa609dc4d844af87620d9c168831888f3037c2dc87c3046a177445a880b07d60fbc23c818f2536056c2a9447986c626c21efc3a724c5085e06f85b90f8608d42ee88b3102a0fa41f583ed07de4bb42de8547253a168408f81ad0436088c3d787a703be15bc1cd83a7146a0f741a7929a8423072c1f483ef0b06085c08f85470ba208441cd87c301be08d40d891d1016a5faa108c92503621d3406f85b90f8608d42ee88b3117e00943018211075e0a548e8966f0ef5084649285b90f8606c410842178f8616e40d880df046a17744598815124a1fac1d782119226037c11a85dd117a27041e580dd22e21fe40ae89c883bb037c27a81570b721f0c11a85dd116620540018029003e009400b81dd12ae085c4af81b104220ebc4a0421181be1f0c11a821123a1085e1f483ed07de4bb42de89510a8e0e9c0d7811f03bd084605a801f002e00a401297eb12ad077606f85b90f8608d42ee88b3102a072c1f483ed07de128448597bf017a2544976895f0ba206c40ee854682af000c0ab851b1269055e00181570a36263a0abc23909ea1f0c00180df07d20fac1f683ef02ae201c4058895116a17742d58547029e12bc4c692ed253a1684691898104461ebc4c493bb0ade138caaa898a82af13d400183eb07de055c9c582110a36037c4c5815d0a9e4e1a108c003069e0d8c4b7814f077a0c7a0abc15706c60d6c4d1415784721f0c06f83df07d20fac1f786fb0a8e16ac2ee88b51162239435488a12f2a06444be890902aa084410b815d02ae172c2e08a231442289c2b7874d258a1c6c38a881f08f21b5c3a087450c460f9c37b93ae8df7037c08f814f031e056c4be46d78dae1bcc3a046a981be153e03489a689eb000c27a89930a37053c92344f587da0fbc27a81b1035e29b49768a3e89eb037c4b5823914de1f1427a85ab0bba22c44b584e70472146c4928a008a370f2c3ed80dd126113d600195e489cf0fac1f7815d02b628ba001c0df0de2000c4b58a6f04721f1428d84e72f5629b427a85dd0b5a5abc52c44e78396037c01283e907da172c27389a723263d8228dc00314de1f144b582390de2037c4c9851b0b56177427ac8b511ca13d228dc9251402146c47484f589ea0d8c4de451b8f8a08e406f83eb07da0fbc45c895d14da4a742d08d23035a088c3d78a6327da15bc0ae8a6889eb1f1406f83eb07de1d043978719145d000e0018108895f0fac1f787170e325f1a23fc7a707b904260128603124a0a5406f89d3134e00949a3966c8007000c37880df004a180c08485cb134e274c4928295108d04261f483ed2f560424269851a8213047c3e180df021211fc2ee823b0472242a23fd7ab0f86009430188b3117e249414a9469037611fc3cb877882135eac08f80df0c0e17d401286030bfa005cace89db04721d3493c839b04165abc06840038212000cbd5814f095e13d4bd580250c06153c2d7892513ee0ef4a3481bb146e0a0c14a8f948aa729949c58a268a9f0ef47d144afaf5612bc27a451b8b5e16d452a44f593b616bc7c644afaf56009430183a5124a0a54a3481bb146e16bc3cb410981be14ec7c5400381be0fb41f789d300065aac1858313211241fc2dc898d074a4bb44c040df80520fa400b83eb07de037c25795a10ad25eec3d4821d0a7e1504084948902a504261f780df07d215040a797bd095e0fac1f7938b0c0e00a4171935302120cae1a797c882130fac1f784af0ad2037cad097bb0f6a0fb411484f50a361ebc2d081550e2a4e2c0848967145629ac0f18a3b047206cc165832b128a2152084c3eb07de12bc2b480df2b425eec3da83ed045213d428d87af0b42055438a938b0afa1f144a6895f129225441e48753059650644298109104512be25785530a9e037c30385f50c060fa42fe83ef0ae6263c29f8541023e05240f18713288e29ac35483a913c51aa63f5881710a6090449289fd0c0e00a44dc926b0ce228ac0b5836b068a5584466467186a2575a2f5c351246d17862d88235109d12be52297b72fc212ba2a9c54f01be0fa41f781430a81153e2a786070bea180c2fe895b0afa299a06fc0df004a005c0688025002e172c066454f8ae615d44b3451baf9e2562132c6db04c912be49384fd14b5120e11e82030827088c0d241cf91120fd206fc0df039e104a23fc74f0e9a28da209d7eb01be15cc52b41cf87d20fac1f7847f039e104c25a851b1e9d11fe1f583ef090611fc2578f690a9a3d7228dc54d1e99104e1f483eb07da0fbc20941cf898e12b40e7448387d20fac1f790f70a9a43b20e7c3eb07da0fbc7ad854d1ebd037e06f97bb039e146c014801f004a005c2a7848312ad153e2a7857d0b9624d22a7c5cb131d146e1f595a107da0fbc2b482230f5e16a40e588e12f7600a400f8025002e146c2e489568a371724241c57d14ad073e06f83eb2b421ed41f683ef0ad208a427a97bb039e15f427b8a60839f13dc4ac41098d52223206fc6070bea037c0e78109131607fc92383bd0e250426be585bd14a6141c49340df81be073c53440df94ce04244c580df0592181c2fa86030bfa5fac529848308ee15f44ad44838ed2299c30385f507d20fb45078713075a1be478c90c1095e434a23bc14906da0c520e7c5c9039e294a084c5cd0c0e17d430185fd0a35) (q (ReplayFast.packedGroup 6 0x250c0908915133608dc03783632a8d0de6126824906f25e744f6437986f209043bc899a828309340a083bd06291de64fd83590ef227e4ba0864d20111de604d89ef004600543e683dd137e245437989e9077a25d406686f781763c5a379c2cb0de50de60ef809b13de09341b6837913d1077e04d89ef03be1bdc1b389ed06da250c0ad89fb0e32266c1a78121122a08dc03795488def0e6c04d89ef049a1bdc4f48317062a1c3c4ff83a70ef11bde04d89ef073e0e844ba97c913fd077e0ef89e8824304841cd86f1013627bc12686f713d20c744df83a30ef3053c4ba46f78242026c4f781df873a26fa090c1df13d2048448589fe8de709341a88fe486f30b2c1bc4121824225d4be483c103be27a4337c99b122a026c4f7824d003a00547f382cb13da0dac4a183b9810a07860378ec083bf04844ba86f1049a0ef40a7831c824304844ff81df13d20efc4df81cb0046005448a80cd2f99077e0ef894313f6072c013801505d20d8409281531efe0f347c041df93f604844ff809b13de0934124920513d2077c92c89ed06aa0b2c7f241df824227fc90289e9013627bc1b589ed059609341bc412382920c6a090c6f1049a27ec37c89e9020e250c0a4836d0635041e2dc899b046227ec3df809b13de09341248363137e048408389ed2ae60d9c4f9831b02ba587a083c09b13de27ec3df8231137e0484083979482431d3c0d788071012216c40a88bf25fe078414f877a820f01bc48a409b920e0934124824b0c06007c4fa8975036224241dc83b113fe0e441c985b30e9a086c11187af0f4e0d341ee89ed069e0db41e489fb1286266c3df87190462056c09086f10de61bdc18e811f0246077c40b88131016214c45087db103e0634aac912123c21c6c04d866f00da041ca13412392120934125801f12ea0ee409189fe82430934125801f12ea24241d8839104360e4c3d383dd06da250c12482230f5e0d344f683b913fe27ec4cd834f0c0627d4483812102470ebc4df412182b608c438c87bf07921d342d981b10ef2560c6aa88f711f223c4091812110a623944338219103e5564890873f23c21c6c049866f0db61924a134909849a092c00f89750c1217dc4f4890924c227fc1d689190e26407a48cc90b13d1244e0928f80921327a41da89ff1212242e37c89fa92130ed44ff87c3049a092c00f8975046a180c4fa874d0b6626fc1cd81b11aaa02ec48a48e1876211da301c1c70c050ee6126824b0772498245ec4851ad522762be879c911b0d9cb5e488984624b042dc8863267a22e40c48588910b1ebc3d483b112560e5242ac7c52081213e38c815b1016214c472818f2ab221263a0811f2735211e35d95fe907f0f048f84805957615cc55a47f9872a0e4433d921a8f435b0ca5195548df707f405392e88daf4b24354d79f25ad1a0612186270d022042315c50f0a0a2b22311c03f0111181e06792e900764eb2029c62b00a5180e126824b0eca0e622fed6c1241117d63d8879083b71f6c40981da8b131f0c2ee456f81ba4b94b644553876630f2273c24106d6139a2a7c24109cf1f2c1da83dc89c700cca6d43ef8dee1bcc40243ed8f5e1e4210bcf771ece43d425a8f5881bf08fc0dd8e82804b209c9e240178b9a0eec10b40038006005c28685012fba248200bc00301be009400b83ed2f6e5f84bee80d121e2248427e8a5087db247c27e850f14825f8452543e9873e16c4bd342a78f8a257210bc7c9261d08461b0880b11ca063c17e8740805359ac768400387d2000c4f3401f8766282a001c217004a180c492829507d217d40018a1d14de08444b583610c0e1c4c06f836f1fb628740128603124a0a54500801712d6037c0148283147e0a9c0a983b3047e06ec9b583910f660ccc00f83eba1e6414a153c3ef07da24945008283147e4bb4536926b09ce08e4153812513260ecc11f81bb04060fac80f829d20c10fae49282fd05ea0de41998e2d003d0a9e1e580df07da0fbc7c38f791f1216241538d3e842f0fa40018a1d14de08444b58361042d0fa600182110c0e17d406f86030bfa0fa41f589c51282278cb02897287d70fa4012801700060fac3018925052a138c06684f5879a5a42271c3e9004a180c4928295042217d400b80030c0e1c4c066923909ea138c805854f248259aa271c4e32fbe267a2a7c83f20161be4bd8966a89eb259c4a4893906be13d228dc0bb293d13d637c883e89c712bc4b3835f129112be1ae836303c511e6066969087d3000c1f586070bea000c38980df07d20fbc2a2853f03fe405a1f5c0df0c0e00a401286030736249414a83eb138a0e941d78a0912f206ec9b5823f07221e9c3d982e3187a0ccc424801f803e11e21f5c0df07d511e6bf7958a87d70eac4e942118c0e17d4001871307d20fbc10883eb033a15121f5c92501be4de41f483eb08d2084400f80170111084606f89a682130f34b2640038212000c06f802507d2005c1f697bd0b9603447b089a88007000c108836d042f037c802421181be2494935969b0f9a5d0ca7f41dd8f9a5af20abc3b72505000e00181570942072c1f483ed2b523d92001c1dd01be13d40ab85b90f8608d42ee88b110b6000c1f683ef0422249410b89f114aa4bb451893a113a1085e06f85b90f8608d42ee88b110b6085c53589f708f2047c2578a372742276a257c0df0b72) (ReplayFast.packedGroup 6 0xc152802724d924b6a09854892531f0c63a49278bf6293a492c5b32b05248e2de92f4904710dcae947f7875a54ca3edc23123551e6e076960e88f3078430485f7061e1c4a1bac3c103c108460138a070506270a0f0c027049608440f0891906e90ee623084ec86eb08441dc41e1849a092c23c9261123a084400e8015134a0dd404281e1129d0dd6126824b08f249844d28211121a24c2154c24d0492056c0ae89a12ae626aa108c21108f224d43e482a9004e09241258375121e2444141839d122e223448d82511f650dd623c82a92f920d3c49a87c92382084401383cb01ba0dd44cb89af05060e740d9899d2d36223449b89a1136e08dc0ad82190fd22114157879b0afa213a1bac2a908f224d43e491c12f920844013824904961f6c1288925004e0944126824913c227640d983752d36270c1658fb486eb009c06e83cb003a0054042837512791f6e01380dd069e0f2c12682490fee27844ec89c7036655cc48689d50fb624f23fbc39d0fee5a6c4868a028fef0e740138283003a092c00a80850fee22344a5806f1d751fde01380dd069e0f2c126824906de284c0f189472ae606cc11b806f141a15dc0ae8d9484230934125847924c228e4126824b08f24984108894f08f209341259261004e092448689cb134a287c1288fb3053a3f22108c7c5049a092c23c9261123a24d43fb8a1f049a092c23c9261049255cc519871702ba1f241548211111a281a108c57d046e009c06e82a9049a092c23c9261079608443f987e90b9a06b411f8209134a02d403780f68fef05ec126824b08f2498448e8027003a00544d2808500de09444944375846e501c1b983748fb715dc0ae823700de365234ec35b109e22d21bac0270492092c128806f1da90ab62e4931085530ab434e87f712e208d4126824b08f249844e581af004e0f2c3ed837306ea481449e89e10f8a15f4491834f06ce271c38c884f280e0aa4411492388f2093449747f78d3a0ee61248fb9003a00543fb89c7121a24444cb83b912791fde49380268d3b0ab434e8023002a0334491469d8046005414d829d019a3ca2156c92d08f2009c1268249126a265c48880dd0fee211415782ad0f361a7412889c72ae6243437989d5127a278432194808fef265c4888941004e03744b8823511721fdc07b89e112661f144b88235049a092c23c92610fb6076490285dd0afa24f24a0c24d049611e493086090bee18142ff893300de1f6c902959c926b469c013492f8e1e0c5a496c24b0046005406690f304963f82495c23d2d51249e1288996924b0a0c7d9491f868e0d14404c7a90ef708741ee451b847e4c7223cc027054a0b1c013801d049200543e6851b08f2265c4f28911125608ec0bd80851d821dec4e382511d711dee001817b0c1209342fb8605049217fcab989d52d1e278c0ae87c306c61c5caa493870ee64a6223cc51b049a0074011824b002a1dec4048ec1010a24344a08931003e11e2486c24d04925e72404c24d003a092400a890f137608ec3e1890d134a249c40480852f3a2682486c90f049a008c12580150c06007c4d780cd12da43cc05d95389013009c126801d04960054141892720de0214165880913391dee28d87cd004e007400a890d0ef620240428925111a24a44968251123e26ea496ca2d074a287a494c2491d7124960118015019a249475083a512512436013824d004609241258015003e0e4c1c880cd0f5e088cb24834d121a26ec1288a2c921b009c48f83af04a225ea28dc24d0496146c488892f125a0ebc1d2890c925b2444013824d0046092c00a893305065a4448e801f0199146e126824b125a265c4dd891f126a24dc4db857d12822694301801f135e146c4b64941804e092c48c49398506269249ac9bb0c1217dc40489b7133a1c4cbea492d8f9a0934125806f125624d449689691012286c3bd83a9003e264249ac7cd004e0934011824b002a5a44066801f187a24cc141894f06d624c2499c24b1fa124c60138249143e09447dc492d875e0eac1d2892d12ee2024499492d849a092c00f877b2d36253a495c0270c1217dc30282490bfe2794ace824110120f744f0871313860dac37c89c704a23f2a494c97f01762472493c02704960e941418edc924b27944978023002a033452f89909247092cb484921923a272c4a7806f03bd247e126824b132e0ebc1d289a5003e25b2486c91d003e243248cc2831fa124561529184921709044664909a9fe4012483c2731f85205e49b92591341042612481091f8d202612684768fb71f6c40489cb075225fa404c39d073e25c23edc9c3140e0e8c4bb477b8ef6270c50383a514351dee3bd83a10756272a3bdc9e5073a28f2337cf9105da3fda013c027058a19ba379c7c90d9519be3798027020e143c337477987fa11a2379c027020e24a427e8a5c8cdf13ec49143798b9e35920efc24b00510486b338ea0820f03bc35d96b28137172c0a795c0804f266c1bc894303be007400a802707722452013c09b004e27b4083830f07a61de204dc02713da0de404d89ef13d20dbc379410786f2250c0ef83bf077a27fc0838974804f009c1b389e903be0f34337402786f2250c12682492ae627cc0138015068e0d144fd87150f5208741ee812113fe5f241df897502a627a409283611efd04861bc894313f615dc0ae87bf06f2))))) (q (q (q (ReplayFast.packedGroup 6 0x485a21ec9e1087928c617a927a945f28bc01c80331be928be70980311bf128b671a940f1c1d28ae0a78d36945317542eb8a1e944f0624512c039285e1462511c189249128861778e40943f18cc21a4a1d8a9a28149f993c49437518473b4a19858a4aba50ac03d02a5197e31a865e898b07542624a13a8f6127a507d48d07e528362d78be4941300e49464a07807204bc8fd83f4940b15348d44a039c4638fc7188e2f1bfe38d471b88dd0a9a5a02500c2c3058d27fe07a8a1893fb0674046408b8ba6175404594611c6927ee2bc85731b6527e636986d513db27b471a49f78cd619b471994771c4927d636a87d693e717542e98e5928c239fa4f8c5d50ba63974a308e8c93df1c042f491ec93db51b471349eb954a16bc54f49e98c96193c5f449e78c2600e48c849e5a2f200e4a1749e39cb2138472b425f84be38422aec89b0ab90f1e1e380e5276a4be24f0c5d91c6d277e0a7946893b72c542d78b0e93b30a7c71f49d78076507404449cb80320222252c4a5176526ee4d28c370b5e30c24d2c5b10b72374a045ce0f011639024d0c04b009a19524cec00f28392626187971c924706f44918409131123de1b388852bd20d243d3877a903f1f0c90788f711e2239440f86c10e79265e0088019015a02140cf968692db00ec6b049398f9a5b3a49bd51725e124d649a8bc10ae62eea49ac5752601236e2e4937c850f1b5430a87710cda1c0446d915123ce0a1a487c0e901da24f240bc10f2ed91f5e30c84c30ede1f5c1fd430185ce0b8c180945c801300240b885688f3f186ca5442af899e539a154c1c70eca51741ca969d041a4bb200ac08f00290506157879f25f1008e28e8432802b24dc4dd82a9102e26740f08935102e26740a089a1132e243c0f08027049a008c124824b002a072c05d80cd07620db44d282831e6a3cb41918f36926f205c4ce83bf03c10aa649b8817133a07841548935877a25b2154c90f046e0aa44cb802701ba205c4ce83cb03c20ec4ac089a4902f24d4047881706c226da40bc935011e0d3c40b8355136d24d64eb808f126a078401387cd079a154c4cb89391395275e0118015019a023c0f0890f132e25b405d83cd1e2d27563ac951c93a73f3414f8ff693a30a7c8304817849a092440b49cb84963f3a4e4c23d257e050c20949c78a6e11ca4e2d5730869270e28e856890870a0c42193a09383023c4cb49bf8c0a068a4dec0631ded26e62d9969e93631f2ca3149af922e08124d6c973040926ae24e86790f2526a680f82f51fcd171e11f87cb078206f48a385c724cd269e076802a934717243ca492b8b8206f449545ffaa2e13c4b6d40098ace4bc439082e280030004004812c8bef17fc2fb8660933f3c0c22890fa933717fc31a863300ce00aa4c9c7590f1d26463a685af103e22c42c4498f80624f7a4c6c6372d7120ae415945693170eac90e49898b9606f4491848501961352001c0032f05261e00194729303000cb74497f80065c4a4bec0032df925ee001970492f3000cb7c41c5800607124bbc0032e6d25d600196c692e7000c98f414b8006052a099c003026525be00192ee92d7000ca924969800659024b3c0032859257e001962a92b7000cad649578006372a4a7c0032761253600193929297000c97d493d80064d22490c0032371247600192189237000c905491780063cc247ec00311f92446001925a921b000c8c1460b80064722304c0032295181600191488c07000c8a6402b800600aa2f5c0030c150da68f181e283bf1ba42c8852882130bec45587ff23f9023e04789e103c20f340ef810904920d647db41df8212023c126801d049200544e383691386252c92c893d06ba244404281de86d3023c12489c70212078400e80150bd605044f08363122202141e681df80de3b5a084c08f03be04240f083bf13c904260ef802704a2023c08483690bd718242fb86050bfe271c0a0959c86d3023c1b189e08213077c0138251011e07841cd824d003a092400a83bd138e24444b89573028208cc4ea893d010a278403781090f7e190c47f421187c25dbc01b92a483bf009c128808f049a09244e3957313aa252c92c893d13c212bc2bb900482830934124836924b1023e0ef808f004e0784011824b002a0ec40a0890d019a0844128891b143e25ec14180bb1e250846011801503be023c0a080cd0492092c1ba41df811e009c12680230492092c00a894b24b2077c1288211003e03342f5891712ee02ec78841df804e092c50181df143e0a0c7e7835f1451077e013891b01ba0784126802304960054301801f076a2894066897b145a077c11980bb036216cc034919d2d9117ae01382490bd50dd678889571f91084601382510492092c7db8fb306a20842047c9211296009c0f0801d0046005404281df019a0dd41d9808f0506084448e894f147a01bc1ae97d2811f0924125808f1f65077e12496710496077c4a6827312b33c444abc29f1f65023e1258fcf04e6023a490c01d002a02140f083bd079a0ec401380230492092c00a80cd1242077c4a6828304e63eca4a8d6451d752536125967492970f340f0494984a252ea4a3cf271fbe0a7c82e4929846a24a2493c5f3124d251611a90e89103185c440425f84e6097a4a1c7592c5125065858d9882830db40a0493382de5cea498c5bd2b79124e3598492925f) (q (ReplayFast.packedGroup 6 0x1b2c71d85d70a2a1b0c74e87332b5514561f18e2f004a4f543d6808b0f721b2c71d842f0bae377c3998e7d1d3a1554743947d1642153474843e39c5e00949ea8e3b118e1ee43d686cb085e022c4f085d30bae145474c8e791d123a5c1f186d30d86155474094771cde125c7298e070cce0a7c3d947cf858a1ede1d882928f6737bc467943e8eef15cc6a2447d8ae634a41288d728117022c71743739c321384454887a804b278471c83731c1e14ec1b98e0f1bee38dc22d802500a2278471c8e4113f21cdc29c96551c5d0dce6fb8e3708b6278471c811f06e611f4296946d1496390223ecdf7004a38dc0c583731c5e00c408f845b00a238d4516810125161f8c3fd85e31476290a1b9cdf7006238dc22d8025031601444d08e3527861fec3fe88770fc24f8451e422781ea12ec48040e1902e389a04fc9e11c72174c2eb9486804b38dc6fb8e2b100228fc0128a51147e293c2ea809f178e061c707409f88b628fc527805113c238e43d982270ba6175c5188a2f1c82383c717852d0e1e0c3c182818729660f8451d8a2d17aa38b41ca8e2717822f344b0924900961fec3fe87c31ab62e7c1b986170f9e03843f081b30eee11f43db809f11f528c64f08e390a6e3902012ce2b100228c42b98a3f149e17542eb857d177600941fe84f726f9009651f805113c238e45288a2f1c8214b41828e35145a389c01287fa94a30c447204a4f84560884b254a3f80a2278471c822b0baa08840f191e3034614ec720480180a2278471c822b0baa088440081e323c6068c29c80511002078c3998e3b0baa478c11582210346051c4f08e390a5e047c51c8a3f1c5d237e23586330cb9200671588010606047c4fc845b00a2278471c85391472389c7178033296e493c43588270ae64f12400c9f9149e1bc42a280511c1e38d40188187020228b43fd8801104e237c1f3945b0a9a38c4b958e3a949f1bc44f08e390a5e51b41e6831c9497389c7078e2f030e205a522c5f30cb9290616292289473278471c8e350a5e383a51ac4d1290528c622d8051045617541108ba5034605246a28a298ae6078a510c4d122dd26864f0852b1c71205e30c8a308fc701449f087e30fce1ffc43a93c307f2185c70f443d88e62e92127d46d1c9d014621e80508117278429b8e3880a338fc1278e3700a238ec4f08e390a6e38bc2298613146a00e41fc886f11a238b44fb86c309721a441d5869480a338dc4d0824f13c238e440b85370bae0144a6f808b1c6a38c471f8e2f0876281430b8039281126865108051102e527432b8e22902f28d412740519bee38dc40b8e3b08be093c02882771342278471c853b0a6e383c4c787e710ea23647174817849e205c17489e11c7208ac2ea82210ba6175c713879f0b9214ec29b8e3f1c6e068c717937d095a131c71991d71bfd093e720824f1c59195e02c9454849f28e43698a21102e0ba44f08e3905fa389c707810f0cae38bc30c824f1c76030c6ff81fd2b7638dc0ce87331bee52dc71f88710ee251c2127c6571c5e0bf470788171c4e288471b8a4110d621dc5148e230c6a0cc4a2a922f001e093a520c619102e389c51082e913c238e42eb94b71bee00f4a6f819d1c3638c40fe843b2ede37fa514c2fd1c6e28e432b8e2f1c1e175c514824f29be38c421d8a049453003c01e8a291c6253dc502424f9bee28e432b8e2f05fa383c40b8e270116288412782e913c238e43d982271c6e52dc43a87e7147e386c2e681fd0b9629047118331245251bc9934a419bfe37dc22a803313c21edc07a84bb162e4a6c58a4a3f9bee52dc43a87e710d621dc22a8033045605ec9098a3d140a1edc7188dff28ea28a251ec6551476013420bd4ab082d195e17e86571c1d28e671a808b93c238e4289852d0a5e022a51bd46d1cbd28ce01082969443093c7154817902e0bcc1788a351c81232e2238a1c90fb2a142b98a8a902f10f471647eb801e3bb23dbc04b01ea01da32bc9e10a7238e221ec24f079a38aa127ce3713c238e4127852d087a205c51d85d704ea09cc71d8e351bee1534a6f8e30887b205c1ae834f0456175411085d7087a06945dd84fd150910f621e824f902e0d7c1a8834f045617543db85d30bae232c08f8a39147a0e6c32b8ddb1bca360461f834b0fd6093c409883d244a34bc1628b230a1e379a32bc8cb146e28cc01e82e9069e205c1af89e11c7238dc51c8e1b0a7214bc5108e351c5e28ec43e8656947b0d3c3d6822107b928ee71a854d0ca928e64f08e390f5a08840ff83dc9467205c6fb82730caa278471c88cb0a5e38d41af835d069e08ac2ea82211c6e06a49f748179466232c4f08e391c82205c32a852f1c6a175471b854d0e6e32ba51bca211c4d28ce40b89e11c7214b41a7822b0baa088451a811f034a38dc71a8655031228ca51ac9e11c7214ec7074a338a9a2d5240bc817069e08ac71b8221034a27662ea96789197390417d8e0e902f38dc1a787b70456093c1a5843d13c238e429788cb1c6a390439b8c5f102e21f46fd4817887a28847138e4105f238b4174932706fa389440b89d91bfd21f611582210bae05ec0d494df1c6210ec502887d242d232e21e8a2105d2195e71d873b023e030c4f08e390a5e0d3c3db822b049e0d2c1108e351bfe389c02081fd021e386c171817b0352519c2fd8e2f23d6114c32b8e311196) (ReplayFast.packedGroup 6 0x5b42440c02529c921ee012910890830094bc04801804a562a001c02500051ff601288408ff70094b7246b9804a1ae23f1c0251cc91eee0128e548267009409947b9804a57ea3d9c0252d9d1eb601296ca8ea300948924657804a490a2ebc02522f5175601294928ba700949004555804a469228ac025261512ce012936c890300944904115804a045220dc025122d10660128d6687df009498d43e3804a4a421e1c02522d10c9601288d6859f009491642cd804a240a12bc0252365093e0129160848b00948af410b804a042a116c0250f750846012822c83a306bc3a78d5482630094b6794e082130f0c09840fd807a3742070c03b010903167f883231f85030e01281e529c9027e2788c0c8117310c4dd405181fa073409740258bae278471c802501160fc40628051016a00dc06194df1c7e383c718852f087222048f78e33140621aca3b92d522a25d5471240519bfe022c02886171c7d0146045809f1c76113c06287e307e621c44558a391c1e01444f08e391c6e14ec72086d327b1027e04580250bae537c04f84391c61027e2eb802529be027c04580e100b21f8c7188e3307e61384435915327f2510c71240e18bae0094a6f8e231c62027c04587e31c660fcc8cc8e18818b022c06280390a2a03843fe83f510d6454404f94770a26175c01283ef29be0fc47128a031c7e37fc9d382a525a9038604580e10972128c74240e1811603142eb802507de537c28a803900a20fd4435887510ee209c40180e11d0239d49e18a050ea2398472286571cb103862eb802507de537c0708e310116031401c851507ea21ac413915310ee153427082112a95038604580390a2a0fd4435915310ee0fbc2eb802529be39e42708e1927f23924b758e52818b03142eb802507de537c28a808b007201444f08e3901c2091430b91ef10d621dc8a9824f021214b473b8e7f09c2386433582110902391c0e8800b23ba396c19887fb1446398a084c24f011600e428a824523de21ac06280e11d0e3a440848a36849f022c01c8515048a47bc43788d110d6454430b80c501c211d404f824f0966383412ad18f122a4e9a127c9e11c7214b471a4245818a278471c8e9d0a5a3a32084c0ff018a175c01283ef29be39f4270851500a221dc8f391531c3208447268109059908462f485e70421074607f85d7004a0fbca6f8e770a2a014443b91e71c320b34723810986424772070c08b13c238e425c84a30ffa3a742968e7e818b022c08480c50972128c3fe80e113e5042637883e2818b03144f880e18116186428a803907f221c44558875100621ac8f380510daa205c07f88a7059e58fc3808e170afa24a2062c08b0c32145401c83f910d6454c2eb802507de537c2ea85d3018a04240e882450cda0384127809f1c01093e2ea85d313e64fe44f184e11435038604586190a2a00e41fc8871115621ac8f383ef0c8603841f080510daa205c07f841b2c7e1c0440887bf04ae23b20e8c0c50116186428a803907f221c44558875100621ac8f3805113c2074436a881701fe229c167870104623522108c481000e10620e8c9ed0213022c30c851500720fe443888ab10ea200c435882707de190c070802500d2014408086d322ea593c94581092a9658fc118876d11fd03161f780c5049e0844192876d03a20952192c08b0c32145401c83f910e222ac02889f90e0109562eb802529be022c712947713e6220471842118486022c30c851500720fe443888ab10ea200c43591e701c2014436a881701fe106c4538325059e1c0411883c904aa073497f8211287a218a127c0c5049d074604586190a2a00e41fc8875100621ac413887107de190c070802500d2014408086d322ea4a2caa5963f0212074447f424f8116186428a803907f221ac8f386f10bae00941f794df00a20f8c2aa88810f66477419094c713e651dc1278e50818b022c30c851500720fe443788d110ea1fb404a918f053e143c06243ef811600e471d87e31b6e21bc46883ef28ee027c04586131c4a37fc71f86558d86463a1f7ce33011600e471d87e31b6e21bc468886d0fa621d44018613118e145408f83e100a2278471c87b90ca61eb432a82431c7e27dc34883ef1c6e39042be852d14591eb63d687b99c761b0c71f47ad8f721eb4365808b007238ec3f18db710ea200c4358877118e14541f8802500a2175c70c84e11c4610646e280012942135a3fec08b097612e404f8e0a8fc3184c1fc40e181c2145404580390fc20fd23fdc9e11c723a642968e888fc7022c25c8e3e8fc312842eb8ca081c3038443a8803011600e408f805113c238e4720852d145a05ec4ec8e368f673914a3b8e4281c3145404586f10baa0f8c71b8e352cf251b40bd80e08aab022c378851500a239e41f18e7728da395c36a88170afa58fa28ac08b004a17542eb843708721134a2f8e78885f1b8ca1d43e38116047c1f88b8a84572c74110cdc709fa2c4a045ce371c5e278471c83e309a2009411585d504421454045855508ce14e45d281a5276e0094217854d1cf6380c70a917d1cd1155604583e31c5e1ee43d685d71c761b2c39983fd26cd022e28a8e2f13c238e41f184cb004a10bc04587b90f5a17542eb8e7d1d3a3a1c220854d09c2368c2338e3b0d961b0c6ec45159c5e278471c852b1c690f8e1f18e2f004a4f543d6808b0f72))) (q (ReplayFast.packedGroup 6 0x30923a8c241236e480c3a84e398cfe17aa71bc4870cfd38d605682969c6714842b44e3187fa1512717c5d5238538b692e93a49c5701040d34e2797262f4c5e882ff1739389630c963b20c136061cc875f1b01388e30d87ad0e251d4631a87509bdb1eb43d9854494c7298c11647c18d121f02620cded0b7216bc620407d88aa01f270fd78d22fd385e31996d49c2b08b46d1c2571b45384e33f89789c2304f4015499f933e116c2268ef89c1f1d7c1cc4e0d8f5e3832425c84b0ff90e1e1c385992f4937e633d8df89c1b19fc6b04e0b8422381e08987e29c071d94a8c4e01a97e558c81b4dff807653f447d4dfb8f720352697c0191a5d20060f587b91002003c0684df9870a0a4a6fbc48910fd227611c889c9913322464f8c2517bd37d67b687351ee137be05d8c0a9bcf0ff42364de59aea0bfc6dd4ddf920610ca6edc00f29fa278a6e9c9e304d11e263c187889ba335841164dcba01a3f9417a8f7e9b8b1be48064db7859e09ba6d9c22d059e35841374dab867208b2004c20d0011368e3af85ea9b334c3439285ea9b2b16e46044d879f16566482a407ba70a01ea6c0c7630bd52e7e5cf8eb703123c0a3c4c789045935ce79e87331e81359e9b093829acb23b42184d618e4e1c8c2f54d5b854a009c14483830c0a084243ed3f110f935560e285a69a93010ca354d45852e18041734b11a3a62c4269fc67904592c462838b109a5f00840bc4d29a3ee08b2692c22d073214543954cf18a2a4502425c38304210c8e191884a9887310c67890e50e6e436a678c7350e76437a677c23d0405325686490be98eb030405f8a9888af3db422b8f509887424c8478733211530960d7894497cb02943fc8290979b028c0664bc783c21f244b5878e977718f4bec4b9f831606147d64b8badce49c24a6c72902ee1ee44a64b2384de25cc590c60904211f7e112821f040d177e2ef8ec308ba40aa2efc44f08a23b3a0fcc1f903da084203cc033009601e203ec1870a32477c03e407980f253743ef85df28412c7611e8858962f1c2418f4b0f833e065c3dc4b0b833e065c1084b0386624fa257fc2fb203d2be63dc80d095ef25cc1084a6b821e00aa52fc1b10e9a355252ec0552acd296e305878c94b325f427c4a3b8c0a4632411c8232b0d28debd081e293ff02bc10849fda56a293a48cc97d0b4121ee17d9054906f044c0bc4823904613f467747d5a7524ff23bbc6030ad10f963bb81e2848f02bc05585d684871c6451b4053a376127a024c46729be29640248059048e14dc295853927aa1344265805713fe21ec2de801b0032172c0e4891900a6090c1f28fa920d2445c52e910287cb5ca481c4243a9be4f542508467221a44147b4844109c2525c67780bb15fd014e52d8a5f00a63f04790903308820dca029c3e506e20404029903b1f7a3c748be8243006a025c80887d5070620dc90a8fd49233414c7c59035207e014c824487b94b2119c1f1824101191f8e28a82e28d731b1caea44f98cf2127a123c61d08ce29640468a6b0d921b1c43d819f13fa091c2a194df00ae27fc00d803f0cc25d3431885290cae16742554247a9be296402b8467011a21ec4ff819f13fa29ac36386c900b2015400d80190c3a00fc33096d30c621ae412387e30afd091e30e86610c625b4cba685310d8e1b24585870f0aaa0b8c1e682990f261d64581849f09f2091c48c8af714762b5a57bc39d1fce0b2c80b901108823492123ca4f14723a4c1234a3994722b0248cc9190506078c3bb907720ea161483c44f995ee143427c8af895ef2bdc27e8d8692330e7448c4b0b86da1c4a35cc05900aa006416186b90cae2a7e1c7829690f7119c52c803f0c3a1984b69974d14d61b2402b805500324f542ea808d10f6136424f8759011a09041ee865729fa0e1c26c859f0ecd29be55784fd192929b6536850d2c2d29b658484fd1b5529ae233866294d319ac1f286150da6465c8ca4a678eb20722532c5d50cc1298e4be813094c3462c94a946080a75ca4335810107ca3f0c7919055012e00d4369861500a5297e81f903d208e3efc8188a5d8882153408086d327ea281252dcf871f163e24b948f848eef15e43bb4a5988ce188a52bc7cd0ba9295678b900703aa3dfa529cf1d20720a7c7ea4a519fba3c9414f9058949f343c67b857319e1292e2dc85af1849290e0e181bf005528fe30e84672e0600fcb5349ffadaa27fa4fbc50d2bf1033e020819303321ee44fb80cf03ca0f8a51ec0af093928ee2868d1e947314346664a3784a20d648b3457f82d60842225d795089615fa518c135028a24ba4d4c9a91f0128be4bc879891ef0b441d888f6945b489c26b4a1b8a3a5782501c51d0b7a4ea23e0c1b10f820ebc2d9933f25861c6a4ffc61d08ce19824fcc37d231527de00a87b90082252c06749f382da06924f8c92f058527b615a969c93c7018402e821093c308948ea91370d6613ca4ecc033097627fa4dec611229d26ee02b8055078526be17a94c6910300f444047918eb60ed43c849a181de4a5a4cbc57d0f8a554c8b59794931b02b4108496d8e9e0e9cb904939847e06ec1d98202924308444b98880922b245448bc9170316061c7bf49179d7e06247584915ac863b2a012c0251271240e01289bc91ff00946b048fb804a25b2476c0251319235e0128996918f00944d748a9804a) (q (ReplayFast.packedGroup 6 0x2cac27e8de0a39353c41ab8ce2a38b00e494751c186ae3612320c6ad0c8146e61248337124146ce63d9799193946c6ba48b5096fb0d8c5be51ad98d60d845a751ab98a633dc3268cf4a34f2e242ba8d5ea34b34fc24b519d8a8a1524a5a858f28f54666b049197822e044c108519583c64654635864d1a8d465632896b4a31b34fc24e4c8586a22e521a9c4af06a632128c2cc5f2a062d128bdc1e322f60d8c8c1ca790a1e2e227dec7cb1f7934fe33a8d3ea2fb52bc49685c9254145ee554850f18e537768e98ddca2eb141c2828ab89ab35d8c80d4ae79ab2143c27d8ae6a2d72474ba35169821e58b28b3ca8909f62a0a8b0cccf18aa0d745b34b7d86b22df25daca810a1e2ed28afcd530a1e2b927b1c4c1094e3d8a8a7d10f2d39453643e85092a5d3eae7b581d31f55452e2fc85f10c0228b28a4c727255d451e8628798a24b0c6c88cd5931259445e39387291ac2121c21a47f18bce1fc2887d36122b941a633d934320d20a5a76ec0371db918ae3158d00a21b1c640ad933aa2131ed43d886ef12ad441e6818b670aee33f2882ce3316d529162fd8a44a207176480349e993d231143288be6954330e427e8aa0a1ef54ac654850f2a5543d64ab84f2a1e3328c2878ab0a1df30cc27d8c2ca1db47e416750e9af0a3462873cfe91f060bc480743018a8a0c7408d83010a51439610e82028ea34b543a849d988a227624ddc019137519563078654844f1144113428785e60a1a4bbc1e112ed04ce11e8132a1bf576ca7645658c761592339c4390ce5014601a8050934b16dc4d249278c02249a16cc75f05b1435611a91b094371d8450d4a3f947e012220ac6e308291e463e587908f3f0c143cf46fb899e1bea796c6eb1e592136232970c86ef0dc41bb400d909a0032340c60f0d0115be119856e8c331864b9850d3895e5e1a755ceab25e143461e4939c8efb1efc3be50cf8e524efa864c23d2d6d259e0f08966a0f313c4a8b4dc7a0f213f46e3857d175d41e6540857d1625342e59e83631a1541ae83c910720d6027488750c580224a02861d3ab01e142a656484fd19f54226681857319f93dbeb3490fb09763dba251c4b9094642a283ec4b91ecd408e844907ca0433f24b1e8f789cf739ec7ed4fbba0463eec810809d1fa538e600a8e38a1830c6c85fd3d70a89235e05488d6a17702a405685d6a17315142a485c10a513a0674084d6a133135c24f908f8b7a13724e5c01113953fce1798ff2a11707844a58cee9c5b38b4330409981321a4a844c4b7097a4272843c5f90032471a2c9c5d10b2615124b7d5b712dd258e3d9856a92a7258c2be857912a539267248bb6a10b59e43cc856b084a547a83ed0b109724262653d0330cfd0b6616c8392991731b46538c7d19160bfc6524135826a069283bc2d707213a4e7499016a0df1c2c488506987160c72826c6010cf6394411650478c0615aa71cc9111c7111f62bc847ca08b02b414c50418a820454a574e539ca6152281ec5910a8910b6b6d86332a8a10b26cccd99045924a61d38928a0771ac4b3d5033815e1262818ce1505cd40964f191c69fef196c2f5405380a617aa7f0c25119953f7e2dc8d1c9c7f15f471f4fdd8eb6393a7dfcd0909ee340a7dec75904593ece765962f20a13eb6af9878e9f535d743654fa39d8209cc7dc4f9f9ff6406c13c8ec09f2b3fec7dc82752035384e3d78e12828b051409a802a9f1b47345274f879d324b5a7bbc55f08d53dc622683f29edb15fc1bf92589ed33cf426090ae9ecf185cb4b86949dc747947714f5f9c66563c015848f0bd53d66a7796329b6336c47ac4f5d859e09aa7adca2919a53d6697189109ea3545c319959708653d3e2fc86010e56095a49bc9372ae536e674e81a29497292c61585b11b713d3664f85b917bd0a6e792829b1fb93cee11180b30c113cdeb7384349e6b16742a34f31adce38aa796c38d022e0b9a78ec6270fe13c4e098853e9df334bc1084a3d838a28f277bc31d26de0b9a776c7c3256d367e8e68c969ae311c4af14d27803210d2649cc931ae2349a6cdcd9b0ae6367a3f8c6130fe13b7601c8f0a9daf3f949e290029dab1c943204e3382e238ca0ffc5d103fe151275dc2751f753ade35896829d3b018c0b684349d331ea4a244e97899a4712748cebb053a3b02747d6a31fbd3a36b318ec69d130c24a544e87ad223ca414d8fe09d0b130428847f18fe2194a741c73b2cd93a0624f859709b938ae71589689cff1334a414e7d87fa4df273dcfc3206a027481f4e7980860ff406a4e19884a00aa452c57d114919ce251809d8ce60272464cfcf053a3fea270cfb3053a3ee204ec09d09c2232470c4d7184a235c2222c6050056042c0d24441888a116c2208ec49cef46b429c84d89ceb19ec1494e6f974a385c3304959acea00a413989592ce139b62f58d610a2a571a734cf2909524112441c67b04591446270943311061442733cf3b2c71399678b82a11ff5398e0f1857d1701382e1c48e0a9cc309e44a34e5f82ee1ca4108838f0459397663b8b5d06c232f272dd05104f23b2a72cd64d2cc20a840904e5782da1caa72ac5630a89394e0ef85449ca318c43954e4f8f921e3a726c7ad0a2a0c72724cbb917320bfc5c74e478f725162722cd6124d1390e114821f0349390605694f29c7f1c544524e3b957601c464e4c258176) (ReplayFast.packedGroup 6 0x1a143bd83e91d7e01b42ba87050a7614f429a900b1ffa400c34583fb10d6209c9e28fe51cd6043cab083268ef71a14be4877b0d0921ee1fe93208ef70fa475f806f0cbe1f2c80592ed0d162c4a342c57d07d23afc037927516590fa698e979322f64c74985877b0cbe1a145ad8a0f2f922cbc1d4887b25362d548f982ed202e3fc41da878b07d22d3294dc7cb2e7a1ca4aa2917f1c3e155c3ad82bd045947ce8f98f8a87d30fa4bd48b56a3e72cbc21b85350e0a14ec29e91f31d96412482790271fe216c42db8033291d47ce0878e6b2ac24ea48f990d890f75f2443d931a941f4a6c72e4685a63a1dec1b0865f253a5f245f483a9024a4c7c2828437202e3e2c1da878b0a6a14f4735904f20a641248138ff10b621a14507531f86c25f245f4812526374154177928f1f163fc41da931aa53b4a7472e531d8ef6401298dd4911c36291420284728ef71dec32f92f526334bdc987c5052ef51dee97d96790cbe1dec985968521ed4c2e9858b5b06aa2d2a985c36106a54bee0f1857d16914b06298846a8ef7197c96096790f964bec8e185d5248a1e043bd52fba5821f2cbe492ed2ef6141497ad75f19714bb62e483fd0f1a1e5429f95c102225db40a9967500224d0a960d28925da15f45ac8b5d0df24b02976ccb9258749d465e52c18d1242da95fc0a5256f0ae4afa52a5a4ea2d7294ccc5d252b143c553528d9fb60a7480b526799aa143c560525b96da143c53a4e619cc200a291fc9e3259d3ec628784f122cd3b9629a91729c7714c42394ba1a6623f1a5bfd1a91f6d2d3e29e8472946f176429d90068cbf3b9432f8b9f0cbe591c51b8b7f1d9638ec9524a37a57e197e32f8a3703c640141b1928d16fd197e32f92b72009197e32f8b4f174a2e8496184af06be0d4494c9267172a45cc295852f058a0d7c3318bd12c02193c17c82f71f612e8632f8b4f16fe48fc5d58a7f201a1be45d685c90a0e2e8291fcb7f1d7e254e2be923e8cbf197c4a98b9f98d6143455449538cbe591c4a9930b2009254eb238b7f2009197e5a7895316fe496c51b865f25f62e7cba6878b2541496e2578b7f06be0d445ca925b252a3b2a92dd5351749254e5a79005174a254c29692f91f8e198cb69974d2542186c36486c70efe36628d6d2ed155d2d3e5a78ee59eb246148024b4f969e4bd48d68ee525824bec92d8b4f25ea3b948d692c125f64c2e95283612603143455d52fb9f8e197c16295172c054b065d29647146e4a649338fc7095e0d7c7cf82c525f22f4417b85350c9e3e3a772d1ad25ea4b0477251ada5f62dfe8d684af17560d7c5bf52fb969e4bd48028ba52c8e28dc7e392f90a6a24545d5835f22054be68b991450ace15a431e9528a5eb2d3c30d86610c661104331974d169e4a842fb861b1222198431885550c661f2492e92f50baa1e048028b9f235a3e8cbe4835f06ba493297ad647146e440caf1835106be35da977d5a30881197e765827904e641447e1861b0cbd4bb62878c9aa5d35d5c76552e58c661102962d73d04d2545c13581752da94b0e22d8ebe969f2d3c8028b4f22054b0675f845f20114afeb239004a51b143453c525ba51a2aa25a7d25b25322d3c25792b714f214345bf52b7895e0d7c7658bab252b01cc5454b4fa4b64a6494a925b25323b2c71d8b4f254b14345394e3b86c238ea8c2d185095e2dbc1af8b5ea35b46b464e529da1a64a6e3449052a5332e94b238a3724ce12bc1a8835f172a578c8bf817722e65514b9195c313f254c41bf83d307dd4a565548c6b251b2d240388eca920f241c765528397261a245cb525ba5064a34941925b225a40145d29647201a3fec80382fd0ee60ea41ce8f7f021e4a5494382c502a65cf4022820d0a7d4a5675f8663058e40247e388d308be0ad46c58dbf263230a2941d2951eb24a3c9415295a52a28dc0f1917b2f122e7e3e683dd043a319c162973d250e5b4c86e916d24365414967834b173e1c9c74884e1086609cc2208c6aa52b4a3cb2384af06be2a2c5d580731da60be47605291822e0e5a947d01705f24152946ca3720094a1e3e68c3ca5072d7c2578c4ca503465c1724b9face22e7c5a4526daa2a5342935d3a9041a5c3a530ca612d3a5172933cba52c8e28dcb9e8c85895e0d7c64252638fc608340878542a4b75d5c75f4d97873e0eb46cb524f92ae13b2923cf2903a63e42921c50f1575163e2a2858f0a91490682a8ff1135e3e2a91cd21f09e14676496919c8b2b137426b859509f148b622c844d2055482e9058432a1ff16bc5e550dda0a648b47914f57a1ba1b0c86d4f53874a3bb2696d7351a593786283887c9a5b3d5c87f84c11ea52b666968ad8963f37840fac4fb0a1e2c7a0f4c03d03ea07a447f511388ce1512254c4a9222548b61509016a1e7412436d8ff09d0f43cc74352259e4a176479152198d8640aa7f4d02f05e63fa24d4d7a31351485620e8d4ca41f3f4478c93a72039329e20e8ca72b19482e8fc88eca4030b0c8fec6bb2c1521061528027021600ac42084d50a5e477a8f6d44109e147ae20f91e3890e17aa49ac4fd1269439611190e4a3c315f45dfd1670a1e2efa6fdc03b218a03422d2c97d0b49035606a8d2f1bf507de0fb81eb0421477ebc89516a0d3029483451d58f6a38328e9c5ef250d319e0f18b7d03c6319c1ad8b48a3a30b94ae887ba9bc3)))) (q (q (ReplayFast.packedGroup 6 0x49d68be91e19192402a8bec25300fa45f40fd917b060e0c4c331843700da3afc8f984a1058e5164a8280a71f62152c8bf807f2d9a59c4771963b00664644438889f23c216027d8cfb12a5d47ce0fd80d2a2fb094c189806d00fa59d415f96711e2e3afc8068fb70c2a012c8bd82271dc53996732900a8e070894161406d922e01f43818fc7201601b47cf90ff9cca0a747e78869056a221c2fc8d7104d501b603e87032016094c2bd8fc70afa0ba418983071d7e01b437e937722fa43fc7fe900d299e3f9215fc2b507620f541e98df927ce577415f822d0686212a6c5cba518524be41d1852f0f22362a381c703122d468e8cb82e6946f10141fe91a322051c0e51b807d0afa402c3818ebf00de2cb43448b28a307545c235517da9b21a246eb4703948a1bf4381517b8a72440a880c3b1052143fe29983fd20f34be45d24f098a664a9c97c91df1cdb11c45d24e5d856a0ee2708c3b925f20ad42979675124b029c26948db80823842381c253063e0c5c08787950a5e094c18b879520161c0c8b9943505cd1c0ea97868b11b51bf61df82528bc71c0c2f186fc8f8341e4938407d80fa4bd498c964680fb4bd4b3c964704a639b45ad8e5d0e6e01f4987870f07fa172404d950f165e2d5c2d8905a80fb2d6c39b92f52cf2591c5ae87c100fa4c3a3e0cb5d2e825d1430d865d12f218cc922856726ea088c289852d0a6a2d5ca3487c1165d01f61fe84a10d121f1c784809b2a1e44045978b57046a143c1d7807d1249397673692f52cf2591c12990ff261e1c3c1fe85c90136543c5978e5d16ad43fe73692a525e939b697a96792c8e094c2be8e6d031643fc987870f07fa172404d950f17d232d42d88ecca1ff5f4465e4e6d8afa4bd4b3c964704a64b0c987870f07fa172404d950f17d232d472ec5b1200d37163878b958b920efc3ca4b83a2ea43c25aac1511c212d26569857d14e9197e27e8b6887d30b141dcd73d24510d4e27e8d0884a70fa432f825307720d4c238877b1f650d4e1dc83530cbe29cc239850707fa2d421dcc25306a60fa432f8b9507722d24483835f058a29e4967932909fa2e0a5a4c25320090ee65ca825306a60fa432f90050f9a2d2498587c514e6196432d8643002a1b1c1628e6d2e7a18042838b5516a21c5c1dc88b511ca1cf437882fb05de1be49478f8b1fe239740879560877308ecb4c84fd0b562d4c24383b909a52e56129835307d2197c5ad8a8b200a241c16292cf26522df627e8bc084a70fa41298b95058a37141af8b7d2e7a0da26e2d67925f65cf49854b9586a62d6c1f4865f22f60d4c5458b950a0e2eda5cac35304a6078c5ad8351172a0fa4545865f094213f45e096851cfa5a1435786590cb61f3400a82c51cda1804249848725b6134c2e585bd2dda0334009917c9ae739f42354c6f9ae63d12129c3e90cbe094c239847118de59e420e8a8387fa3282129c25306a60fa432f8dc5150613f42838baf1c762ec2541c87d150238ec27b8a829b8b10dc6e285d909fa2c641b48e3b17052c6625086bf1d7e401c07a86c90d8e3c5c80584cf09a240047fe866b1632185c43788d10d221da437c8e232019371653c86c90d8e176480385c91c4637145464965acf229cc71d896189fa2d4a129c3530cbe2d6c545825308e611c47e38ebf2a2e09b407a84fd0a0e0aec78b8bc1176e133443f425383c60d4c5ad83e9151625844b2865f086e3afc07a806b0d921b1c2ec84fd0a0e3c5c805900717822edc26884cf08d63ff42789001083a47bc30b8b7b2a2e19ac46d886b1f6e388c5ea8253201a1bd44084353a1fe12bc1a9865f23e60d848c18aa8a3e70d4c32f90ff095e2aec8c1d2f70a0e5d228bdc47118df3f1c3bdc2c52a2d0d4e1f4865f0ef643fc257823906a60d846338aa909fa141c63797492d0a196432d864318e21c5c35787c5002a0ff4235840f2aaa225445888e32d321cf42d586f10a7e00948c1435387d21dec87f865f095e2aec0f1835309fa141c65597492d0a1abc3e686590cb600541fe917b1c461eb42e491838bd6121c269517ba51e0ff435787cd0cb2196c00a82c51cda121c96d84d3021a16f42a294611b0d43fe802877b87d21dec257967925f64c2c725c2c52e791dee2be8e4b07d21dec75f891500de1764803852f25f245cc7db8af504a20b1456e4e4b8ef6197c2be8a0e9c77005499486af083a13cc719846b01d210140154a0f957613f42838cab2ef61074970477bacf24a1443e46f789f611ac20e8b6887d30fa492d83e9230a40142be83e926bd0fee2e495c087d30fec1f491828d0b15f480243e987d212bc80283fb0afa078a1fdc3e907f61a14257835f17a11a161fd83e9200a54bc32f868517a21bdc7e388d31c764be237bc3e907f64014a9786850dee3afc32f8bd1200a54bc2a594512f922cfc05d8f1701a6128472546f797a22f4c37c900d25123f1c97c852d0a3a43fc8034685a00a15f41f48ebf00de2ca41fdc3e907f612bc1af868487f70fa480283fb0cbe3afc3bd864d2012283c80297c90ae6402c3458e4b1502034c37b4e4baf921f2c9768e4b0e1649547db46f78dee2cda725d7c90f9610dc1fe92ed1ffa470c01983f50c6621ac7258ffe941f1dec80283fb0cbe402c93a868b0ae62ee45e483fd09f611ac20e8bc28ef740141fd86858a1e2a2a1fdc57d122e) (q (ReplayFast.packedGroup 6 0x4b6c73387971c76371a404cf1701ea3afa288cf172ce2130475f90011ffe03d428847979cce4df2185c14f02a251640699163091e38e215fcfa3058a09aa06fce7709ad01f6162829080db4f5c2a1400181be094c15f87110e1e0c2c000807d011e01b47e3891510123e7c18a82d11112262497892f919ae0194443826d0a6214b410587972d7a08fca3487a7129a032c2528ca70bbe16b45d3498984a62e942398537080a51a46ed89729113493439d857311124be466b852d167a415a444cb3b075e2f22404c00101be094c15f8989174a54bc500847281bf000403e80df1f8d1a2e2b388090ad1037e8a28253057e1c24387830b000201f448a8fe3111211bc5d292f91c661474296868b1f3e0c5417380df20e51a2e1d883bd0d15222629892f91cd90c2e15f8253061622248bf80010a7a10f2444c00100fa0afc7e391450a7a14d42379078857f094c15f831f000201f47e3807d00da00046bb8d7304a60afc18b82d105923e7c0a7924d0aea062c6c5888925e2221c8be4889987e37ac4448d929b17000415f807d1f3e35cc129831705a201b46bb814f249a15ec19f81e10f96362c1638263057a08b4305840308e535de39b873b20bd35ce000807d1f8e0afc129831f228a01b400082bf00fa094c7cf8317021e3f8c784846f174a35cc97c814f0a5e14746bb9073967a1e5a784c00104a60afc7f1814f1e123a1a7f1c2b520e535de93789b0857f000403e82bf1f8d35ce2bd857d06ae35da47ec22d11da1caa345c3d507a61a2c434c0190392278a15fc00100da01f412982bf07620ef41e988fd063621a419e82d31ae61ee47f18473174a578cb9e8cd72e4609b40e483ee9fc71ee412480430056376e0328d709ae701b403e80011cc121a643493d725f215145d28a018a0a39f247ec253077a01f40368001057e0c1c47e917f174a3984784847291fb0f4c1ea83bd07620efc15f91451cc23c242378ba525f214746ed868b84de47e46db40e384920c1c020810b22fe2e2c015400184a601f4036800101c6186c32e86312b5e4954ba296711f463a446e195ed10d21a249428315122a0e2c11687cb11f9038e30d865d0c6618c492a8a452e8a198c1849671068e21a41df83b107aa1a2c2ea876726ea35ca000c06d00fa094c00080e32ce2280418f92851d2313841398e90940301f400080e32ce22914331825307620ef45008fb12a8a24cca97868b26fa39f48924fb1863652541734a0181c65d1412980010762370c1838fb1068e0d143da822914013ec603e806d0002038c12997450762370cb3888690d120b1c09e8041077e24bc16186bb03e9282629c909481c701f4036800101c63e8a47ed28306b22f52434c8690afa0d5c6c1486997a20d645c940e384a601f403686632e8a00041d8886907a60f545228959063648f47208293232e084415c82e70682551411680e31ca521a621b830712b20a4c15c80e314121cdc3ecc7d91da5038e1fe80e28003094c03680010c6a5d1443486fd22ce0c7c18b8041021e23f41638fb12d7a08fc0f2912707de09ba7d8c25324aa01b4000974122ce0c5c18f8041021e0b1c31a88fd0dfa5d1443480d31fc634dc5e6833f11ee029c1f783db045a268c8fb848d1f62062c8bece911da1459e12986fd077a094c92a916706365d14434861d148a0efc1d883d507a6034c7f182c7067e0b4c15d83ef045a24b48fb859d25f1459e0fd8253060e3f8c8bf85e3aa5e143c43e4001a4aa187433184372e8a00047439453056a5312000c2e9057e5a34014818b13a21cdca5b8bd10b2221d4438830710061f9c45585e30d12143c7c880011e813f8ea8296cc839f073c2c04fa3ace23e8c1508ea104e63c42504c2e9057e282413991e51f6a59747e5459193a25a34b2a86d513a616424e8cf2b13a23f8a071c46122ce453c27682bf212a038c29c8916a2cf00a40c580e321ff4d8416350958bb23f1676682731f893d060198076975709cc8f28fc11f961b4cb2a4a099d863a8476996771d7916467958f1b2cba3c52036c07d00da164487f8bab1e82459c84a846f141240228b3cfc71f3e402c443829d1f9d42d63098617216943fe5d5861b0cc619743198f4108d52eae2c890ff063e094a504cba90c9a2eaa2c8c59100da094c5048f4120163afc7fe845508e62ea4344870f17593d0629b9102941316440368a0924ea3afa504ca090b2201f41298fc7146e2e9497c852b220528de1fe83bd01a528262c8825300fa3f1c15f96748b2343fc036807d04a60ba451b8663086e1644b388ee30c2e28241848f7f24f63f92504c07d0b2259c45228a3721fe094c18d83b10a8a430408d95452a5e24b4345937c8b23164437ec2bd058d164612990ff24aa186c18d8a452e8a198c51b8a090dfa15242a28f2f0b220e043b34f2f84a60c6c8b485490a8a0804069892d08d6157c1ea822c946f2824036861d0cc656bc51b83fd2dce038a504d0ff00da01f412982e92cea0afcb388f171d7e3dfc7db804b1e5e3b8c30b84c708aa5cbc5044f2f80fa3c5c75f808f00da1874ba28a452e7248f487a80f522cd3a967a08ea504ee3cba87fd17d00fa3f1c94d8f9f21fe402a94ec4ed09e259ea94dd17d00fa3f1c036825306260afcb3a8ebf03f63c2493acffd08aa11cc4698baaa2fb094c8be8e6524ea4a16020814f22c5) (ReplayFast.packedGroup 6 0x7dc18a42bfa28a5b3423580191a910abe15a82bf1fc5088603e861b0002005436486c70f5a05c45d286590bd659e4129967104420c2c49983231d220c4c18483471c1a029c1578d49295e5af424580d286470b1415f430bacf259c45d284370f5a0ba48268e511d220c8c69f96bd06265b9c0698d4909a614b41dc818b06150ee676186171d923ac40808a22861709cc8f28fc11ef20404810422182e259e4000967100fa186c00a86c90d8e1eb45d286590bd6094c1108933061623241898309068e383405382af1a9252bc811848b26f90c2eb3c9671174a094c05292271a9211ac77184b926fa134c2e59505086a13c415fc8f727950886b38861b002a1b2436387ad174a19642f5843710fa0ba48268e511d7e34fc464806f20020c4c18484a71efe3f9473e80ff144a3b8a0b8c22102e201f430d80152da60afc33089790c66542c881422180020fa40b8807d0c36000400a86c90d8e1eb432c85eb0f2e38ec129870f2a8a2e8c913867b2d7a0b1496d85d304423d94b9c853d0a6e10144bd8ba712c2022c0c581891d690886bbd8227044105c600086c70d9201f430d801502e25b4c3308e6f12f23664319822909e64dd42b389410a6214b42698215814e13e20b8c001058a01f430d8001002a1b2436387ad0cb217ac3338e3b086e02d42a586f10c861afc12983b92e7a5af406984a107fa286c2358563111205c414093cb0762095c18a871505920c2c10a891712c90856b388ee30c2e0fcc438886f113e234434889170b021f1439f88e911c6206c41e8851085a13f45c8821516e910b65438a71075e308a185c5e1044e24541854171899e14b42d58a1b2e7a0ee4387854b0c3600543ae867f1c261d8c2b5815502e20b9c3a5891708591d2e25096711dc61f3c30b874a9113134c2a0855f1a7d1f3e2968ed68ebb0c8c2f0c91712c1158e069853b124a34da216cb4b14e62d1c5a68b2f16ba2cec5ab4323ace23a441898227122e0c2e5be8a8a844f0d8c1ac8a7b09fa2e4203ec2270002094c216807d2c8e5b4cba68ba5058a486c2a586c70d9200541dc973d2d7a59c4a8280d31d220f4c1df83b11f62054469b94fd091a5b9c3dc87671aca174c6cc85630c3a53d4191407d885a0004364825300fa5af4162923b2a6e4f2a03ec001044e10b403e854b0cb2196c21b86c70d920054129830b0bd636643d985152b1e25ac3ae92f906360c5c230811f029e0c8c2f0430b8002089c216807d0a9610dc36386c9002a094c300830b12d61d8c3b0867910120b141dc973d2d7a3ec4069811f027a134c297832305ce0c5c2f0c39b0f9e062c5ad8b2f16ba2d5c39b85e08f9f283c39b8ed286470ba4b388e91060e0c8c1398bab0e6e3f2a191ceb91da63b241918ebc80fb196432d86c70d92005412988890a2a17ac3e780a5209a0b4403e488986360c5c0a7898925c2034a3e7c25306161d8c4048a0108d50c2e185867e885b089c21682bf8002094cb238ba512a60afc72e88891f450afeb6986c90ba6175439487cf057d254e1f48958885b000436386c9044e0054129865b0cb2254c2f587b30a2a0c6c18b8885085a38ec97c8ba2885b10b443e48858d921b1c32d80150cb217ac28a88890ba60b14442829292a7000411389530cf619e496d85911c760fa45d149538c02000432c822704a6174c4a98e3b0e520b141358ba30cfa30fca9b831b28220a4261fc00125b6089c71d85d30e521964162826b17461b2412996bd0cb600540a88ba72ef63d94b9c853912f6492c045896103163c1c39b8a0e974f3e8c1df83b107a60a443fe80190ac64e3c2e88d0b1f892e8e01489591457062c4b0c96114e5254e30096791ca221f44a9831b067e2564b38867d25b64df405f84a71e3d254e43e842d0cfa1bbe96d85919bc24df2216c43705d23a1c014830701ea274439b85910a724892113c22700021b1c36482530dde28acb238ba51d7e2e9c1168c3f08b6254c5d1954525e205dc8b9842d2e4617fcb73804f078615225d1cba3063e0c6c1c090c0987f28d48814ba7974a00544bc87290c3a591c129845b12a62e8c18f83b121812e8e53f814f1a6e5b9c27e8ba294571bbc11380010d8e1b2400a8253086e196c32c85eb0a2a1ecc18d8317029e516406980a709420ff423591df1312152c51546ef844e000436386c904a617e4b6986ef04ae08b4404846b14022e9c72590c0974f5b4c00082530d921b1c11386010dde095c116880908d617e450084250a9634fc21b8015027a053c0a8802b01a6384425084d32a8a14bc1738a2b9456283c2be896496770f240d9856e945759c4771963b07e63f946f99002940328040a795051e6e34da500c31b21820b4c7294989829e5164a828f3690130ff4b5e80d28ddf5b4c30085f10bf21b1c36482530f5e0c2c71c80a51a9211ac44386ef0abe28ac2a246efada602946a4860104a659e48268ee31266128c9be892d013634da185c0a71a920c2c515831e861718042f885f906160abc2a4422780023994b3a86c70d921afc3cb86ef2c8e089c11683851bf24d0c462921f09e20064a2784410a21089e5d296472cea00544bc87290c1a18747f18ee31e2e113475f8fb712a6012c11346ef9cca59d436386c9002a196c32c85eb0a2a1ecc40486ef11130b146fc4809802a25e4404887c8f2f0004b3a96d30cfa))) (q (ReplayFast.packedGroup 6 0x3ce4319841d10c2197496d84dd211e4264306861b2f2e4e0c04893ab087e545c8a2826d25f245fc29783ef07a60c7a21fcee31e2e276475f432380fa198c00090e92cfe2dac52297451382094c2358633084a107432e860d0c360c8c21f91452e7e09b48bf95750e52335c2ce8041060e14bc4a6812b07b634a22cec61b04a60c7c2a4878923ee3cba21fd6711dc614147b8886110d621bc8068fcf22a62344b99876f200e133c80084fb27f10c8e0528dc311b654da157d1c916de0d645b0407d80023d645b5967f08d61074191807d00023d642358b6b083a10dcb3f86bf1e720abc430950f25b64e0c3bd843e80fb00047ac846b16d61074b3f807d06470b14b9e832280fb094c00086c90d8e2dacb3f8f59086e196c32c846b083a01f435f83b9087f59c412f866d1f9d0abe0008f5908d62dac20e86590cb610dcb3f86c90d7e270412987090bd6199c12f973f0a6a14b4444902310c1097eb38907d1dc501f635f89c1055e0294aa2807d0bd6489c333825f064747241138b6e84bf59c477184a31ecd09762ea85ea818b241c80240798c3a4952000c00104ba4374129966d00f2178406282c70762487c191425d80f200042f080c504a60b1c12e8221068e0ef412f92a70645097e1de83d307620f5416382bd0576088423991ad087e4514964917f25f2387c0bb87290b3a0fba12ec0c5058e000480285e120a6097c12e84cd064713c487b425d818a00042f0825f09420974765425f81a65f24936425da04e414412f8fc280f3031403c861d24aa5ce400090050002241c06280e3858e4d8487b4079818a198c21b800104a6038cb368323200a241c86e966d058e0a941de83b1243e3d8476590271e463f0c03c80bb0a1e2f9a071c0c504a600048028663086e0ba4765902720a6185c12e8347077a034c25088bb10d6479c06282c70cc60004129846b0c66197430d80e3120e43dc1dbc6bb076d038e23583bd2a0a0f4c1d883d5058e451415d86fd0642038c92082d3067a0cfc1f785450b3b1ee4116859d0391097616382a52e8a455491e89071f863b2c02580a5204e00cc331843708d645d487890f723de18cc04f886b0cba133c414861b209e097482a85e70fad0fa61ad8c7c818b000412980c504420fa4b3645e19cb640121f4c3e904a603143e682c52d7a5414b2b9724885b36a427e8b0687d3094c06283b98d920b14b5e9505259d0d1e9469052818b000412980c5068e1f34b5e83b91f660fa43e683c687d33ecc5578bdf01763c8a1e3d20913ed0ee616296d32cda1edc86e43b781de0b0a1a3c0c50002094c3e696bd2a0a034c250834700864a9c2688bcd22c603341db8fb32be648242d38d652c062f7c83585b119310ede3e696bd0d8e5ce4b739005120e0ee41df89f7076d0ee60958441076f3d34835434784a6000406283470f9a5af480289072a0a1b2c3578eff087e29ba1a3c7cd2d7a401448380b50d8e0d1c1cd83b1077e0edca7b8c88876f5d34a8286330866513c33095452dce186c69b8fb0868f5af41ee821f068e53dc2798a6e868f5414319944f0cc25b9c30d8d37063d03161db80c5000240144838346876f031412987cd10110316239800104a6401448386c9018a20241a3c00121ba59b412982c507625b8c54142bf87fa034a062c46b0cb2196c0008253200a241c16282bf018a59b486e88850762180451683b6818b1b24b5e86590d8e034ca8280c5086a5b9c0668d3700264492062c6c92d7a0b1432c865b0d8e551420e834707a60ec44b0823927960e6caa280d30d8e0054860950f060e34dc05387b91c2605542e98749018a31fc63c8c6317b635b41e34347ad7a005418f831707ba48ec8b4851505ce086c98185ea857f0b1423586590cb61b1c36480150002094c3d685eb057e0d1cb3690dd145a0ec41dbd6e319410d1e00082532d7a02d40699505086a5b9c2438d3710fe134c10f83dd073616f448a8b5b165e527c5ab42bf8cb2196c36486c700021eb4235841d057e59b45168ca0857f11ac20e86c904a65af42b1891512c109ce7528ea304f209cc799406d86ae35ea035c5450a92157c9a2400180d6094c03696791f8e00041a18221856a3f8c47b8293210e0a42000c00100d601b45d296791f8e11cc6a4801908e25d745c5406d80d601b411082bf25f20d1c1a1964707fa14cc1db977a868f0ad4b9e8fe2857f01ac7e382530442591c03680010bfa0afcb238403068d0ede48b850714e50d1e00a87cd058a1b2c48895a52bb90d0e7309674857f59d4515802880db01ac110806d25f214cc000806b044201b497c8e4b04a614c418f831b07624f5a036c2531f8e5514b2383fd1a92034c051814f057e0c7c18d83b729ce01b215fc14f0a6e51a2110c25304424be40358001002a147caa7891100d65c94000422180d63f1c239964682e33d949be407d802a18043908e15052d01ae03e861b0002005412982e90d921b1c3d681712cf22e9443e84370cb217ac1108797057e0c8c743802906260c240c5806b01ea3ca47858f1501fe04b43ff887123de5a3429b8e7d097a2942191c2b528a63f8c00c830b91ee0a4215fcba50cb259e44ac92270ddd088603e861b0002005436486c70f5a05c45d286590bd6094c11082bf06162024235430b802a019493895172dce03bc2788d3f222e0cfc1a180d30786) (q (ReplayFast.packedGroup 6 0x314b369675011e0a3439040c5802a00040d4816904da1a8c1e380c500f2034c3a587510e421d76bc490048ea31e044a78db705851bde1e380790e420f1c37e8001239e031403c86f72cda59d43a5873b24da417237bc3c7058e005400082410dee1aec798474ba5ee325a37ec00104da069c03c83c70d46090416390f70dfa0ed491c4721a48632e237ec149028e356c1e246a38dfa000412083dd0f561a8c0f083c700f23cc474392988d471bf41e380790002069c08f9203048246dc8e783dd119a06a43de87a7072e1a8c3908d9f068d1c86062807900021c841a346a398be317462b8bd7189e318462886a3046a1c642dc957f07bd1c860d38149011e4d6c8e9853d1d3a11ba37ec001048206a40b483dd0f561bdc13681a703c24acc49e46f7878e01e487b46ef84821f341ee43c7878e0314348c7cd2411178629e97e4878f000412081a902d21f348e780c500f23ea423883c714dd158e35796e71a6d14460b692f12daa09ba284c46109ad132662f8c4f06aa3132146c57306aa3202071c3d51bf208b2062c0c5000209040d381a902d209b416391b72d9a473cba08079051a038a062c00104da1b1c90191cf0482031403e84f3236e01e464b81a7200a05244fb83db993a31ec1aa8c6a84db087c8f440c584da1b1c36480790002069c9018241236e473c0d48155018a0f6c0a18bd687b7317c62c8573154e0b1462580dd07961f14627865b0cb2005436386c921a2316c4be8d250ba6314472881af004a58948b840c58002069c0a18001048206a41ee8659034e03141ed966c818b000412081a902ce0f748e791b70cb6196400a81a700f2480c4028149028e1f8c04783db2cea00a44af80f509921eb47948e0f078a25ac8d0887b0a725a3425c80c4899317ac216ce511a7d0f6e00a8169127a5b9c1ed8e9d08d509b6000826d2e9a1b2412091b7239e0b141ee8e511bf2174a136c6c70d92000403c91b7239e0b14826969d2b0a486c43f92db19410316652835518f9023e5148c7080fb18cc6ef407980f201f40009203048246dc0d48169011e03148a28dd326c24ee2062cfc700f301f42fb86632e9a000436386c9034e09048db91cf058a0f7472887510ba603146fc8f8d12b201e471580a703f609b451a81490a7a498c1f285d92f8509b69aa89412e0e59c40bd94f509a616ac0a48563085a0f94b1d835f1d7e2c641368ffc89033f64790829f20950a36284893c80fb000412091b7035205a403e85e12d9a0312136d65f1201097e14682c280fb000412081a902d2473c8db81a700fa05240a18f5b03ea097c7e3913f07fa14e4069900b200e42242648f1684bf00048db807d239e069c0a48f5b03ea45ec00081a7239e01f40a48241236e3d6c0fa81a902d25b344e0893d04be08a434882c684bf069c12081a904521afc3e682c50cb21b1c1ee825f08c20ff41ed929704da42a212fd671012208a421b846b1dc6097c74e86170cda21fcb73969d1e2e276476d41f586be0d44671407d80fa00048db8ba0811f0b141348fc680fb000412081a902d246dcb6681a7011e08a48e7843700fa29141638e510dde187423080452b5e4d844b482c326c602c424081f506be1cdc7d18ae706261f620fad6711cce39942888ddd0d1213643c481f48ddf000412081a902d246dcb66807d0482473c8db81a902d25b340d382c7011e08a449e869188d61426319843523fa13c405882c280fb09040d48169239e10dc0d386bf0f9a0b1432c86c707ba01e421a846b07b6282403e43db83f60afa03ec9592d3a144203cc08f035208a443f969d1e622562000c079000201f494c407987b601e42f043db800201e45a4807d21d23d6423983fd0a122182191c71d21a909ce62982538a1a2a9a03ec7cd00fa01e400085e1154e48242ce407d800201e47ac92f710c22d24b3f8b6b04a61f3416296bd258a034c13980bd180215f4598407980fa0004974807d000201e419190048773340c1b18b6686474a649af836324b501e6129800100fa01e419182c507724b3c99483db0c1b2a9c2cec4fd18ad0f6e1fe859d07b60d8c7df459da15e42a42608f3c887f0d4c56943db8cbe29d2191c77b08d501e603c800100fa094c0628c59064601f4062800125310c8e0628b4502ba317c3e282390c861b243638aa70646103c27e850718ae31549b084f309da121462580d918b65af41e595df17ad0c8e5538b4502ba317c3d0955529e2226416296bd11ee312c5eb8c5107960374ab8407980fa0c8c31a92c5058a197403c861b258a094c000807f08d610948a2917f2aea4be42b0855f258a0aec15e89c10a3a18340a8852f060e04ac8fb822d07b625344208f6f1bb90c8e03e8001018a551462f8b4529e24012113c4f301da4b3a03ec0011eb201f4230800116d659fc1fe8861044e14148744227a5e21b2471d822684db59c42608f16844f000412982c52d7a4b14069967109823efc1138f1680fb0004191807d21d259fc5b5866304a611ac319865d0c3610fc8a2826d25f255d43948cd70b3a183429784dd1a5a2182306c31f0a921e241ea8d288b3b00045b5807d0cc611acb3f90e9064610fc8a28cd70e52094caba917f067a4be4a8b82bb04da18cc32e8a450b3a053c29783c3124a034a21fc0012a8a472437b43238646000403e86632cfe2dacba2825308d6) (ReplayFast.packedGroup 6 0x3d622b7c3cb0add384e3da8e1294bf19dc82649fd93fa3d62516c5f91459112e3e2844a8b6716cc52f40c38436030a4d5c5772a99204605389aa8d4339f45d2469f8d3e1a844084f218d763c7e7838df287d72d841f582649e132bfca75912c9e0f10847084d07aada341a77fc8892d310a6e14d90189543541409e817914012a76550850f153a2a82142c095279e48441424ef7875a0ea46304ef3873e31422fac5f50f221f2c3dd4cd992e608225f7ccd90b722fba70ec0111c3904ee0a6813b00553b9e171929105c13b8e10381b7037a14a276dc7ab07b90d2648083489daf4dfc77b438b871608b276ad1ed076d18ae31585070a0a2b42634cb6b16c12f665ec8c4d074631a2444c2391111045e17182e1022e488a764c0bb199d2a5605f8a9485830b04ac24ebf8bf61c8cae34bcf8b5a2f3a75cd43910d52bfe75c82f915fe3e0217cc2f905ee3e4a75ccffb1d6b403417e8f7e9d5f020c755c0810055329e234847300b64942648cca719220e7c5f548df91be11ca50dc1e314363e6a3a5c74b2145257e4af81a89d53465c16f4b039d564bc458189369d4b405cacd8f8a9a4f349cb2644238846159a751c41f0d6e13b26a7c5731a9d383643f84ef0d6e10ca63dce0d18f6351a74fc0590c453a461128a3d09dd39de5f4857317c539be8a2929c9adb13c4a8b8d6c9cdb269c730c95710fd156e2bb871702ba52942ad4c7f9de631fa72ec90f10fd394e48784f29c9704443bb4e3ba2d2446270fc1f303ce0f8a08cc11900551ba63748566965714142838b2a9c23269c2794e0d8a1614345764e07838a16a26fbc5790af62eda6f9c02b134e37da6f5c63727b937764d3898109dd376e00a9417130136a63a891c696f73e740c38ee6800b200c002497992f24ad2464c1f111912dde6d48b7716f536a62be961492a7254c53846eb85be1bac1cb4d9f8ae6357a6ced6130a91052e0a58d649b2f1c642b981630ab6528c42a49539546254c54b49c58fd652444e24d9380de467a6c6ca950a1e302a6c5c23f12ed307620f846c8743365c62483a1183935e665e85b917d131fe63f850522510bce7fa901b05e6417a6b9cd7305fa0bd483f4d739f320bcc7d04b778ae615f45bb43ed9f7a16fc1f64d6d89de13b4076965696232c446ee4d65844a087c101438d86660cd41c684ab042134e669c8d652c1a30aa6b2c3ad073e3632653c3ad194d34a66df83ad1851349e5d582f3174e3ed413b8ff49a17406c665d0170e66407a653c3a117b93266286850b157129be0f0848521ea29bc8fc4c898a1e3102642c7c50f861f1c6f849a781d2269a640c05d09e531fe779912b1b3917d63d585f49243465c3fd426783c2082c89d9131029a4e94133892087db1ea41f6426584ca405a54ec4fb153931f62138ed496af2d5c2b54c7b8a1e2b8a63ccff51f6a09dc75e4c758dd64daa1c6c211071a4a02638d0ed238d319e74f966498c703d478c4c57a2ee49da625c7a916ad30fe0378b428e07078416c8391123a1c0a61dd14105c6059c0d14c21a9d6381c0d14bf996fa40625e4c26b1ba63cb41674bab9da6417c13b8fca974f3b4c1798ebc97473e3c17e905e84cb41247ed903f04ca3fc25d0d01327f23f425c5c545041a26a25becff320b52d8680b905505e63fc25abc7af0f6a36625a6d361228a0eda5a5c3b7228a455a5a3cb4722bd2d2680c8f8103aa3c625a3c5052f152cee8ee914508d106860a181a0920f07c457c4695920e1a52533c26b059e1d6c5334b198bde17e42fd94911c89299e13582691ba60b3c00c801b14cd2bce13c9056953f0e8c1d78d8c946702b454f438b8cf60e2c51987fa8b5325f42d44aaf8f923eb2541c4fd184129be112839094a32aec5558355155128ae39b873b1ee928a66bc84fd15e51bde37b8c528e7b1f1439e4a1b94360bec1778f9694373e9c1769082941f182c3c74a0d92060844054802a931b53ec34b44c9815226320fac4c903ea078c1ac8cca9413032c064860494031ee469b49f7821e1eea4e0c9c121f10fa665283e916a1115e22b89f71d5e114c75449f788aa117c7aa42af855e53a24ecc4931a4d270663a95789313006c078919692cb42cc85b87732161258e5e184fd15190f1e1c583c692c32a4427e8bf8874f2fd41d38ce4885305d42144959847616224a9c719114910a60768428905720aca4248839106370a4a6c6af2dcd24ce3369390924b5a342288028922f27dc5374907a30e0fda480c2291e7521a6626886918ed20d641a976e91b75d248d88b8106be2eda414c82909ad232609d81e5120600aa444c23b046a29c23dbc7b7190a319a442caa309fa30ea1dcc3b918a921a61d78bd8908319f40588a591b3120a68479382813b3ffc7e78fb7013a4002404c5b91419201630b93fb23dd1ffe5e4857317a91f66382870b0bd501ae2a2856100d51f5e17393d72ef11f3e05580f08f7b385c2f5897912c51ede9858c668f2f147c2a2405f80be5c1a251c4a3212e42721c9c0151c2a1ebc71c851507251d4600d88688e97429c39990aa8dfb193c68c468798ba31843438c548def2abc05d8bde8d470d645c743c78cf61d9a146c2cf204905a639b89d0818b14e42394079a32e0b8a000c00125e601e2047d28f200901e61e3807925321bf400082410d460f548e791b7078e01e416386f7240a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ac0a8853f1b3a0094294970f02e210d44e281bd12050546235840f058a01ac1b7893704ae12442e581fd29ae0542248c46b058a01ac1b7893704ae329c36387cd0cb6196408f834f002a38743f596ed086a05c42e884d70f7a5a745b5880e82e35c3c4be817109223742418cd271f2d203e5b08347101d1e5e0f492a2892b3bdc5eb4257802a095c3e4883085674b548c142578a8a152400a82c50f9a0f341eb849504ae0dac159977d0f2e1474932816d275a244404080830d9600ac23288d70f724ad46c58e131d1a1742159c01519ce19643638ded1ca217ac2e98a631a7e1d8496c813108ca5eb212bc06b092a1f3416282b306de433c39482571605125632d8620856701ac1b783d7079a1f342a2854919ce1b1c6f682b313520da424a85cb2172507c9bf42b3a8c20acc8c544958f9a00540358ce70d8e37b432d86590c860f5c1e682c50a8a152435f88a308d6125409885290ba247aca4a84d691473a9491a9293125a3dbc86e8cce90831f2400a883191461f064b595f28f7b4b6c3a4d69d1d0d17f6a308a612315158680c8c09199e0ebc6ab449586de0d3c00a849512fa0acc1168dd10e2a0cec19a87fd1352475424580d31d0e27345f78c508a8f0adc6ad4131826255dc29444958b82569c2a342b3a35e0cd4b8742999a9e078a0b9c6c91a7d05c63e0817309e25b8a0a8d37d21ba24fa035c0150f9a0d9c1b6817100d6053c1de823f0a9215143cb81510cb2196c363831d1dae4f5c0f68e1511f63dda0c6c719056505463e6801508d21b2c3559551213d01ae0b887cd06da0d9c16282e9069e005403586430cb2196c91483cd07ae283c14c830302a2063494980d3247634dc2b18a01179a11ac05385611b02134c2d58495068e17f48be87490f7a3ee427e8b9116a609445ba47bd89fa258c1d78b388e9301bc2be871d89fa32aa2fec5fd1f721c742be8a7314f6094453b471d95ea266456e45fd92a60ebc57d449584ca0a1c1a9c65f060315f41a9418d8532054409e801500d6196c32c87cd06da05c41e68a0f0d8e0d9c32186bf069e0c0426e908f1e3e4b6c2d5852f10823a1c143818d08ca43143bb418d802a054409e8f1f108211d4181811f141e190c174834f08d610945aa848f015e1ef46cc85eb1c1e05543a4871d12c2125432f823300de063440388a10afa46fc68a428795862b4c38c8286892b405c418819129810c060a8813d002a0db432d86c7060238444bd808b0ba234b46e3904e860305443e6836d0cb61b1c1e68659084a2d541808fbf1a5a009428e855f0bd6022c2e9867b0536218482743018a5e17444be849485330054035865b0cb21f341b68171079a283c36383670a9215143cb851d0bd6174414c929308d60c742af8e150fad0a662a485ab0c860d3c96d8a2d1a7e121c38a8e87050e197c27e88a51a110a1e50f8a7480d705c41b687cd2be611cc23485fd194e1b2c1e68e4f218a4a4c355909900d505c63e68ce702e2053c04d83bd047e15242a286c70b82009409890b9283e35920b8c7cd19ce0db41b382c5079a0f5c363830115420a1c5b58e872d3a135c0b8428786da0d9c3e683d7002a339c32c865b079a1b1c1808aa102a204f41818a0f1ede415414c9017211e4b6c78f93831fe2414c1438fda86031f341b38ded1ca20c02673c47308d2016c7d4493f96ce340c5648cfd1b26315214cc2e90d7e0054162836707ae0a647a78e150f5e530a14cc9cd1d0e297c14c493b9f4e2a42418cb6316e224ec49f8a7506462cc20c8c23700de09fc418819098a33eb42838a1f914a2b4a4e7c3a3075e363a4e6cd0517ee2b244e689cf0646339a24ace07092a36624ccc25115752656b308951053a593238ecb4517ae317c553899513323184628871d0fb505ce8ea834d045205ccb7d8a1e9d1b163c2a2801508d6067c04080831ebe3a3470884870a4e17aa746d0c3026112b62568e8c9feb17048eb4ff38042148482348ef91de2b52004d2f100110c0618e838b06013fa65b091411d493f667f4900e9f8b08b472884729f8310749274f3b802a00ac79d80cc9f7f1504188853e920f034c0208906901f078c5af880f19a53ec62e485489f5b141c53a4fa795862b3c56690d115a53e8e0db820681cb03740728aca9b2f2b0c5668d9715a52bee4a983a315f53e7e05080f08a8f3b8c2a34f9d9dee0eac5f54f538e9e3d4a7cdc3af1dd93e663d988fc9f2f31446308c4f05fe317a5eec3a9073a2f727c6c00f00363c1a7b1cf6303c51ba662586e91b312c669578b19277926fe04089be961b15cc5864f758b7216dc58a4f71953616d45524f678d62595a60ec65918393be68dd808a994f55bc65349dba6f62d0214cc299208a02a477c45ad8b5a276a7b1c57315d1232e86c908121ae431c87088cb20cd16b62da85ad164d3d5685d893c9e7b287c2354ecda8ba0e4411281309463087c1148a310349370627e85731b812bce5798ecc883f107c87a40ab815643d279dc973023928b63008a2c913b0d8444e474798961d1a6edd3e31bb5052e0f0814a9e6f12f47b1465589821952491c01512450a1e14e828688471c942114f3387664c1a63ec6b718f9097e073825e9e630ed4a1a42c18cee0b02535c24d14d50dde1cd83769e5f4214b23400d80720032591c2491645213e1ad884e84b70bd412d4e7d9f1a) (q (ReplayFast.packedGroup 6 0x1e2636cc6d2015334e57f81e298db1b0c8044b5f83c62d7c6694aa984de17ec8d1450398da140c55443399a5e1322167c7af0f520b3c19c4fa18f520cd43f14f9d8dde0b1a7cdc21f04522f5a483c229120e2be401d92d89e77312c2b34ed78b723e6a580cb070ae62c0274ac02100220a244f84901920247541a54e8d85da03fc5134e19869e00026bbc4652d4135ae05085d699a30164a124835906a4e9a0cfc3d70421046602c82490076526c74a8197033e2c3c79d8119042130763638e10961f2c3c8624c018fd6015400780c303e20f8a5ffc4cd22dd2ff601d94fd139622bc32b4bfb8336065450046fd9b321bf25fbc9e32d992fd63cc8bf39fe63862558c7a92fc509763c2877f0f5a0972402c4b91009266e11281b7133501c60388ab08e4b1c948ab4bf19b8639041024b5fa4ce2b0427e8cd116be1f143488ac10c8652046264bed87fa1abc20e846909da563c32d865923c52f7e5608ccd00e631325ebc03d03492cc61d881c891a735dc4694a9183b20b72517c88d1dad04ce01e813301092586a288b28871b08940dd8bde8267064c0994079871a01e2479c20b1a2e0b72227c6c3089e1a52308c6112f71219623a92da85bb3e745fb8a910a1a143c5fa8bff07fa2a442868bf512c223cc59886af152208ec7ce8bf717ae28bc3218c0110ca1194a5684ed08ea121424382dd17f928be9948469083a25c63e68fa885bb1abc548823b12e2190c32c865b180217ac432808308ca384451784f313422fecac2857305ba5a645f98e8d116121963e2846b000210741a78bfb0ae621925ebc6af12e216ac6b596e71a6e4d1c96c8c1d08e6450cb7d865b1806121c2f587c90f5a296a479c96117ea2f5c7d08bfb00fe1074b428c0117da11a45f887c50afa190c4794fa197ae2a447d084690c8630043e294809f432f5c548840f1b2630026b5c5ab0d5e25c47d083ff890a13546b58ea307fe25f27d0c87b18053e762838a909f331f143e18d1c9e7b3cf42394f97879a43727bbcd8b045932fe65f8fe118993d7e6648f4184a2338a789d6751dfb0f347434517806e145c9824ef3acea2dac8024ec5879a5f2275cc53b09b93a3645092de9cb3053410280430a8132c61d9926a97c72f8c2dc85b11962147465b4be397c62fac28e88089c4b02340004e15845a0cd44544c29960e02ec6144e0f85ea5322640c5c90f2109c69f48c8104e1381667a8dd78a1e2b1a6e8c013003602226d5c36d011903c602a80f080d708940354339867209aa6cfc2772b211a1e93686869b3b487c26d4d978b9e1e526cac51d0115355e3e28d569a9f01146a74d8f852a0a4433d91329b1719ec14a4d81a27648843fe4d5ba3aa0d3268bcd5b1a2e3eaa6adcfa11e8e075486c4d578f8e34626a7c61d08193516754807903761d7c57d839697cb2f940dd93ca8c6f029460640d78c6e035a031c06302f13456198807899cf43943fe90e5096528b61998a2d042131469bb8dd70d12375261dcccd19f2336c17f8ce4878f14541e3822c8dcb4e0c1c8458f8b1e51022afc55f0c761b943954c1992960692607c36b04d504d60b3813497df0d148a4926897bf38d41614bddab0a5dcc3fe4bd9a0a21b0c8294b1b9636559413b950117551bf647684328957012c37e4389866a3942057c0af071212aa04bc09708f527a64f48bdf185219346134b57acea251c13a8374960748e45a64afba4362f94300807895e755a418f41ab9c4a06aa56ec24900ca00aa550cbd917ba3bcc5eb4a9f85423b0224dc0af093529ee57990068713167c24e40ad815a465c1c48d4494c30af46d54a2d815a0e24a259280822f1b8c08b46e786d6496496b87a90dce3db41ee4a1f974e3b024e6c3891d510b668ad82d88d33185434c918722f127162ef93c729ed15864e285b50ac127166ca8d5693330f3400049539b3e078a37ecf41006650321d3c3a7153e30ac1d28c18874f0e9c67c443b94a659b421d968c886b10d48d595950df924febb2901a91b33e7443448a3873e59322cbc597206521063d487af28f24c42407d68d128e00a45298eb911b11c9696482c3076e41ea375c605127a0692308d45f299a1c9490644198832580a307c60f20ba185482f460f8c22183c83045618b6e303a20cc4191d9e112481b42d985b217aa248c6eb1875123e1508f26888f3a1c7f18e58886b317caca8c5288333bf422f84471d890fae803969320ad095e525850b188105c62d88cb2823b202c44c92cd1c0a5552035c229023a269a012c841079a095c0358015194e00948b487cd02e20dac36387e282e31f3432d865906de0cd436381519c2a27da012c257194e196c32c806b002a1f341eb86c7004a050c0ca819d06d6280423581510a7e1374696817101162fe42b041718a3a25f47cc415184ae00940ce846b00d6329c16283d702860654500836b026e051c36387cd0cb6196400a852f02a2174426b8f1f02e22d5c212848f127905c621a8019093e13e43008fc482a314bc2078143032a28043638643069e00542de970f12fa1ff42e98e8702e2384c0a88d9682e304dc0a38143002a165c1278903121e1f3a0a8ce871cba3d941f58dc11a05009612b8ca700d60b1436383d70f9a0dbc49b802501fa1064951879700aa06f47894025858a01ac1b7893704ae329c15986c707ae1f3432d8659002a) (ReplayFast.packedGroup 6 0x333c1af8d028a2f0b1c3e689cb241210dc048909d069e428c1de8ebb2cb60ecc11e81cb29fe038c28b9077100205ac0b6829906a20d7c6bd40e38526038c3fe85f90c0205ac72b4517816a2d5c28b494b810602044a58a3aa1470d3c84e90c50d46428c1d983bd23260a445ab9160a147464c26346a3858e0d3c943406d80da0d8c351406d80da2eda84fc1430905427684e93d529fe00fcb79909f010a43148519329058d428e00a8b111d321e642c8509fa7aa53fcb79834f18322c4474c92d7256a08ac1af8359250e0ef414c850715bd306660c9297058d4276b79808d27a6188c11e85f100aa0f8c89b909789de250284ad0df19aa354c3478d68a12712ec7fe5091a5b213ca846c43309d62162844c1bb0766081a7e2c7b12ea621fa4dfc00f003226fa57cc1431d5527a611e97190102020c57c89e899df33bc0dc8fc4a10f00ec0f68656983308f400a822900aa03a460c508582864322263c4c71d75420e11985b29c5700ec7154bd782da08f457b8bd7239941fe12389869ef7240ca274f0b80ee3a1a2fbc61d0a7a5b4c33086632e7217dc35686310f9209742aa822d0f023dec7858e869ef727f44794f0ba43e13622c2cf0b053e3dea0edd00120061614803417f82fe06140ed507d8752244a45ec6af117941ee83b8f169d773aec81544c7a94e41dc2639079a0ba09d47e450779e4e09d478850739f1e00e4815506b9e4e59f480d4fd39d0e341a7d7c2bd2d0530b654d84fd18593ea63e487590ba926268e8802113113e967d28cf49b3b370c6ce4fa58176309a6d1c7af1b453dde587961a9e9708c4a9e4f0f8606043c78383d71e960f647874f4b866628b4264923d056e217436497449e1f450467886c7148939267248b809e0b13242224af7847a2bda001c16b000539863788f309bef37dcb184df9a3d63982614c9732e9d27a611e897693cb0bfc62245e985fa131c3b885e8849f043c0208303049d26f69b0969d1f51089e3579361044d26be26696ee906b185c41a498f9c0a142c56848dd808a386a146c2b51bf20f4c1ea8a1b05190bde795901f05424182175c2eb05ee3df2431c04500821372380cbe70176317237bc43513d202ec37b87011851217e1b0912e8ebb234c3ae485d85823dda3d2c54d0f491f9633686948f4b4fd49e4476d89e62a723b5cf91053a3dea334cfd32059096e9dc83fd162108664d384ee839b3c147d28f0f03b23eba03ac04b039a1ccc03a41cd88be263a03ac7e5039901ce57e807300ea2a020e6c277137904be2b99698812700e41f086d501fe131c07a88dd13ca04bc3b6876b10d621c411881cd23ce22ac4d78e0f2782056c97f871910be218c42e885304321e9419680930cd2096a34cc4c70d3133761b38cdc9e0b3c140eb81d31ee53c167a581d521c51a6615086989e070ff40124eeb9dd63c143b88f0293df43ec3b890fc840708fc10146998ee218544f745e981ea17a434c5067961e464a82dc577102d325621b96a11929359eb508e00966b2cd454c47738ee63eba380c64d160903d630a870124fa237203bd21f2d3a5c3c6b3400781ea00bc3f387ed00ee001c8cd5057a8825c3c90f40998c2a026438044e189c23f22821c3371ba5339e6b28ce69fa73f4c14e900e953f172419340e3abba038a3f7cea1153e3b423d1ce871f550ac60ad825101ba01bc47387f30fde214c41e832d0f460ac27d0c35704a209f216ac5fb05aa09ba3c9c60b0f25181e0b687b90c0d300699c93e5029e300266cc4a7208516363a9858c9437089450d472581de1c925f6c01517d91b9e12086e6803b007466c40c3844a030a783c7b51f411ad602e95f0864f0ed419341bf837e41da12fc6b504bd29be2f78a6e84cf588c1334c6798ce59325c5c2e917150d26adb83489bbb00ec6ee48c98082232234ac6170d2928361258a0c93231f0c4c84cd9801e3c1a507c1e119b1017e319805e912f0784507458b8b16225c2ac4d43a5ce4b7a571cd4309fa2b8a66fc4c9052930e6671857319bd2cc68d98c6a81571274055849689ef141427b8c388633310c18c4a7f85060e8c9a64971850625423a4c74909ad18ee1de8b30886315ac2b4863b08611ade53f850f175110ae01680cd2245109e27886b709da109c215863312e20b1a826c5cb0fbd326664c91aca0970c6ca9b93d692ff46ec4bf5033814e005401d8ddb206618140fc417382e65d12822c059011140fe162836b277940de1628294a067021c9f2805500ae07e2812c5fb002a35849d2855505c9408e0338a42a0432b242868cec99ff0b742db8cfe9ddb1d342d78eec9d1f1434b134c7184f23a3c82e4c3b8f9a0b146384bcfa52600022dacc3b19ed129625285b5179d2d768108b5d190e0d6c65e5021a04247045ea502186c60d645cb4fe3807a02144dd803d218a48d4929853b1fe63ccc7f182969fe730f494387ab13e20b1a7f1d7c92c4650024b2c965212642343b790908b1b06cc2c64a17806e285a097c039025e47ec8c84fad847a06940d38fad09053f866e18e3504053f1611e801519de4dfc75792069d5708f400a82070416481c05181b700763aaa7dfc01517063c7c87b4fad802a00ec50494d49f5742a428384f71595140e2818c6a9f5313b416084ee9d773aec7fe4a1b8446212a18cc31914353e9e8cc8e929a5f1b0c80e40798a2a))) (q (ReplayFast.packedGroup 6 0x19ac3368e9729aa41d22ddc043053a53547ed40998c2a1dc435f86930132233c46a85e70daa1b4c43b88ad1d961dc481a8ff120924f2429585330a96413c7c59461097a075c2c185ba918728dc3c242d38f0a1184021801505a6225410c83bd29290b4e3c284610c3a0b4c16dcea32f5a1972169c61d00861e1423088c3099a4a9c0a7831d05a60b6c08d8e330a8617048de85f90e5605ca461c0151c223074ad74895808626ba3bfce7f0c3a5ce43bf47739f021dc43b9482da92a458c4f847858c3a1e140a78a35008642bc1868d3722c61ae4b738823101b0d1c403c5d92f5d1e1630e86630cc218c43c2861d0cc218c473f97390efe198c8578a3f146a208c2e983cd068e45f422d854306da0f341b383d7174a0c743ca97af1e5a081c28e8a4a8f0b41a42e9477fae0613b23a2c8c3105a3e8210bc2171ec21ccc66c8f0c8d4b0df46e54649847e4222323c26b1ba6544c7ae4607806e00cc75046038daa0bd4b1f40658c7e0194591428f8c02088c114860323460a3c1cb4587802a1c2438889108657196c712427f8d920d3cb5e834f058a09fc96a800084ff0b14364834f047e1edc19586c71c460054aa2827f266e3afc1a28223000228fc862841b217109fe2a990a30f75090e3bf8785045906d65d896851bed05060d7828302810416162969c816f0b741218b37186a181c617857718662a6c5f0806f181208dc9668807112a1564289880b116a20343fa955f081e057438b8983130a30b4b4c9297134216ac06c8225180a03dc1e580b70fd21f1499d81052902161c36997270c8e19246188893111e45940da85ed186e1a949dd424398661f341218643241230b2121cc33058a301461a87c5181e2f843038c2f0486304413f8069236d09fe61a87c517c2181c6178c0f18121c5c13f8744981f181c6178573186930266078c091821303e61a835917c1302661a8c0f166e2f841af8c0902921e92607d0b31869181e54d8c1f18662a6c61a8be10c0e2cdc0378c2d083a01fc94b8c050452296c608872923fd296e1b187192f2a056c1288ef48c0f2f8461992651ad6090430382c5236e473416e8c05181e296a60fc50d183d42ce1b18be084ff23ac419827e9ad72f8404092650482181c61a8c33058a30148e38d6b2f3630447e4c359246d30ce619850f153535ae1628c0505ba2f841b58a5b879a30441288f111f720a847e449798f9200942018a5a8827086c2094747802a1d1c3198978821b00f4086945929fa35aa7e5c2751f95321e3d383d507291e96120816b2961189631287a480eb09dc03a4c77997a321c1aa8c76930f00540b691cd241a069402d89cb130d42ae495918c9f3f02345fe86ee80bb01747cf44ad895a5942848c367219d40c61a3902926f93dd63fd831c9ee3005448890309e0b3a1c4d48a389b9f13cc114856c9b37394c84845719b3615c42bc8dce9d1f00546f94e6b8b9252ba70ac1991e0934962b38ba4831f2b4c0c78ac29803033c60046e98c021ba2593c0151b4634924f5c9eb0b7216c45934cb19eea3dc2457d4fd115e0f8a571ce8f15c5021ea9180868dbb1b7c36e85d2931f209caa5498999621eec01090a7232d247673291e10f0f02949a34727983a13e227bc4f721dd0dfe86e88f28227044c184878b076a5842170d14d0d41044e3c386e306120ed43c082e11c2a0b940898e6b23021b8c18483b505ca0b843c387811c2a004c1bf83d3079f23fc00042e18f1642ac30f86e306120ed417280130e4e09344ab97a900424564859891d0f0e2624170918b22e6006cb05898f022611c41e7916aa1671364206498f8e4e1e043c38e2e8e4f1b8c18483b505ca004c30f87870f020934488898f1c2a1c9c2068e9908ce0002393c2e10e4e0ff43308e98a15f28fc00050ab876a42aa541ca83153142ae371830921165254172508b8782422a853c2b70521428e91a80008c7b0cfc31e826f213b006c3fd508b8b9a1b8c11f87cb07ba0c9c182931305c941de0a18ba49b33050c10597b31d562674a129212804f0a94013891c99630ae4aee4ac5832a064c000467f8cfe36624c7c7870f0208b2383c7070e1a255a3c8c98f0a1a3812194c16b15ed063e3e28a750afa08e4190815b06b61c6419488b52d3216ac5628ad519620b742d88acf0eb226c45608125031e55ec40386f110a21e44aa0955899635f24084836e958b5a642d5832121aa16bc16e8acf037a277c5608cb105fe2b12194c71906b6056c3e2857d1016214c4729387065a0ca45534e5780f226a260cc61b0f5a17aa400c24127591f860fd81e111911a8e00a893c8a2f14dc26c44c3817e0b721bac4530fc10cee625937484030cec00041698d4605a411f83bd1bfe145c46d4169869e00541ba84c3129600842328c19047a1a8c163865b0d8e1b24762909d07660ef472b87bb1c4649640fa8169019e0804af34169acda05a4115437589860d3c046823d06ea35dc426803d13e50dd6046823d139641dc1f194252116130c16386c70d920dd428b808d047a374484e834f10020ecc1de8e570f7610ec92c8c92a0ef130c11282c70d8e13cc4a043758d46145c400823f07660dd472bc29101c64312400c3bd100135ee1be92588a2f4274a6b44c3869e0b1c943909d069e145c83c8ebb098e130c10083ea8a2f0d3c1d983bd0a2e464c1488b571003) (q (ReplayFast.packedGroup 6 0x269c01589ff10fd2bbe00a8f8d010a2c8c72e483d9e3600d47c14141907a216c0a04a3d8782148251bcbfd133127ee967895bacae1b2a491d3ab13fd12a679b84a91ee522be63f97ad12811fde35886af2aed177600c800f115d15ee006881684a71f0c129857b0fee0b742868239086e2a9c56986f90a1619443a18ad111d2140441188b91592248c51b85dc84a70d74129481d8196011a3a0c97d1b491ace3c8807f1a0d162638c8589116a214c472963505924e643a045278b964f4a1efc74f103a0f7a0d7c1af265514860f087c123e1012602484318a6e104680b80878bb24062024c0870092104480f901708624d5a208c3fd0822021c02490671f56437417b822b08631ccc80d4411810e0124218853d1886104428fc3fd0455104621885390a7a1e540438049188614cc01f81e10c46006402d80590eee3e546558cbd195e327420890cd21961dbc8634431ade610c40438049202e1bdc298808700922c443778b110b223a642b34431807e021c02486f70c3e14c429b83fd0862022402c8f95192e405a218c1e10eee00640f0938b0862159c79d821d0f5e4c44a00828f062913be112821f166e23fa043c08708c64d841fe8467007e078428f80810a424a5c27784f30d665a0c51e8b0b1f2a2e0a290c0870a3e118c9b0846703c22cdc16383d92411147e043803f0a3e4ca4042451f810e405c0f0803f08c6100c1708427ae02256c2908e10881b13b410c810f2211021e01f81e1081a2bbc21387b50f561ec404384070a3e022400c805514ba463481988ac8a3f07842068aef084e021c203861d0f561ed401f85330dee02245878f7714ba42ac0464087807e2ffc510895714ba021c2a185270a3e269c706408797fe29743da85332212021c0878deb1bb9109e2068aef007e078421393d30be25bcc0f084ed1c2246f46ed892b2a85109e01f84d1099a29744fd84ed1be6150c290842727b92bbe206861f17fe2974a124087a41a021a206c40d080e31fc01f8784881b00fc2068aef090a132c0f08a3f01125a9c02b86af2462255cae1901915fa56e483b901695fb31049c68f5695df00fc52e808893f7297443f890f267127168a78e86869347541a446e1a49e13bc37086e300d51bde18f86f6930f13344f04969868e437426894d48def310c669448f890e493a241ce87149d11de7c08ffb05da3f9a1d3d01b0633123c82e413f84820f743d586ef03c204fc18c86f7074e509409f43a784820f740f0813f06321eac37789692dce4ee218cc0111c5504fe12086ef063204fc23b8241090639f42419315074d120e18c84770dde198c4c384831acd261e18c82411c86104c0d290e510b2343c1d3448388ee09041ee87a9028614cc1d3920d149d11de18c82410dde11dc09fc00f027e0e9c241803d008a473c4e24483834e390c2098663007e216464b8e012592113475d413f827e120a23bc6ef18fe09041ee87ab03c21bdc23b4319a13e0c6237bc01912d25a9c9dc447784821bbc0f084770dd6124c9dc447784820f743d586ef03c23a1c9dc923d10fe122422243a78dde401418c824107ba1ea44658663074e4b24a7f8c98874f198ca5e431986320e9c37786630002436c4e586f7268e3d1a18cc3a704820f743d488cb192e11dc1f28001074e09041ee87a9063227ec01e898715de2ec24fdcad915fd11de3778663048204d40a481a70f4a3e5423b8b17277a0ad458382e6874f27ecb3986ef1c0a272c377866313f6090448582c7074e4d1c5188b0704422bf442c891d21ba325c83d82a120f12c1e12083dd0f4e0e5c57ec149082527ee48589fb15f92a6684d8a4e93f709041ee87a90dde242c54c88cb13f52a666a58c07075e33324c3c6ef0cc609041ee87a9121600f4b5092b5130e2bf463d89fb93f60eb454c850f184d27ee64f835f13f6401257ecd2903c5261e6218a9a919705b44c3856c86330c640a186ef0cc60c6401e96a1011201644858a9b188614f429a853b15fa232a54dca9b160d0c6612083dd0f5249a437786631216069c20989cb190e2f8469c8b311f2a48bc8e9831897c3069c0f08483007628ea229cf811ab23a4c229900e976344f4b048dd1034d2cde4878e4280eb117c03a4b23848e24f257ec08900b2198c7ca8c951e992bbe8db904525ad2b6e0b594d295b309043d28e432331290e040808314852b3e00a890f2df5130e0ca819b19bd02f605e84c29537143c6dd4a95816e2a5416e4a7b9daa0ad45a64a378b5e2b3a4f8cfaf2e4912ee25d8aee929b3eac4a6862a906b18d4111869b2eb220d410e89af91f6000241ac69b0c6a5d64712869b00c24b3c78b82b51f9e0a9421b90af1ffa20d480541f383ce07cc10849a185d20dba039c53711bd01c657e807300e22d424c2c23d02864eb24c1d1f90ba916162c28f9092235b64b6f48d589823c9a467cadb15b10a6e105808b053512a679b84a8918743fc58848ad8b4249dc95347858d5e5a9a349c2df18ea0b8a1c0c22d07021eea336c2e91cae2bfa335d66529f229ea2ddd5172cc90e4e9e985ef27b902663c280990292119c169c36d034d0266169825b01321e141fe88c3002a0b4c23080430c3a19642c8958f12f638cc978891123ae1f3406994d50726053c7ba409985a6096c461901720aa1e141fe82d308ce118421b82e920a6010c2dd80990cce) (ReplayFast.packedGroup 6 0x141c6e0408f9fd2023a390ce0b12411c7683c900a8e37087c483425d8c360972352c1b9133504ce00a81328c6f05ac5f742d983c20b622e2c2351dad107e2fd841e8b870ba478445a184362732056c21b0159092e1258f54820f041c79042d185a20d122c6c6a515fd0e060e9907a867f1f8c19f83808b130bbc17d8f7c8ac740347e5905e84eb3dfc7c782751ef113567c98ff905da372a124c2490bf609bc30086e31c8907068d1831c804700549dc84851a4607042f7840709aa158c3d885c50b4254140114563890a450cb5682252e2d070624281c1126239b420484d28a134f7400044f589ea59d2252c3cd07ff3c5c5d88f2a87bb3b2457242a385462a521c4c0bd15a6030455142a3817a0304560428398a2340a0a0c2a3197a0a0c5f4924319722aec62f80bb075e35e41628c6501ba0e2464795570282204a1c4c3ff07120f721ffd24319722aec2868c9d0a0e32941518cbd05062fa462f80bb09fa32ac1d787c3043e0904955929716b632d420e956b25750f769218cb9157613f465587cd0a0e32942868c9d058a1abc1ff969d137a0f74904887f083a2134b73822513325dd21ffd24319720a8c65e828317d22aec62f80bb09fa32ac3e68507194a143464e82c518ca1abc1d787c31af226dc7018cb50362308c95d856f102622841ff96070ebe4c342a88cae8713490c65c8abb09fa32ac3e68507194a143464e82c50d5e26dc28a838907ba0ffe3579209162e1d8c71b43ddad3a26f428492088713490c65c8abb09fa32ac35787cd0a2a143464e82c5136e5b9c1ff863724360df4b4e885d0be20f749048fc107110ffe141924319720a8c65e8be91576317c05d84fd19561abcb7393470ac60b1463283af0f8635e41ff8cb503624aec2b78155133245f40d1818116b50ffe35796e7268e2664a2e42a385461c821f6c70f1e610deead9870520dd0dde3ac85bf13610a8e55d837b15761c7462f8abb0546143464e42a3858a31943e486af15760a0c5f480bb136e1f0411682a3196a29fc64783b505590a8e2e188bc85070a0c652850715750a0e62f89b71576490c28684fd1972327465582a30f9a1abcbe49287058a154cb5e8cbd0736319464781e30e9e0a0c2e5837707fe32d42d7858d08ea21ca1bbc283250e0b141bb42a395760a8c1bdc50719490a8e55d89b7047e0f342e5931305460ff426e9369019213f4015932919550a8e9808c9c84e302d443292c6840b2444b6e8c6a83ff57ac18e41b5836a2ed20f4c7cb1e624c943c741b5950206d40f4839b076a0f045cc80b716ce02ec1628b7301ba0a0c0a08839054507a60f48b67058a2dcc0da8a8103fe1d045cc82831fa208fc9e5829319ce210419241ff816e034cbe641e996ce06d41388b81073a0ea45cc8741016d06d61388b810f9a2a045dc81b503d22d445b383ab03fe1b1c71197d5176d07fe16280690f9a5934631899d12b507a60da8bb904e22e0454081ff218a0b148c98b6707563c6405d80b7047e4a1c27a8ce703d236020ffc1b5177209c45c08b6707563b020f3c3cd1c4906d65408c1f036a09c43e686af0f5a5c2c38941b587a608145dc827117022a045b381e7016e034c05d84fd175e2edc46d86f9036a0dbc7a241e787662e645b38bb903ce16ac2e08bb303660fb438d851306f607fa1f6c74f04e22e0445088f113162eda0f3c3ed029a079c47f899887db15241bdc3cd01d908161cd8bb904e20dec1d98b990b1216ac25281bd2b4e0fb410288db079a4032102cb51047e08140a6971f11fe09fc72d420587662e645b3823f04e208144ce91d328024a845f882c516a237fc5b991c712e10fb613883ed170116263a78a81047609c45c0927907db1be45db437b87362ee49b98a81047609c45c08bb711b61e72138ca8104e20dec1cd83bf077a0ec45b38bb9016e30945cc437b84e22a045db87c506f6042438780b716ce259c05d83ed17664aec1d18fdd17310dee4aa8bb715022d441b38b8f0e320d3c5dc87c5047609c416283d716e62d9c128837b173230cc0a781570b561622619cb671863034c86e4955977209c43e68a812d7a2d9c06980b701760ebc7a347419fba422c9a942719bee30c43638271000225542328baf09e6087c6188271000225545d784652f5a4df4b808b6715021f34b5e80b70176034c5a882c507ba5cf41df806d0e825da479f427198624df4363865916a20d9c5c78955175e107403f8b6704e226f45b983cd04a21382618c7cd1502482460fc4fd175d255627e8a808e8325542d584a519ae147421193a90e82392420187110a7d1d06252874126e503b60768c1f215e13be277847081db25043578c1f09e603b4311800089df5bcc01f801518622e0c65084ef252d30c6b79803f002a30c474c8c33256a30d45868c371b8208aa620cdb10de530de59b9296986b27c44844c33802a4314042879900ae01649be834b00da4012618cb11185f5bcc87f4c2d805259d40c28584983f5bcc0004b0d961a2c4a608cc551a0633f42b98fb2981f00fc0424c09814a57f2603c5cd02861f7a602cb1104b6134a5ffc2fb1f212f86a6a91f3068d1c8e92c872329212ec61778f14966311bc7458b30962f19647fb4b078ff60c6a57ec6c71831181e369854d07cd066e0ca819b0421091e00a8218805f181c761802f1e350516123814493ff)))) (q (q (ReplayFast.packedGroup 6 0x502084c01502f618a40848ab90e0202f45f38c73075200540bd862902122f9c0a0950d19662ae43328ca882130ff42e482c7047e1f2c08497c907820dbc54f931324625a548f887bb0e161d5c3058d9d23e918a664d850d157108c63df82310fb615f434e4597801e0064130896e85630d5c158458b961215f464f806f02f64ae22adcd2d0b2e3d922acc2df0fee3aa2273d517044d139658793468897017469b44438cf628ca1e4c50d0a162a221bbd0dd1b860d1a155c0810d4509e631b93bc82bb00f40428e1f0fd5031ebb088750fda074c063800b2389047664c8785122d02f605e89d915a102f608e8d1b1a321f143598d0d0e2e02f45b68575047212844ee815d0b56172c2de969905ba344c45a88b12c3a1d340d8858b1016226442988e511423354aaa92c704f2338447b8ce912da24a49dd862914d109e60d8874d0f8a1c5c2ba823907920d6c86897952242112c42a899109ca09dc155882a82bb047468d86b31a1a346438b80bd16da05741bb84e708860d9c62e8ce10ab20b743ed85b9116a2294405885304f25e522acc4e708860d9c670811d1a3634643e286b31a1a02f45b685750472277c1de81bd109e344c45a85af025d110e1bb811d1a3634643e286b31a1a02f45b6857504723354b0e86f904a6217c16e94051336156c4d5844319e9139e1bb84e6888723a408f85af081e01a444d8d131bce1564ad392a127450dde68c80bd145e2db208ecd19017a2db451783771a26172468c80bd16da08e43598d0d002a19c4321811d19ea1174221955e823b0ff43e285750472047445a895d05ba08fc1e0931307fa4c8441f93692462134c0648f1f09f119c61bb8d130b9234643e286b31a1a1c5c05e8b6d0aea08e4a0187a1114a047c20785b105ba0f048268d07246213ca1bbcd190f8a1acc6868717017a2db42ba823902ba1f2c2e3837705ba335409283612af61bc44ea44e7817a2db43598d0d0aea40121fdc64900ba3cca05ecd19017a0fec3d28ce087f71acc686857307f633541b68a6f20090fee05e8ad10d66343468c8d570ae61c5c273834f06d63174670850d19ea19c442888e32702542431586f107f6346a338c6b31a1a15cc3388cc7139a23a444d91892d8a341a4e6c34f24ae0b249c083cd1ae5139e3598d0d1a3215cc17480bd0f4a07d4802432d9bf243d205ecad10d6634340a1814905ba3354120832d07360eb41cf8d1b19d2346446684e70ae607d45fd8a9f01790cb60a48cd50d6634341968d190ae65f9a05ec2dd1a0202f42db89cd1ed50cb63598d0d1a3215cc802832d18b929be1ac8c5c945f0d8c62e46b38d660b1a50dc35b1e9527364e685c913b3141c68049cd9a361f0c1d6823b0b56346437c9083133607446898d0d19d2280c315432d86be346205ec0bd0176340213cc27904ee0cb21eec5c90b9a0a8c57280d3058a34842e48ccf0b9a02dc2df8d5114fe34ec1da8f310a5a43742868e6305323504bdc84fd24290a8e54a82a307b91626a7389a889ab372c2c484d485074ddc14149bf86c205024bac3cd0a3708fc0de851b00ba081a464c1a9034a02045914873a46a431401f805900551f5601e8aee8bfb0ff42de92d28b3b03a42ce8507154d16762de8c5481d32a9c07485c90a0e3152074cc5b05ba08d42d58c610ba217f462c80e9258e2284458812f028103a616e8c6104e62a9c2fe8c590f8608d42d584750a1e167462e96fb01d21f54000934725b51f561a78f030de2266c0a045fd954e17f4287859d17da31722fec50d18a50c8e2dc832301765d422fac5f913b10da63ea944082a30c0c0878f0702a108666348b5e83fb4ee412d846a83f708644d380a7164101760fd81f103fa4c4c0a781e103ca050c02088fb06d202844ba89a7119201742fa8471122e26fc7d945f583f607841b480a1119201040f881fd2626269c0f2814311f6053c2fa8ae31a9211aa2fac1fb03c20da405088c9008207c40fe9313134e25d40a78873139a2d8478385f50bfa14cc12d8c570f9a1b1c1e38d4913a70d1c41145fd96c200242fe853e939b07ec0f08369014223240f8814f03ca050c47d89bf86de578c978846b07fa16421b4c87303e207940a1814f03f60784020821106de05dc3048333019201044a689bf06d22f824dfc59116c121ce0f881e5028607ec0fe814f008214f4439821103c20dbc0bb86090192029c0529031129921ce29a853d03e207940a188fb03f607f4989814f03c2010411480a112ea269c464805d0eee11ac1b79077122e3ecc33196d32e9a4ac43638873254126de0108e4a936308f409a83bd1f5a3fca258c73b028111ee258847a85a7020c169499b8ae64e04759812e92e300544df43ff8a5a01aa177c3ff13a20bbc4e94723a66a4b5a160c22505821f8c41c434b8e460d2a216c6010859259e42c95d88dcb5e5c372437b83c20dea0d7c39f035d256e1ad910c92ab1abc747463d8f5218f2498c7a71b45244611190428d4b088c35240af9a7e02ba17cc2f91d69107e2f7841e907b3b7441e439388c60e4a054c0a9214d241e0898e888b43086c50d40ad844a168200ec2250159006e00d801c8187010406148bd8bf629ba439c5ef2049093611f8a2e823b15dc08e4151849a0542098c7b3026121960ce8b188c271454610444f8c26113a42ecbf11fc120e65ee82108e83) (q (ReplayFast.packedGroup 6 0x421c11281bb1a8a1ff44d48a39019200541a383e50f3215243d787b5112a101c33f400f85320b141e6836d06d609040078011002609a400f819d032e00ec01f82ad055214865c58a388553007c01f829900761f341b685212da61b1c711861b26421d1c1544521879a0dec120836b06da1f341e6801f05320044162800f04d206740cb803b007e004c156841508a61b2c3d896890a07530c70085b486f70dec37944538d561b2a156c2c50f9a437416084151d0e4adc673969d1b160a5411696d328020ab499185031eca0f7405b83a908a5140e743969d13823c447b28c9285833a1c17b92b7052a0b04b69866d03c61ccc1d342e383c631346668cbf17be194476c42a3a43656d4b6986ca803f0a8c00f80cb008609040a393ad058a0dac007826900260a641e6836d240e4b6457d84910ff20b8c64b84099542405a171c2e308122e2c241c3e5068d10264ca974d25624a847d48e6a85c7293c7498a38803f0a8c0218241028e4eb4162836b001e09a4009801105320f343e6836d01a624ac17184151b1e007c338920b23a64ac45988e8b132a16d2171c3cd0546034c0218241028e4eb4162836b001e09a4009829906da2e2c85c850307ca5d347d942a38482051c9d68299079a1f34023840908160a8c2b082a98022003cb698a65278e1d6424e88ae8547051c023840b0026004414c82c5079a0db41b582a32da65d3414a871305c63c12151c147008e102412093ad058a0dac14c83cd06da0a8c98a800f04d200442e882a905223a1c2418fb30b390a8e1e682c506d6003c1348147008e102412093ad06da082c2db4299854600941b6836b079a148423982a3004a0db42c4940123a60dac1e685210d220a641628241032e337c743846928563a64906852d09ba3eaa2c4c3cd05461f341b5836d004a14842b0c37b0d9514863e68241002a19643638c190f5a388c19285211ca2210429693ad2f72020c6bb42a385320db416283cd0f9a0dac120801507fa162432c86c7147e11843098d9b0d26388c15181950a665ee47d5869d1d0d0a8e98a83fd002a25c44d4856105463c94201840507fa14ac2e88e07138a3eaa349c5210a6e2f1a2c4c3fd05320b141e682410d26065c3e686910d961aac2c4469385320b141e687cd04821a4434945b786fe16dc2238e7705962d222dbc2dd1822319c2db82cb20311a4e1fe84712be61b2c47686ab1d3a162666f87a285330db41e6836b0482005435983fd080a225483380d3133a507c38d94d500ba5becb8d8d990d2630a42c495cb12d23d8c28382988d670f343e6836d002a0094359870123a6500457e869108e611a474c95d901062c3c5f947018b921482359c025079a1f341b6906701a611cc33886c71c451a763fe8f4f19bd0e7e1cf8cea8ce3173490981432f65199616287cd06d6090481f89112426299a2cbc28d2cd915e6120895e8ab300ec95a9146892b2dac13243df87b20f5c03c435b966e43d2197c225043e390c47f432398fe119446142d3a2da3e02165c86911b21252138c23f0c92017491041638ab222a2084c1091976050416581630afa15cc5ac8cad048209c44f982d302920eb4639427184e205040b1857d16b215e464d8573195a05b40848cbb0596072c3e18ab904760dac1b68c8318e60bfc1d686f9191a0c8c65987010b650c8e0e389c30eca280ca2e92eb083a4572138c14102c615cc656857d16b20b2c0e5810919761f0c55c839b05a60dac1b68c8318e60bfc37c8c8d0e02141c841827119450b4e0a081630afa2d641208573195a042465d82cb0b722ae411d89f3023e0524639850707be573c6518c8d04e3280c6594163821232ec16585b90282435445988bf02c631cc1d6877d243a1d34659868704e232620b1cab9021232ec16590d5116620544d9823b136a0ba41918c8d11ee320c45a885305a62d64120835b069e05244f98cad02c6050438b88e105920cbc1d8889923123e7427e82a50a1a20aa1adc2d316b209040848cbb059643544598815116a23944298141157208ec4da89b32b6231cc191814906da32344f988f7076232b4641872f2736495a169c10919760b2c86a88b3102a22d4472880b02821f0c55c823b136a26ccb0e8c730646323447b83b119061c6442b835b1092286a165c2cb17ce05040848cbb0f862ae411d83bd0b2e2d642be850d19360b4c1b38c83109e2e0c13888b5196618a62d7895885a70b4c2cb866516b1165e1698be7047e0b2c0a7814106da27cc656857320090b4e1658be7047e053c1a796bd0f56165c5ac8629026a0b4c7df459785962f9c1a782c72d7a1eac3d483bd047e053c0a08ab9002a0d6c64185970a0e328c2e590f72d7604e4bd989fe85972f9c0a08c7305960d841aa8b591906050c3d242cb817a042465d8c730756050437c8ab905962d6444e93890a1a16bc6518c9b04e232ca165c109197631cc5f381411572050c2838ca30b961e943248c8305fe3232138c5fd21ed05c640d886704e2308a084c10916b248140848b590c521a145f3801504821a745c18a9f02e20f3400082c70102020c3758021020e43da0b8cc8d18e619c4485836b23e21e5464193d10eb20b2c0b890808d3b17245c14685828617341e08eaa8ce30ea462e41099706172408497c121a5042631483fd0b920424387866502560c342a446658d0a) (ReplayFast.packedGroup 6 0x1504269851b2706127cba281730d921c5444682c50abe11ac034880d01ef11040728141168a256c62740e581ca13f466240e581ca3e6411d80f70fe620bc472827d0e7e3d02220caa714ea2afc5618a5b15a510ee064830f0b9e4c4491884d302e63ef424f4429861e10060f0813687ff0c3c0f083110c3610a41ff846108021b8426584cd041510a6187831108ca4d84163841988ca4ca494b80e11ac90ffe18781e10c360c44182881d08d618cc46f86af0c361b2409b87ad090e0cb41ff84d287cb1dac7c0411795ce2a7458f8117177d0e0e5df836326c50cae3e683670859075e11a81d70b7234745b894031a21089e9888324805f2c442768fbd0155005e21b832b0c6a4ac41958635086e1ad400b869b2eb2389200bc017005e034c4d1802f086e28da017c32b086e497430e9321086e00bc108824107ae3892017c7c9065610dc92e861d0d8e089c7ee8383005d089e3e4832b086e497430e86c72da638d4017c02f09ce089c2788b4d25921ca4057402f886e5b6c2ad843a802f0cac31a8769086e5b4c92e92b10d6a187400b88c508320f94017823d042210a4bad91370bfe10ee21d850d159110a625091371ec900be30e86bf086e023401789252eae1404761898d1da1106631a975904fe20d21f2c1f703f21e52195c6c707ca0004007841907ca0cac21b8429146a53dc2208a371561110621480010f121554ba682c507ae110422981c106de4a048678f5083830d9c0e0445393465192220c6332e9a08940508ddf089642441b787d7063910a64cc879488330f9421b96d3002a4b9409b43e586561f2421b96d3002a272c51f803b2d4e0f9430d813704ba29947d484f909a6464a1f2d42500aa272c0468015007618145fe879503f2268cb0d432b886e1b1c21483e508321874195932108a600044e596d308820054ba687c9128614fc2a2849d0f120664567893d0292184402a8f6d1ca1114e1f28419065610dcba68429088218740008dd10f92250c29484530f5e1e0c46581990a91114e294816d0f1a14bc1e981a4883310dc21483e50f9229943c18419086e198431987c914ca1d64b6980152e9a02ac21b86610c6622ba220c7c90c361e04532442987ca10dc3778e24883342bc26e43e587ca28fcb9c844087cb10dca8d8339801e0232171c14319dd0b0606580ef0d76041c43f81b7099e081a156d03d0b265d9c97542a9860627da149c05d17f645b213dc3391b15065603c893e826f1b2457e4117875a244a047c9032119003e00f814304820654500819d06da0a641e687cd06d6045c743800f0a7a023c09b86c71c464ac4990853b0c6634b4a7b8cec826f44f429e8e8705ba0b14171813724c2177c62988a319c904de29e82dd0a7604dc22b8eef03b25994165413798a61dd467c408f858a0db41b5826b0cca474a007c01f02860db4120819514020f3408b8e8705ba067414c836b011e0a4c00791450cca04dcac481e2826f106467b8cf9075a342a007c36d001e007c0a18241032a28041e681171d0e023c149836b0f9a0b1414c819d04f60054171813722824c9c0878cf1041a1d7c9a784910d5e568c811413796c2349c0a08c530e66117c5d38ef0811f007c0ca819d06da003c14c82c5079a0dac12080152e9a48a43638a39011e293c4118137085227fa149c36d003e050c120819514020f3408b8e87033a0a6416287cd06d60aa417182931e621e54993853916c23b3c6938fd908aa314a154c36b0f9a40ec365429385c60a4c6938bab19e20834b6b86af25dd0a4e0a082cb2ab6318213dc5f90be21804135889722820b8c8ad8830822f007c14c82c50f9a130cb698452803f0a6416283cd0f9a0db41b58241003e09ec32182a9022e1b2caf986ab2986577208bc27b022e0a6416283cd04820ab40d18293068d0ab61b5829904f6190c08b800f058a0f343e68197207e5a841569209068e138464b847d26ad0ab674c856c8527190c120816d032e24444ca8c9684f709ec08b801f06da0a6416283cd0f9a0dac1208015055224fc74996d30d8e388c12e95c50526201a154c4152332374496c427b85320db45cf836d03c6007c3788299058a0dac1a782ad1a66347c38c8251055209ec39f42a986da0aa2156c36d03c6007c378836b069e143456f8719055a1f1439f42ad86d60db456f82c515ae0944120834f11c623ac42888330e3e09f4574806927590aa63e281e2822f007c1b682990f9a0dac120811723a64ac4154841523321fdc36542a98482007c1b68117058a0dac1e68299001e28e415491d3256228e4a00801503463a4c4e596a1149e27f43bb87af0a62140a154c22902da46645278e92822f0dac1b682991472007c1e682410552293c08b82291f4d045e14c82a9149e0dac1b68a39003e0b141e687cd04821a7408b8e9285530a6400f800f079a09049d6801513965a843cc87770a5a4c4200fc01f06da0a641e687cd06d6090415682a904820dac1b683cd05320ab400f82c50f9a065c4e58dd105824372156c521147226a4752820d149e5ee4b7993ac8553437496c93ad07ca325c33686c7088d007e1b6800f05320b141e6836b0482007c4eb80d30e3653549d68d451352120c51c401f86da003c14c82c5079a1f341b58241003e1394a4a9505179a458c4aa849104d326a4571401f802a282490986572d42))) (q (ReplayFast.packedGroup 6 0x413a0e8c3fd0a82410491e8ecc83871c3c0b7c3cd0c36070c9448a450cba56bcba2816f0c6209ea0e1c36f01ca02ac1e681e100e6196409b82710e020c9411380d310820cd429b8f6f1d260f72072c0ab079a078403980e50942070c38281d1162e089c29b80d329ad09ee31981e1005d074630d80e50942070c382870f079a07841b7865d2b5e5d146b08633005d070e1e6827b01ca128403980d329ae070c03980e5094202ac0698659079a078430d85370a62074448c808b09510746055840508c2070c03980e50942034c1e681e10e122c5c3cf861b06563c2c2138faa83870c443cf80ab079a07848e181c3080a14c412d806b083d070e30d80e509420c8c0d6c8df015505ce2008a8c81cb02ac07291c30c6605cc1e6827d2e8a0ff4318861b2b5e0c040e8830511be43141ec85d507ae06b447d90991b9e178a0d6c38f0e060b1a072c3cd04fa0c140e880ab0cb20cec0f0861b12620e540e18225035a0b64140970f06220ba40b9843700e60d3c3788643026e1b242e986010cfa1c5419683671e9e152c1fe870f25b6134c05a87870b5614b4215834d050e0394bbf841900de2a5c5518949152510667618eb11dc2281a143cf8116f6061c1fa8edf1dd221ac36d898e81cb039414383af080315f459640e58afa050403780e5075e378c6c287451a610d361a6896308020ebc32f828688032ce427e8a70869b0d345388a8d150e08d420c434d91120d34422840109fa2f0c5de84198f8616ca200cb3326122ce21a6c81b0e7213f459c433b83c2497c09b430183a209f418283cd0c3618d418082b505b1074613e861b03a20a6c92a4301815605cc1fe82b285370d9c52041d184fa05cc14d9745058a0d9c05581d106220f34039864307fa1c3c19d8bed06024f2c8a54301869a0c0494984dd1d0e1674220857d1a12338c3a28cc886030c041a6c1871f021daca60857d00de0502180d17d0602110219dd7450f9a0d9cb3c832b10fa297c5b592db00de13948be41d1853609f40b980ab00e60d3c1b39745058a07443878bed067606345a9433b89fa29c453a8a8d14ee210c53e418d97222f0c5b48bc116ea06345cd41d1853605cc13e9745058a1f341b383cd00e61bc44ed86a12cf2297c216887d16ee2dac387823509a602ec27085ab04a2176c5cb8b8d075e074214dc3d904fa02ac0b98311079a078430d83fd0e121c3c58b85eb1c5e260c2de85410b36134a13ec173079a05bc13dd28904e350048e9840082df02ac1fe83cd03c201cc30d85c90f9648c498883270f263ef4b0886330c6a0dbc1a692f1043a08a40b790412b7613720b9c17326f9099e06987ee82e705cc055841d1b8d05ce0b9870f26fa4bc41b7417380e6099c9be851d0a6a14c40b980ab079a11ac9498861053626f46e3426782e61e7c03980b701560f340f0861b04ce0c442a084050d42159c2b4897b0f5e088c4d283952032273c4304267a542563c9be417381560f340f080730c3614b429b85d126fa108cac78e330ad2088c0ba85a9244e11ac4c08e8710c102ae30d86610c6218cc13d852d0ace2e9430d8661079a09c41338633011a01cca7b8663015630c467640ab84f6186c33096d3079a0784317825d0b7a09c40b980ab060a1b244c186e509ae208c1a382c5054509ee138826702e602ac188861b0cc218cc31896d3079a078403985410cc6174c13d837f01a6134c053859b093d09ee5d28df70676134c73984dc84e305cc411826701560c1430d86610c6602341e682710fde3c2c28b807084e3186c03983cd0cc218cc3188c090a6234941a3426781560c4430d86610c6618c41e684a104ce14c49d985370ace2e941bf426782e6186c330863100e6198c25080d30ba63d944108d2c8403136429b84d682e702ac182861b0cc218cc31885fb011a5b4c1e681e121ea26f41128229072258dc1bb92e8815705ccb6983cd03c2186c330862f23a6097431986310bf601cc87a924f0452198c7d4855506de38b40559611254e17da0b9c6630c3619848e9862f0c6618c4b6983cd0aaa0dbcaf18377104501ce0b980730b9a11e48e99401026e4a220b9c3cd00e6186c0b9865d03c204dc113940082e708fc039863506de09c49898557274a099c02e97b280e7186c187830503c201ccb6986610c6218cc31781730402097429685c10ace08fc1b38a57058a47e413d8a0a84030804039861b0cc20c44187820b2f661f7ca418e17047e146c820420180e6023430d866106220c3c2e596bb083105ce3318073861e0c44100820b04fa01cc10086590852180418783111aca4394105827d03c20c141748367040624e40de81b90a5a0b141488e87087605cc2b584948877186c3958e1310761262039c61b064601ca100c27d0622186c10083230cba237c021853708331a94a34420186220c3c100843b083210749609700887709f421d8311060a0c3c11f82c5133a2f942298fab0cd2371c25b96591fea5eba229c1e1008630a221dc30f04fa0c141628be507ff0d1c7d54201847e196418781e1026e180413e830505d20ffc29b81ed0a5a23ec23585f512063cf4100822909d6476c41c8591068e0992100c6c70d923f140fc85d3040223f21ffc659061e078409b860106225ecc77187b91a92150213ec311061e56e406480b507fa0ffc1878311069e1bc4321843b0b96) (q (ReplayFast.packedGroup 6 0x136429584d6885300f470a4423a4122502156c3d906da0dac3f141f1855a17420f2d49b0001033e06781f103ca23ea20cc0151aaa4b2ca824401802a31021fac3391f3d0fa6b44972487931cec88843c780e6009400043b9828605721c6cbfd00010e2e48d81a4870b390c5eb438387921ada1b4caed1bde02f21a6caf10b5e2baa175c47705d63dfc1788fe4868312e4b2c84b729ae416437d8f90867708f458e807c866b00fc47f4253836a094c682432b8b0620242d88bea864b1d9c1e3838506390c2e9ca87fe860350048e984970936169217acef90e250b66325864f02810abe11387a2850f1874330427d8c7e1ad213dc08b07fa292a138c5390f2909ae0878303066250c42fd826b057a0f643f1425d814a0972132c331213a50da12ed2bf1b160f64116424b86620f5c1ec8bc8844f1f3495b86ca83af0c34149409385ea024a0e8c1d1098212fc85841d19e8612f479f41c39cca1cec1d341ad8a5a15aa0c8c1431fc50636337900a831701bc62a416f80ba56ea09bc68907564072074c2b9071503967608eb105fa3b4a06fc38321ed02e68878368813b128c0538f38812b010c0684073812a01cc017861b2b5e1974ba29255000242bc1638633218a0c8c9b09099179e00ec11f838d11fd0256039802f0c361afc36486c7002a1eb404e8437162e199c06f8001218a119407284a1026e19f416282b301d209fc9a384dd02de14b40c5818d16d60b7481390531fb63c8c34a8617012a02e425d418d8d921b1c06f80e500e600bc04e8001218a03a413f934702de11943d6861b002a2c5c24781370cfa10dc25082c505661374296818b2cda24d443e418b85d2152caa2868b0eee0abc4838313005a59b4b468a530b0a0fd45138e8d10d6040443b91a920c503a600a86c90d8e1eb404e8b1700e6037c017800101ca04dc33e900501ee03a45b540f7acea47842ee80e081d300bc06f809d000201cc363846501ca1b243d6861b002a2c5c2478137058a0accaa28d3f0e2a01a4378864301d202d42679293147a03da074c073005e027406f800100d21b1c23280e50d921eb430d8015162e123c09b848b058a0accaa28441200a13740b792dd264214b4074868b076213f40c6857d1a1105be9908e22826f431426984d701c2015c02a81f9268d039607280df02de3d9436486c70f5a005430d809d005e0004232924f00e604dc0c5806d07d1062e6e39004826f039406f816f1eca0274017800108ca01cc978813703164df4802418ba18a236c162830a826f039406f802f00e604dc0c5416f813a00bc0008659143205ba0c5d675031505be00a86c90d8e1eb404e8b170cfa34fc072802f01be01cc30d816f03224014b3a8f3910c1064615787b71d0e59b418985850312535c0da416f8e5205bc1a289071d0e062c1dc8b6b1edd062e8028f39220d05be3948341123e0e6c09b900509ea2daa09bc5912cda3dbc1dc40e5805e00040398dfa81bf00bc85740c7805259b40c59674813b01cc0178e2480e700540178073018e02740d3803b0112272c51d9504813b01cc33180c7008201cc29e8015005e186c36486c72da61984000809d14ca18cc6008dd1139609747d4872709a5031e30d80c700e618cc33040c780e6031a06ad6a71f3613ca063c02f0c36035451f86b91396031c72184f30cc2198c31885d30b2a2502063c9cb1ba2186c35c8a3f002a00f40cc80891c22195c02a96d30cc2198c04e86310d923ea40638e81234903560178000818f037c84b407380e6090400a802f0c36027446687cb00022b143c0808111921c142ea824b1c72470a04ec61b02924a2436e871280e700bc0d3808308ca119c040843700e6196436380150d9230643d6802f0826390c30d8241058a1e94377923f10b211147a7842d120e038c72880b314c61504a7384a1013a3eec73d80c71f6a3a347bc40c7818e3fb47f586731f99031e7468f89143a3e12039c02f034e020c23380811c86005430d9255064656bc12081a5088a246c163882d05863a54a65402f80e60db4063861b2b5e031c944802f018e0054ba2825c805f031c33180c700e600bc1b69288805f186c0638a452e8a56bc32e86310c66035400a802e81ab01cc30d80c707fa0354944868511be139426e40d586da01ca063c00f00e502ae1a3921b21b901ce07280ab086e0f340f08073069e1bc4321816f05d20c1418880c70d7e196409b866701aa12840d68367058a0a6c0c8834721ba14dc8b1802d202e409c8298ff11f16201407f83af140d06462d5859d1f8606447af41ad844e0ff4269848b090e4e0c1a3827081ab01cc0698073079a0394618816f06220d3c378864306fe16ac06a8f6f1a0606463a18eb31dfd03561e680e502de0c4429b837e818f186c32e816f062201cc1eb80e501560f341b380c70322101429b8531084603541bf4191818e0c8c30d81ac818f186c32e81c307b238bc0b78311060a0ba403983d701ca02ac1e683fd032214b42de8983018e0d1c86e878711bd031e2508437202e031c26788df04ca0e3c47d40c7a0a6409c7918f8b0c2e031a0c8c61b0cba070c05583fd07b205bc31986312e8a56bc188830501ca0f34039834f0c860644b8793751b3a0d1c80b904f05ba32140eb419187fa15041eb834f0c86260c0e8854b248a05548278b3d13d606445f142719806) (ReplayFast.packedGroup 6 0x309c081836d06ce04ac6dd8ba91aea08c46de40f382b22c147d280bd02be351c58280231b6a0564613839b184613f46d388131142216c079953f020605846de83271b121d4c9a68a7f035e46d496f82811a5635d4164847506d645fc392416182be351c0118db502b2309c1cd8c23103623e4a9f874d131636ea0afc0f304820e6c0118db502b2309c0d883bf02920db413f89f32bdd03ce1cd80231b6a05646138ba901e602d4a868dba81e702345d48b050736008c6da8159184e06c411a953f02060f347d28f3f1c123ab4079817e82b331fc11f8103002a33d40ac8dbd07820c9cabe8d970eae1f640af8ba92a220dda0afc7570286246c1638c072b72217407580cb15ed056600a8cf5047e040c0ac8143123619246c4815f1a8e277c1b6841282bf06941b58de482b32ea411c80231b6a16bc3a6823f02062c140ac8d47029e0ef40ab95111b1218a41d288b124f2216c37881fe82b32ea40118db50b5e0eac44e8dba82ab4d4c1dd908b0f29040e63f80231b6a172c61381b1160a08ec19d8dbd0f8616ac5238a49277233d47d283af2d9226e42d989451026206440d868d0d0622843fa92c72c0e11d428986d309e234ac06e856f11ce0554081855102b206041f38daf1126223cb7f856b02ca17b42078dbb0e2a096435387330c5905660b0815902be36bc5d48d7524661e9219dcb050b923a6a011cb051d3616f4011432987fa426213fcc27128a36f2043c019213101d6b799360809b39e423940318d863c72003d01d202e0124760845b086200c4026901b082228d4b9c8006809b407c0188075202a332c026853906524062026c643203e1b4c80b80491d823e0402681010c4a404203ac0750a663e0203ac27f0062405c0248ec1023e14c480f852b203201d478c845b010d01d603a804c84ff14c4808827f202e0124760852b20321124018901f1a160ca63ca876f1b7d09fe018901700923b04808844900e614cc80f8f8100ea3c6404380072031021e2d5876f03aa1e541058c2a80eb00c430e90171442021a018c031009211c420885370a72013680f901b202e01247608f810dee01d447a8fb923b23f9a018c437202e012476084612022013413f90190a7214dc2958f81203e405401881870da604042a683e71126222c3f38879082d001e808861d202e01247608f1918c60ca4265852b138a14e480a8f81020201cc0c3901f000e224c3034329a022404c74283730d7e49547dc427f8bb2405a13cc03d137602140a18193033228020eec9e3288505a615a82cf04b9027613f823d067605a413c81bb07c60274a1286231e7102760b4833b0942027400a827f010608f413c81bb07c60cec250814327aa390c4a58329127209e413f95f3037608f40ee80a507160e6213cc1690676128413f823d0f9a0b14377839b04f2020407189fb07b64f543488ca11f561c7427a84bd29ce0faa13cc1dd04fe1bbc1e082c50f9a0cec250808f1ba2250435787bb0c6e14042da416984fe08f40a181dd02d20b1413c88c1034905a6162833b094209fc11e814303ba05a4996850714a10cee13f81dd002a0cec1c284410f9a0b1437783c10aa609e41f481691915110611e838b8f9a154c0b1438584fe08f4997433b867609fc11e8143002a0e2a19dc0ed04fe050c7bf8015067600ec4eb80d1283e5bd405280a1086e0e1404896fb1f5647847fe94e70a32401c43594af22a6402c800858308f50cee162827f047a0cec73296750f9a154c071433b84fe08f40a181dd002a2b24667823b1f5640849948083070a26b44bb8d0319fa16ac1cd8ec50ae61e74682427f867609fc3e682c5250e08fc2a990c5073637fc14884f5200a02347d58ef310c21074b80809d0a56074213fc27f06761f3416286910d9632847d7816886770234943823f1bfe4b7204dce99002a4b749b483fd013603243888bf506750fa611e814307150f6e250809c870b050c04083848677053c00a85cb0136032423484d30a821c2402d91eb2ed614944c0409d813a464c79c401d803a390418e408f88820234047833b1ba2272c22a8f9f002a0b1412089470b42106c72183da8677023422a833b08ce272c22083e888cf00f40cc8657058a16821f4ce4308260f6e3e682c50482038c14a88591e9d0cee19d808f07d23e7c1ed873516ae05021edc3db1f3e274222fc4c901e2212a1edcf9f07d2023c19d83db16ae3a0c0a043db88aa0f6c4e582c522010f6e4e58455011a0b1412083db01c60a541da940087b7110419d8f9f07d2023c5ab83da88af0b1412080e286fb0df44c444558dde0232220c3e9011e3e1c04643e993e2023e7cf8a3f07d2135c22086af2d4e00f4046841301aa18cc120808e87b70f6c2868a50888328fcb6989cb21310fa64a086af2da6023406a89410d5e5a9c01e89cb147e023400a863325622cdca5a96fa86773e7cb3a8e65051a110480483e9067602344de8e9926ae245c83d8651150602ec80292b516011106b6989cb206e59d21f4d67507d25b4c4e5903687274a5c4a0433b811a050c11e845508820cec4f9839286771154220808d2cea399414686a9128208f40a18e4308be115c42c833b098e325c7b4445f837a29ec2d0445790b215c48024455acea023473284570be2115429389c888af0234720953a88ab59d433e952c888325044de96748877))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c00d80770532390c94b84650d210a6614c801a870312dc23942db803601dc14c81a683e30e047ca41d1adce4d1a00dc01b0d2102fe43e937d06162dac05f868f1e51006e00d802f0cb601dc35787cd058a0f340e897392f5a26f444a8e87080a0f2c21391051d4a2d7c72682da83a312dc00dc01b00ee42bc0398548803742bc03b86af0036000491a90c508ca027407086c900e65eb46f6919d08ce005c0f8413d83a203b203bc7cd0d5e01dc1e687d5000101de35786cb00e6196c32c801b090e49440008151078e5ce402297ad00ee0fa444a8e87090604f410c43c78d5e1b2c00d848724a20f1a25bc0730049121e14c86ee88cf196c23b8467090e5ce426b42db86ce0f5c23b831d0cb61964728842d1e9e3dc416d9577038112c68988d81252e1e8a0c5c1b503162b22251c4dd00e20f343f79020893f135c4918e8083df0f3424f84a32a7607bc4e444a3893e4b74046449f876608fc1e0839b0772127c84a8687079a128c862940105060a5c1af84f489474254191828313e60d7c80496750c9a487c7338dcd2009127e1e6809c853f3f3414f8f14893b1f2496889fa893729846db449998fe5afc58844978a02408224acc13188e302c4f28c1a802b00547574429802a10a2247c0150ab1123600a857886b700541ad4483802a26da0fdc01503f511f600a88c888f300544394349802a0d220a2c0150289103600a840c88ef005458b4467802a123a213c015084d116600a8b3688af00545914455802a290a227c01520fd0a3e00a828e889300543744445802a25e2220c0150e0d10c600a8930883f00546d94003802a000a196c0150659106e00a8792882f005437e4411802a24021f4c01518390f9e00a8d5a87c70054375413b802a04ea1eec0151aa90f4600a8f1e8797005470843bb802a394a1d2c015134d0e6600a8c4a871b00545aa438b802a28221c2c015249d0dce00a9046867700543bb4335802a384a195c0151e5d014e00a8052861f005452c4301802a111217ac01512310b9600a8a3a85a700544874291802a231a140c01512f9071600a81c484ff00544b94259802a1e6211bc015129d08c600a848c842f005420d4215802a182a0ffc0150c1100ae00a802a83c300542f541cd8b82146a0d9c9470e6627420d7c937174906066e186771105022e1958809196d01ae250861f0a6214f429b8181002a074401781af0366003c63f8b11080a01ac20f81cd240e11c44bf820b0116003c58891b722ea29ec2dd41cd88c643fa0d9c305295106be007830f2802187c48380150a6214f463f8b11080a01ac0d78b0b08c6020474841af8c3e0c3c389853707a21eb458886bb18fe00bc29e9085240e11c417a80d70951060629b8181079a07420c0c5370c3e14c429e81e103a200bc0c081af0366345c0e688d50d861164011952f080a096c20e84268367187c298853703c200bc0c081af0a7a082c27b81b3280252a40ff84e91e762d1c1708e9283ff187c298853703c200bc0c081af03661c4c1ec87ac836714dc29e820b09ee00bc0f0861f060a1c241b3895718fe45d45958405003601ac042876d228a1dd20d7c7cd24121b2c2c38300830314dc79b8e6882cb0484260966082c7141c538415b8672198a071c4b9089d005e071801700e60dea071c01700e63a643e480170f021e2c00a8164802f05fc3e48f31058a0604321801701c6058c1a783cd0f2a2f1c4c98e4f1cea3a1cbab8b65158e314c6608ce519e608dc1e580dd036606bc1b38cdb02b63e8441787e8835f17340ff82dc82c7038c0c080170c863cc40bf87c9002a5f240d7816305ba46144a181ff215e25ac43d8f390ba633fc6818e3f036907fe7ac8ccd19ca33dc6d68cf2835f038c0c083bf178e38920b1d7c901c606041628f310d8e005c0bf87c90ed2000451f90c5246a0a443dd967513a259b4b468737254627442c284d524fd038e0c086c7058a3cc40bf87c9001e1bbc12092052f920e6c07181af02c613d44e882150b0a0bec0ff421582fe27443e489f705de07fe0f187372cd906be31a89431b51058e00786ef240a060436380171e6205fc3e48769002a1afc0008a3f035606bc4b591a102c627dc92c81f51e720f742528ffd2ede21bc46886972015058e00782410f4a06940b181f502da13547ad9004835f5d344118ccd1ba25a9c172803d09a906060c0800f0dde0e6c90282c51e6205fc00a800108ae06bc43281ff0f9248243ae843e83ff13d4b368b570962251a0d7c181001e3cc490282410f921e940b184d50eba078a0c0c181077e2aba0c0caaf030206bc2a48f3102fe1f241e983cd1332389491a90c5241207fc26a81e312863ec41ee8499042d07fe90487bb02c61ab47d795452bb106be55787c912863cc41e983cd0782000491a90c503920cd20c0caaf077e05744cc417fa9c606040bf83cd0f2906060c0817f071a1e520d0c00f06dd060600a87c1234205fe039840082cb36c4116416185e23af20afc16b051a35ec3fe415982d602740d0412b89a6085426e41039b7e162c5d640f38b965ebc8268c0c8047008c0818159184e54fc0798cf50256057c6a383a9203104ae079810302c204ac0ac80f302c22c147d2890b175233d4011953f184e040c6a383a9024a0b4c7a4416199ea05646138dbd075e03cc011953f020640620afc0f302b2) (q (ReplayFast.packedGroup 6 0x13c00040258042041477e80010042013c00d915d00aa28fc039966d13a20094b3a873704550096012804e80ab0084027801b22ba3a1c1e6804f0036008465089f116ad013e010804f007e0ce402a8f3906722504357808f009e00f46e8808d0f9a12ec0d481f507621fec18d80730d95015619c808f2041013e04480552d420e4a010c04f00420fd200fc08d003e0272010c04f0132027494984bb013602640bf804f00da196432d809d00761b1c03986c9268e458c01080a304f21e945938b070789026e0278099013a4a4c00d934701a6028c05087cd04821b2c42c86ad07fa576204cc1c10132013c58782690136464a134c4e5009d070604c81a1079a070400795f31d32013c587923501c2541c113855726d64d1a0e0c04f161e3c0c8c940998132013a0bace4d03810266017808b947e0092027c001011600bc027801b0cb6196400782c51e060e041e68043013253540ba859107fd05d60d09777219e10c42e9409589360b0a027c001079a0b140278001011600bc967922909ce0064198844b053609a2027c9990546546c162808b13325b4c90d8001001e00bc0bf8103009e3bac8be8f58809f00044cc82a3011600bc36380952dce112c0bf800f0206137c16296d3243606acbab80ab0cd20f942a28549279a013c435978f2df6454c038904d17420ebc59a4095858a022c4cc96d3243600041eb802f054606ac007817f14da4d54411809522fa02ac33484e1174a00cc1fb854b10d621dc8d4829d0c66513cafb8f7b003205d4a8283c303da152214ed0111faa0a7481c42a381160004007802f0efe0264b9c8ae303420a4caf18ea484bb0c340b74095933e02543b8825d08a21134775425d93de116c77d40959d82116c22890bc81170004045847306b6097404a833102d21f3416283cd241206bc4e94095811611cc00087cd079a482404a891684bb0004af9808b08e61f3416283cd24120a8c7ae8917132a208a04ac823012a02944ca40959046089c4ca408b858a1f340008e9924120f3412e808b012a26744a689fb132a3282045ce9900020b1412e83cd0f9a1b2c904808b047e0174021835b02fe134406487df2f660cac81d80651ae20d1c1fe882286570fac4ca832b068d0fae306877511dd0e961d296fa8117010c06991632be6134495395fd2a0a2f3420c949512aa5414af9800102fe1f341eb86cb0f721ab41e6839708ce0fac045899518050fae33597af0c190d6e007800086a73a8425a8ec682c75cb42c840c1836a058c79b80c11ee50b964e887332cd90a6666c91151e4d07de16382e5060a00043718259277201cc0fb8a31053107de00090f71a0e2efc0fb8fd321ba399415a818904e90b9612c8315005e096c17293b908e611a402d836d01c10b965888fd309ae0b84274921e84b3096403993b904b611ca170cb1122963f4a12cd3b900e614f429d8c051622137405384690fc24d1a01bc0371e2d095e35f900b28364002100c2c70f22341c2329360827b016415a828d288a3e74862411d856e10a2067cffd0002402c27c811d019e04f401f84cd07fa022452e93b8827b047406784d1099a5bcc8028a3f2be63a6404e817f04b2123c80380ed0b4e22b4299841281db09ec21b938c819f04748028a3f019e08040768a3f023a401406796f30279080625e84a7214a14dc3a5413d98fe13bc2539000819f00fc6ed80a7013a033c172832f01c2023402b82e0823b28fc12b811d01da04f4260853706a50476100850104ae0ff426596f3147e3a6495a809d200a00fc74f89cb023a19041f58401080e1e149c68a6d09161dbc02985630a7a104a12bc2010a025bcc51f825b08b24d8427996830a06132c1fe8407090a272464c835b07d64b8c12b450398fe2e0c27784c120f51406802808d181e015c02a825905c30b8441d825a84b34314b79803f147e3a6428082591bc10806733850304025bcc51f853709b213bc63f4201840203b2281d005147e234a27cc001007e13e4281801b0f09140e28f93568a035bcc01f90c504b21a8227ccc2f04b513de1fe9351003608aa0eac04329a9025e25a8096806b075401a86d889eb0ba41e241a983520eee3d28e24835331fc0d484f52a8906a663f89410d5e38941dd824102d61b5c0d444f58f9a0b144a084e7084513b60b5872289d71f144cd428f82ee0a3a274d70f0dc913264c392a6849f017412744c782863eb2172c14305c9130e0a18bfa897f1ed431e44bb801e1bba049c615012509361de824c851f08741474487828627a2124c5f30491120e9de933288cf005c61d44498be6112222fc2a10bd1113e1c581f8803f050c00f41b3836659b2058c4f101620c02213c4e907a10fa63268fde87b732244f543cb857a0cfa1e3c13f1c490e265a693b886a731bc5158df486770e2405b8d0301762c4a19ad02f05f63e0a16dc007201d05c60b888f883c31b7c3b181e08533020c04087a50482465c23f890c83ef48d4862803b179e0384a4d832f047e30f402b84b30f5225bc17340f7801238ea03bc1f72a0901b603b865b003642bc0009235218a119404e86c90d8e01cc9a392f1089211dc07b87b715e600f419d852f09ba34b40368ca081ef00041ed90051b8e02748629347229603dc1a9818e80ef05b432d801b058a1bbc12091cf034a117c04084652f724ad422783348037) (ReplayFast.packedGroup 6 0x471283c7139637440478a3f0482208c26b848501aa18ec0a489f300f9015602a80452be61f3416292091eba208c48b808f1f8d0156022801f00aa023416284bb0c6e0c1c1dd4055808a0002027c04f2cc1011602287cd002e003c02a83cd00be0b1400f83cd00423a1cb4e8dab001e019c02280252c8e2e9422384072da65ce41cc843b0acd019e00780170f9a01140128021058a135cb4e83cd1d0e01560c797571eb2208c9048f990a1a08ec3218b6519b6557467b404586ce007e02281e7001e007a029cbff20c1007e00f80450f9a005c12082c500024114323803d0775007e0298045004a128401086bf00aa019c4e5801f011e09cc38e8909149e55140fa80cf006e095c9c8898d0cce1da41e287cd14064a7a035c8911f9d01560298e2500a6015400096d31396023c12082c50d8e0a5441182732d4e00b401e89f3109a01ac045835f0a1a2b4a035ca3f004a128435f8ffd087241c449990a080ab014c02a806b0dce5e6c0ac826d011e33dc6298ccd19f20b74527835f2b6101aeba680552542014c1628067011e5b5c6298cdb198209440fa906480cf014c000405580a642bc0354053879a011602a8053008a008448b84bb011a5984090964d0542208a029c05300cd0156022869080a70114348804501325c94571804506f650048e98055004a00843588eb71ece021c00c85f3213214dc29e84d900a63a4c90381ae8133011402a802106620cf403386e301324d5c571891706be39944114087804a00848e987132802471c30f808681333a6401280210d5e1bcc8e987130d6a187c27984dd035a1422033c04500ce1a445714067808a2abc3488098808b01143bd804500aa019c046815b0d51019e00080450c660094b9c80212562135cb7886c90d8e015425d82c507ae1d2403c9573043101160128073134601cc022809915c5011602a84bb2bc6019c14386310ba61ab430e974d004a00841c284f3008a26f48988e87117a2374479409980424d5c53688230df20bda033c06709760234a7b408b8a1a2b02033d74d00aa01cc012802109ae5b4c363806b00ce02344e58dd121324bc4b538147233901ae01280212641019e02a8073004a008425d82c52bc61d2408197571dd501560d08067011e015441140678342000202ac6912e9a068403985c31472023c000404f8ee22eaa022c0252e72132cbd6402580aa003c02a8025009e0f34862801b1f56011401082271d0d009604e801b013201540458067008a0d3c01280211eca11c47d58ca104561644212809b093a088403581b2813b02640338045004a2504b238d6d01350266033886100ce02dc04e80548117011402a802103820f340558e870132022c3f7409980ce02640e080b7836a15f4bbd806f162502ae055801b1f5502ae0e0809900aa0f3400b8021009e01c43f78ccf04a633b204cc0450f9a108c02a83cd03820114010801b0132431415740998156006c02282c509060262055c01b008a0b1400b81c100ce008405f92f12a2e026604d8ca080cf019c01280212221019e02a800f00aa0f34033805f0315019e00b8099016e01541e68ec1009e10dc02a83cd0042019c86e80aa81332c5427e850d013102de1628055079a02dc02f81b51a06333c0c58cc318aa296c66e40b785d20eac564850d09fa02ac1d58d4d00363502055cced003633ea04ec3cd008a00843f78e8701174314113406780aa0f3402f84fd1591017e01090dc808b0094010805f008a14e47b28055001e0f3416280672da637dc055809c80cf017c02285390209011602f80670c3a01140a480251a9e10dc32c853305ea01540178445029e09ec0bf81b5016e0c3400d8ca100420b141b390191f56233c51483af21ba0ac40b9404580be019c6a7805508c2011401083d70116042c00783cd058a12c40a9408b80aa017c0338d4f03420f5c01286590c3a1b1c3648151044a08a435a83e7079a0adc41c406780be015401280211eca041402789412df60b4c01084a280bf057c00d8ca100be118432c808b00421b243638055005e009420280c102ca1ecc2958477088a07040b19111036a413c03385ad00de3b2a033c6c900aa00943b085a707ba174c111822500ce394453082ce8383003c02a417f804212a20b2c0c100aa00bc2a1800f02be017c045816302ca266402f816300aa00bc36486c70a2a361c0108e4d21ba2d7a0b2c025004244440da85ab003611dc0b285d30cf659b47d541658456190c02a834f1c7d030602f815f080a118436486c700aa00bc9788449034211dc06085670ad20f343d7828f0639030602a815f00be1964017852b088a003c02a815f00be118497881a10d8e1b24224801b1942022c017802500420f341268fab06fe365417b82670182061c037877302e5057e02f80252e7222ba02fc08b0d8e015401780250042011c08288af1282017cbbe83a4820b12dc02a408b80aa00bc045804e8133368400d8dc880ab00940108055003602647b28e67045642bc1e482988133015400d8ca1058a1f34012809904560d8c1ac81b51452090425d815f000205ac010808301025d1c4fd86cb0cb6104204cc055003608ac04c90050e822c3204cc05500360b144678ca10f9a01b411580010d963adcaa28fc91451009604c801b004a027681084970a0e2b1a04dc02102c902660128faa80ab))) (q (ReplayFast.packedGroup 6 0xd63b48073201202d491a80cf1efe00e430b83f910da1f4c43583e1039604940e98a5506523fec296810d051a400c7f28b45017a3edc36d864d0d0100c6468865480370fc484980b51efe00e4805861707f221bc46888750fda006c7e79675231e143c9ff401b89aa0ba42c6944c801b033c1f89093006e10dc8058031019e431491a811d200a3dfc30b803907f221ac41388711156403401a900308be3fec43788d122a6454443a8e29001a147400d857b1fca014412a8fcf051a5514825401ba00a3dfc30b803907f221ac43788d122a6454404b900100d60c6c00d8b8680d73dfc806845f1ff6185c12a806a80a30fc44fc80911499006e7bf817d0306403401c861707f221d4401805110e222ac43591e722a238a41f0831b1fca28440228aeb0c061b5470788a70126594c34f80bb0e621cb43a7801b25590036801900d1c523dfc1f88085124e148c18d8fe51aba00345c2411da00a3dfc30b803907f221ac41388711156403401a900322a60fc42a580850d9a249cb1f905b1fc902168ce80850a5100d69458e210aee4fda018c0cf07e2424c91a80371efe00e421b900b0c2e0fe4435882723ce40140399009006a14b48018101251647140e98ffb021a3f949e296190aee0c8459d80311f6d04361848557085e02461b887d11f9d00d61f89093016a3dfc01c900b0c2e0fe443a87ed200e295401a84c51f9e002c07f8a171fca10bc73240858b06025c8004037a00a033c21b803d0122402c30b9253010a016c1c08fb71ffe0fcc435887110de21dc45588d1140a04348018535201a26ec01b8f170d323fec0ae83070a5e3f944fa9006821b00f4042805b200a0ba4951879702ba0644b4a912d12ca00241854091a016033c21b861707020fcc4359153010204740868199032600f41f1847d0a7614d40489001200e076c23d43818972033a08ec1990326050c48e8e4702ca0474b3a410d821a033c21b861707e621bc46880812846115c800410d819e10dc30b83f310e222ac80690050ee23fec086838111a6078c9e083071fc90e060cc81930102033c1f882a31c8e115c26b410da01a1dbc80380cf086e185c1f98871113e05ec80282e90df21bd408684651ffe485c2979002821b40343b88ffb019e185c1f9886f11a221b43e9886b07c240243408fb7021a0a3478b86551f9d0dfe96d82a286f711a459d920086af023c1ab811086f3152c71d42098c92487a0fbd219205904ae1e096950b8e0f04be4823f03ee20fc918820906f22254065805d02563e8c1e8420987824c4491885c70f9608fc40880af04110da617d94150e6a5bda1adc4f102c90d16185841d04a50ca619180bb06510ce626b82508657172c2a0432996861a2405b4323951a1a240af42f785ee1a24011430f94f2143c06d42f78046143c58442f5886e3dfc0678a252492128415190b485c30db44d842d985b204220fbc5c90b7e1734a2080d304f61e2c743400f801e07da12cc00f04b10b4e00782e08403003c10042d1801e1252167c00f07b50b260078498858f003c1c44023801e008a162c00f07050ace00783688563003c4b042af801e2a6a08bc00f022d037e00780de8547003c1914109801e0422141c00f050507f600781fc817b003c05e429d801e301214dc00f1c4d0a66007879084b7003c12d4295801e1a1a147c00f12a50a1e007843484f7003c3154273801e3632136c00f18f5035e00780d684d3003c5a34267801e2efa12bc00f1931094e0078b1e84a3003c588424d801e2b9a123c00f234d08be0078a9c8457003c5224227801e2e0a110c00f21ed087600791548433003c6834205801e5d120fac00f2a5d079e0078dcc8383003c87541b3801e4ee20d7c00f26bd06b600793508343003c9b1418b801e198a0bfc00f0d79059600782c682bf003c544415b801e302a0acc00f1a6905460078d3c828f003c5ce4131801e2de208fc00f1af904460078bd0820b003c6c84103801e3762078c00f1afd03760078aec81b7003c5c440d5801e357a060c00f178902fe0078b92816f003c59f40ab801e2ca204ec00f1add026e0078d688133003c5e5408f801e360a045c00f188d021e0078c4480fb003c6ea406d801e354a033c00f17a5017e0078de880ab003c6f84045801e358a012cf310f960dac4544021801e2e947498205232a3c0200fc00f07060ff40da85070a0a2a2200dc0dd01b652e200bc24702221032007c025003e005c00d80210f9a1b2c3558055001e011400b802525ee007a02ac001004a007c1fe8025003e005c3e686cb0d56006c01080550436088c24f4055802e009400f80210f9a1b2c355801b008a009400f802109ae005c3e686cb0d5a0b1400d824101021f3c4b34045a18a0ca200bc05f003e00941fe8025003e008426b80170036423c03687cd058a12ec12080730d8e266423e8131032638c200bc073003e009478180250042007c85784dd0b560b1426b969d002e01b43e680730cb2196c022801b211e00041598ef3218a48d402a8329061e284c117821b043a0f4c2168e31072e0d143de811f05920b742ce88ef087e4cf41b18b6280bf007c0178f0300490156012801f004201b432c80450036431491a92af00e61b2419480f1142610b4718803d042e22040ff82d103910116012801f00424b7200fc01f008a015436380250042) (q (ReplayFast.packedGroup 6 0x3bc49780cb04a101e61d9936b0f4e05943d88a0b07f608fc03c80ef0b960942064c50f0211030649f964d1b3e058475840b78132019a05ac9150589026e57f831f008902662878076812f0ed43ad94e323e1024e28780bc80cb099c03e81b526d2172c11f8093019205949b080ef09e201943f08209076d024e03e81b525ba0b12033c07d036a02f40498099012e02dc2e58267058a007c96e84d326ba04ac03385af047e026c1e6805d058203ca04dc093013201f405e8097016e0b140da85cb003e134c09580670b5e1d34133847525ba4da411f809b008a02d406093130766051c96f8111114223c44c540c18136011411f83d1084e1eac0fd8553053502d611f81b729fa3b6c1e8409b8b96277cb5e81b70f560f4204bc2670b6206c403b80bb036a0b1400f809700ce1f0c1d7939f2576204c45092c72c0e11d428984f12e2204c406085510add025e03b80bb0b62172404b83272fb6308c0a384751a85024e03e8092812f0ea41d1804507da051a03ec50700ef057c03b8a75058a01f45388097150e16c411a809b151a0ff42e4887b2fb60c9c05a847514fa4b7c97392a8813701f45388097150e057c1d7817126c9025e0af85050127099c16285fd0369024611f81bd0b8225d400088fb246a4314148407d82be01dc162807d150e17f4133407d9516024c542871710fa01f40228091151a1be40af874d0b5e025c47c88b9025e29d410783ab103d024e03e80451516172c11f8091151a1be40498a870b5e29d41d583232236447c8718073079a447439d90b0812f024454685af0e9a01f40228a8b131629d2049c5cb037a147472c823081232a2c0af80910c9a29ca048c3c12d2a01cc2e6815514fa01f4022901b073a29d203ec07d012229d41918a8d077a08fc0a785cb13be055c0de8a7d272e2a1a048c3bd047e4d042e7957d2f921f2c386831102aa4c4409c820b2d7608540b28181019203ac015407d82be01de28281b480db17244d1870b083501160b28269049a01dc08480dd047601b4136809126c213c403f8045081e122406a81e3051e364c06d807d013604ac4858273069e0dac2d884eb1cc22c0a03ec0dd0c5222d444c807d23120562036c077049a05940368091a57a09a2036c16500da072c11a839b008a02442d88815116609b403f80d5025e078a036c24d00ee0374283806d02ca4af403b83cd02b65f2404d80450b5e05941cd83b302a21d3c049824d00020ee4136809726c201fc93c884d0de200c204bc26d160601fc3d28246812708ec03b80dc81230acc0ad8c2300890216005800080ef078c287826904da09341fe8077083a5a14a5687791c6611ac56f864300d200544cb830e80ef143c134826d049a17f457583fd010a5f6c03b85b1025609ca03bc26d04d20ff404297db08ea17242878ae90e2e3d8c12685fd15d6446c3618077116a22c447288a10e7a4b7c3788c8115c101de1368269054e01dc13940858a1e3d8c042826904da09342fe834d15d602442e5911a81232bc43a682730b8a2b02042c50f15e21a24560407d8f4a0aac8db407b881e1e8203bc5cf02564bf2035c2bd02fd015e1db8164807337f4025807a806f336482e40358ca20b62018c00b0eba006c01a82e9066a135402980310d8612e403e85451c760834b4281a0806b006c234840f0c421d74005843703c60c6c01a90271f0607dc0c481110a8a45a400a81411d7618fcacf8493034100d601a80371f263e441a086c30fe2186201bc0350c1e00e41fc8871113e00dc82a906103121b0c25c858106f201f201bc03907f221b43e98871113e22ac71086ff06d21b3c3688bd90d861b043628a23031238f441280fb0aba160201ac60f20a240ac82e8f8f20be41cc25c8a232c7e06240e780f90d9a152c49681ac80633e3c17d905e80371d7427b400d96761e94a4d400b819e402c25c801b006e003472184130102020c1f8900500e631b4234800b02ca09043d2830110b217d41bd81e72a4e5dc2005c10920120034041900b019e00dc7bf8039200a10dc01884c722c6221c48e8f1703e2002a018d00b1f9e47843f2401b806e00340bd8f7f019e0fc421b900d102e3f9400d82e90062119407b82a2806310dc01b8f7f019e00340bd900d102e3f9401c900b0c2e0fe4438889f07e2401446985810a9638ec0d6401ba01a033c01b8f7f007210dc805861707f221b43e988711156401400d900911a6516c2f386c30ca5006e21b80371efe033c006817b201a205c7f2900b0c2e4a2c80186ed05ea03e4040803907f221ac43b83f108ca0a8c7ff892d0a9614445bf400d819e00dc7bf8039086e402c30b83f910d621dc1f8800d1e2e00ec070949b065e015c02d8fb700ee3ffc2348ffb290a01cc26f82f9063e0932006d235218a033c01b8f7f086e402c05a800d003600d401881cb024a074c52a8ffb0f160ca45b84031819e00dc7bf900b007210dc30b83f910de21d41f89093200a431491a800d003601cc80480311f9e02d443687d31006002c732813d021a3edc7f2862701fe04a46368050806b033c01b8f7f201600e421b861707f221bc1f89093200a431491a800d003601cc80480311f9e0ba405a886d0fa600d40058e650d1204f40f78fb7016e189c028400b807210dc30b83f910da1f4c43a8803142e002c09486c301c61794028c57d0ca5) (ReplayFast.packedGroup 6 0x47848be8185034e028200fc01f03ca00a400f808900da14dc00981a7027e242c209813d0a622be42d182cf2f5d007e009801f06d639bc12d401f805205a41a3808907ca526c8be8187003d00a61e6809501a601b44ce80890c3e010c29b80292f92029c1248712814f0224a4d89150141025600083fd19a1022629e806d82ca087403c8021057a0aec03083cd07aa0f4c03584bf045a465c1e587fb067a0fbc0f587b900da57f479a863a80db0e1ca7e406b86361354022406181360f641eb80888053034406980a328d1004e0098061014e00a402c93470076526c0b2823d071609fc15d82108053059415d82bd00c2008400984cd005227b470c899923c20f641eb806b01121eb404a833714c2098c10886790b3e01b43b34095a28a11b416340898cda05d4022406b80e618d43368265063a0112030c9ed1e260d3c00089ed1e260d3c01485851d0e004c0b283d3057659b40c480b700b206943d2816d2d9a033c1634029802627b4035848900f23a1c1e983d5005201cc31a8165169a1ad415e826102160e34066402993da01ac009848900f23a1c061802903e6018409d4029802601ac24489ed00f23a1c1e980c302160224242802907621d441c6408980b200f49288015011100a606189ed00d601e404a82bd005102564f6806b0026122403c8e8707a6042c1ea84f3019a2b7429d88628053251c014845d09be035c4078471055e14f4172407da6c20592035c1b300fa01ac4f68095015f01e474383cd07aa3c4c02280cd021e0bba035c6750c7201aa04ac9ed00f23a1c1e6814924a6031c133407d80260ff400980791d71004e0b282bb057a004c03989ed00fa0f341ea80010f5a0164b7a85971e26251c39d809501ba0efc3c08041059a028422b87a4812b0f541e683d302ca154c1de8133008a4a040f7818c80fb059415d82bd13da3a1c05396f501a6267403c8001047e2eec1ec8095015e5d4c1034041808a12bc4df40138026029c069899d112a01f43108041079a0f645dd81651a7e463415e841f2ea6146a020c013014e0344020807d112a5bd40d38473016901f606996f50c6a081435a9137047e0844a7c8000802727b403e80131d0e0f541e989d11e26251c39a8165057a0aec08580cd077a0efc06ec33b05063ca2066cf13069e3a1c022833f05dd01f64f68f13069e0a8c000401393da3c4c1a789d11d0e161417d80450636004c31a81650d6a0f4c1ea83b1057a465c3fd84bf015e0fba009c9ed13a2161478982fb008a0d3c03e8031208a023402c801305aa06a4579407d93da251c789834f005230b4b3681a700fa44d2061c2bb02c9028603e81b480f301e414980a1018645b411f89ae8143050c1208ac5140101e603c81d7029e05245e74079829e034c03c8311172a0d9c2618041019a1394053916302ca2d2c04bc221045e099c10c8253075e0d1c8be901d00de1a24158407984f20002017c2c302c9008601081bb01464d1c00083cd0042071c0dd80792d16028c9a380010436088c50092072bfa089404b82e913523a4c1b783d9256e00bc72f843c812f00840e381bb00f25a2c1c780a3268e000410d8223140254141128045063a025c0b283d9256e0a2c388841701b9025e01081bb01464d1c00081c700f25a2c10d822314020c74017804c80f300840dd80a3268e000410d8223140257f4112807902ca02843d882c3012e13cc8a288f7008a19b401785df08e6095c15780232d4a0a6204bc021044a06ec10d82231402541405195fd268e025c05087b102ca0b0c90381b3227e23dc08b40db875a193468e40a18042071c051821b00f2059411281bb2a0a4d1c00080950d7645641118a01240e034cafe84d302ca034c26784f1018101e601081bb01464d1c1ec8000804300840008079014208fc2a988fb0f4e131c1cb40a180f200840008bcf0f0e090423f839680f3008400083b307624a4ca908bfd0bba034c3c38241014208442eb857f10b2059403c8073019f0ff41bd4079808a1354018822b15b500861e6802101aa05940778079043e08a450084e50346030610c834707ca45f40c38266804301e4a4a80c1004248ec12e824f07210086060807901a6128427280cf005e0f341eb821101b623dc1998177008a008474986a108e5036e0179505292a0dbc20a8179072a0e440ee871103c231f400740cf879a0304067804506ce01e4272816501b60e5c3d882c3228a037627981fc81b701e4a4a95050182033c022836707ae08440bc83d902ca0c746048e5501d1033e17489a906de0ccc0cf40c180f21394a4a836d04820dac261804501820f344d48491257e0ab2060c36d06d6090404b802f23a646641e684c300f2139440095050722302423981b3086626f203cc097047e0ecc1fd805d00f2033c02280c106d60f640ee92bf01aa19b4390844f10b22c2c017974f1d26415c49f82272cc20a0c256864d03cd0306067804500f2029402e83fb076608fc47d836f01aa07e4516833702ee07fc4d48e93019600bc9be9679018201f206ac2b702c9033e03c8165056e0fec2e58079047e0fec0fc836d11f60d9c02e83b3283e26740bc80cf063a00bc16440cfa83e0db41b3899d02f207541ec816501d20c1472a4079847e01e41b683b306ce05941fd88fb141606fc9b587b1019e07e41618bf713c620dc2e582c8819f)))) (q (q (ReplayFast.packedGroup 6 0x15f4b8f857d0811007603b8065165e003c5a2401986ce0112007c0190002072c01a800f0032015405d8005003a02bc09080c8803b072c01a800f003201541e68e8702ca007490f80290671007601a801908e6072c0078055079a3a1c1eb83d908d601cc102822b02ca035400e8f0f035602ec78d87ef000a3c4402590dd05125c3c023841d1daa1284026806f00d210841c686a306dd01a68db809903e9011e84c8250803b0ae4023866d00c2011447b831d003a03a42b282d714190156000802100f20f341eb82bf08e611ac10281650c66370c0148db9012d013621b81410afa138a01dc46500f90066287800f006a02ec00281cb02ca042400c825300aa1aec03f936103a2017c23285731f2e41ea00cc50f006a04240b284fd00d202ec002823303960ebc01d801921aa251445b82131d4d00ee1e684e51e310066005801900ce02040418241007606841ac8573023e5e6c081403b81de02c41db401982f60d8c02181f4801f003c01a80bb03961f2c798803b009a56cc3c7806b00f23a1c0f480a9088600642eb925080d7026c03080d509ca3a1a026cf31077e0f34026806b0062462c889404d877e01141e683d30f9601e401e84a506fa4c9c02c8e1a807726640078f310f9600d40e58ab10f2a00041eb802300760044a718e8680230f5c3e5878f0eaa1d5cad98ab11e6207a4054844301660044122819b016900ee3e5878f0eae3cc41bb87550f2a56cc558817b00de061c01d8e8703d202a40598e1d0a5e59e46e295bf04a100ee03c818107c9008e3f7818122f9003e00783cd000a01cc05d802320f60322011c00f1332072c002803b02ca08dc416400f80e600d40e58023001e4814022804d09ca242a026c3a9203605ec0e58437000a0004b268ec102ca130c1528f81024e00e402684e0801f008c0078034809b3024239400f80e6072c007826700ce013402283a91a5e406a007c0730396003c026804522da41f2026c44103a25b9c026400f801e096483e8044804701cc01a80bb1d0e031c0118469137a096a011d0dd019a01cc06584630e1e4c8402281ad20fa329c01140cd90f60282065c47308e2058c20e825a818f4814be280448187050c00940bf964a15cc596409d8b7208d437c80bf020a02741aa84ea817f1be417f896d0ae603c202cc045000a49640b584ed0696044ca4a8058816f14f413840b59b8a0282016c14f00e6053405a802d0772000205ac143045652440dd823f079d02ce030866d1e6246bc1928044815f062c2308a3f02ca4d840fe40a782120d5c1b18359017d013e027964c814b10dc04ac035053102260a4804480eb2a64022407181262b52036c50f011501664e8858505f659d2021c07f034100d600f816480530014b5840238386437200fc01f004600d402c80290316177c0368023003e062c01a8059079a0e9c44a8043014a027c0e0406d81aa010a014c3cd031636ac046819d1ba20e9c3d28045004200a202cc01f004600d40c5800120a2070403a922c8087008c00283b70381008e12b8043003e062c011864d079a406c00281b3076e13c490f80210631010e1e38023003e19340c580050e3a402417b835f007f0efc022402d862e44b4022402b829e0112014c2df127d007e157850b0a1a02aa00dcdc50089004e0108938801b014c8054005843a0014789800d2cda1cec39b802c801b007c1e680010056007c1e68029001a14c451f801a801b0014006801309ad00a60098005001a007c1ea83d302ca0aec08a83cd0052023474f83bb120a136c0ef82cc805b274403989468057030c002821d002600ac0598029003e0f340008413218900ae002821d0052007c02183bd001a0504240802b005a10ac41e83fd208900ae002821d0052161402182e9001a004c080802b10ea200c02c812c8057059415e8005043a00a42c28043003e0ec41e983d5079a0034250806d04c2098c01f806b13a2465c25f83ef22f200ac116863b2d1a102c140403f800a08740148585003e0f34021800d0942004c0398309128e0d0c4f3968d0c3e00fc1a4406d82ca0af4002821d00521614021801f07620f4c1ea83cd001a1284009892100d61364039894713ce14dcb46405989ae007c1e68029043a00140bd84791859010e00f83cd008a00a410e80051e2659b42c2818905da0bec4e8804315b202da021c29f031900a600f83cd005200f40004029801a001400985e10026001410e801f00523c4c1e68045015e0bbc7d7810f018e123403281528053007c1838313061a000402c812324a1007e10e80051d0d00360098d6d04a1001600f8029000a01e41e6800d000100a60028cd1133100160028165057601b41eb83d9057a1eb40148119003e01cc0098043228a39bc23681b2808701b400283d702ca0aec1ec82bd0f5a00a4039801f02d204648be801304c20dac19b8a610f72084402180d303f240a423980708087010c065827e80870084a4a81c90b32134a014c3051a290016010949900da01e404486e3008601cc00f965b004219a48f083e5005212848be85df030a22ec43a87dd012a0ba400281cb292a0b9c1908c7106c9025601080792316155c195949481130c5417580448087008403c806d00b2526c0b2890b04820aec0d287a515525d6418a91d28053004c069899d0052526c0b280031cde0942014c07907ca) (q (ReplayFast.packedGroup 6 0x487c02740379d0e09ea019c19715f2172c2434029800e007c1748029033a4a8a014c007006643149a38165000e012441e965b0066007486283d907ae0f3400f82e9009a012c15b92b707be00a474990e706ea21b43e98055264200e4028803707560d12028c2e906de00dc97883ab061500e601484371f724074313803900a2019a02ad0c520ae013e04f825080973a1c025404d854a001c024883d07b20f5c1e6801f05d200147d7806305760ad416e80bd00523a4c873837510d6454490786c3248d00ce00384e502ca007c003836b079a01245c5808307ae0ba401980550dc646649e8960902363b9c74380d901ce51743d780bd06e6143c49d4033854a007c003836b079a01245c5883d00663a4c49f90e706ea21ac8a8804d2642094402b80ef11ae0182026c2e92802013446b923d052e1154585404d9d0e0b7405e920f01b63bda024c0072de60ff40b2936104a100ce1eb800712e20dac1ec83cd003e0ba40028faf277a018c15d804d04de36dc336804923a61d6c08c804b1541001e019800700ba013c1e683d708e60ff44ce8452809f00cc003805d079a007c17489a900c6013c00e8007079a00cc02e83d907ae0dac032400780660f340038b4f138e082a003c033079a0b8c1eb801f000e017c0358472812314bc799918a80d7101429c8a0f22761e6c12d400780660f340e682e307ae007c1748063003a26a450f814d000e11bc939914504fa46e2003c9a92d2a0b8c1fe80070a722df42d6806f0141017e027801c806f0b741d68070806700cc062803680670f3401b805f003e00cc00e89c7009f59345d180e5175609dc17e8f7880670f641eb83cd00be10dc00f82e902f64b641b5920700ca46640278165054a00cc165922b154101960d18167240e4b6400f82e9135219b424882b902c900de02f803700d605941e6801d2c9a59847d9801f05d20dbc03280792ae604841508b6a80d700dc02f843702ca0dac0bd83cd003e0ba41528033098601acb3284471522048201bc3cd00be007c01b801d009e0594032c3cd003a1dd47d9801f05d20dbc1eb8065132a2dac0388327239500de02f8437003e00dc0b2404f809e593201bc17b079a0ba41528033006e01ae1658327154100de96c82e90dce0f5c1e680372332013e49f8c7905e2013a01bc3d70346059c90392d905d21b9c1ec83cd163619b415c84908067593416d8ec1006600da02fc05f018a01aa031c24b05760af41ef405f80be007c174829300d5017e1e68005003e01ac135805f236e0074048846f110e02f416e80990a6a018c82890531e463f6c81390f30c8a39c204cc0bd05e61e541f48bf8812314f42998007016e0ff450f8b6117f245cc1858cb100de0eb44ed405fa28a11bc29992f90a7a001c17482f316c21e545fc80ed24d632441d0864d0ae60b4404e805e80d70f3400f82e900d60dbc19880cb1d2501ae1eb800505d2481c0d1836b12e2374c460913f056a0e4449f8007017a0b74550864d073d013e75882771ef100e6361901a803f011400f8068806f406c76080391f71007e0228367003e36ac01b8ca701fa016c0b285390a660ff49b0809101720a7201bc04506da007c6d58037009e44e4070404f809e004c00f8045006e0db486283d7079a05940a5806b1d0e3f8490f809f05a501ae022962104f5013e022801f009e00dc1b690c5268e0f340b28dab00960f6474382b91c9a0354aa7832d1051013e1e6836d006e43149a3804b1d0e03540274061a0ae027a027c36d218a4d1c7438251013e415c182858e809702f416e906b0c9a4d6201bc1652de64d8412d401f808a0d9c1e6801f06060c4403c804b006e5984090965118f2013c5d586d501e9012e00f814f079a001c1b3801f00f2111c14c82dd266204840ec85392cc9007e052801f08e600d40354037800a45142378298803f00dc1e6836d06ce02640b2804b1f66032c00f404b802602941eb83cd02ca001415d82bd00c25d3c0518d4900d500de1e6836d06ce026400981cb02ca052c1058203088e06e4025912302ca0a9415c86bb057a3eccb30812112a200dc8568fd709420a1201bd6610d76028442390a9006e367c1a9404b879a012a04cc00702ca026444a8c091696030204cc447017a0b74835864d16de2b4c0378eb103a63a8204bd0bf063902465a68250811b0db4022406b9bae02f2034c36d0039019615b8a2c80c73b945b5401f803e0a6202ac2b7015a2c2a026c19d0102020c1748faf17764ef49178905057617bc2fd8b0b0cda1c4c0e282432081012e29b8060808f023491a8a15194e4b741514009811a0f34022923500e6119411589a9001224b2014c19500890076084850f005200742d78047151e024455b401d8052011c00e823904ae10dc08480c9151e2a9c11f80050d120594152804b009a01140a0857d09f63d4c8368ab310562ab4077910b002623dc259810b083a018a026c1090d120eac87185cb044d012e0648047151e00a400e839b077a011444e8140805300a4084850f1579011e0148047157a003c6304047803a095c11380c9047204245538689075e0594110807f257a2ad455b85751dd900a60148226808301141a390dd056e28b402e8e928053371454f801d021200a41e085cf2afa1d5c05281410afa01041fe8d9d068e4a52020c03518a500a60a0801d0082) (ReplayFast.packedGroup 5 0x643448095000a0054000801d0016012438e807300a5009e830900b00e6024200cc015012600c41ec83cd000e01cc569801915aa56cc55887951e6200a42be857300ee2b34b8a80168033024c018800715a601cc00a83cd004e1be42be8573203e01dc56683ad0032261416e4031812600545538001014a2b4c563802b86be002a014cea505522d8200dc18b000d00661008006802b00541e6800700e600a40c58205015e00640468031003600ac017c0211e6205cc86e402b86ee05cc43e8ab10f2a172404b82510a5e56fa00dc00f00363cc4017806c80370064057802b031601140468019001e02bc04b80791d0e487c1ad837f04a21fbc00d8c3e8063009c01880330afa01da019c0270a1e15f40334031804e00c4021887c8063003c018850f005e021a018c00f0a1e021c015c02b012d00a600a800700e60f3400c808d031600a40388f3100a20862017c02b002500a60138b6b00720862013d053202e1dc482a401580ea00d4000803b048201540408015015e01cc11582a3004e1e9402f402780f2019200ac005006a090402a8001002a011c041804d006605ec0058437007a0224484871d08261e94018827500d6216401f86890d1e1a340f3803707fa00a40138ebb005e01749458e8d1b3a0b9c2968fee807f02fc0078c16807b00d40a0803d0e76417414a804b044100f65ec8108807701d401a8001001600f401d80de807b007401a800100160014484871d00f61a2401e97c9007e2f3c7ca82a120f501ee0fa9545014d00f65ae803d061501d603a8201000101d6000807b0482013403e80750016022420987a510b206bc05e864d06b230e4828407584820a1c03a905080fb4a5405e407b803a389404980bd15a619343e38077031e0d8c27d8acb2d0a01f403d8acc81231cec82e406580ca135a034c2e9012101160348044812f025c022405985d20162021c04302c901060b282e90081002617480088137151c0b2409985d2472a03fc2e9069501ae170804480cb05140224027804e0592031c2e9131101861748c768007000c0b2405f95e6011202ece9502c9016e17486e680ab04d4022405196060592027c2e90f2d01360b28a310089012e083816480930ba4951404784be059201ed74b008900e603f8164806f55440224033a40a0112014c709008900960738164803f0ba416f401785d256cc01289a8800f0254003801f05d20f341eb80290066431491a803702de085c01e80fd008e14f402d83fd0806278400b825a806f0f340199235039a0f5c174803701c223ec02d81ed007252bcbbb848e8073016c2648a5d04b500de1e68033218a24e46b295b9006e))) (q (ReplayFast.packedGroup 4 0x26000836b000e08ac0398015079a050c06193eb1351000e00c800f002a00041e68007026e01cc0018bd50142365c5a040038002005400c80071342003c1e68137028201cc05783d900de13fc0018ab11e621e54011804f00120a8a001c0190002006c00a83d7079a31246f180412d0a4e52000c0950016021400c80950006001400a836106aa0d7c03b8aab00021e9492c805b01060204006400b812a021400c80950006001400a800b00020504041808106a22bd43d2925900b600360128a6a8017000c00a807706ba0072001c019001e003404a8005002a007c000800b06aa0d7c00e808100065f242a78bdb0f4a05ac03f4003803a01840018bea803f0064007800d012a001400a801f04820004005808102820d4401397c90f96242c2a78c1500b2018c92c40279892000c6c2401f8032003c0068095002a000400e800b06ba2f54be48b40801b025400a800d003e00040158108803f003400c800f012a005400f80010212002c0408351010e000c047401f801a025400a8067000200741ae800a801b1da400c8095002a1a240068001010204dc829801f00521be4013401f802a050c98b80c3000606340b3801e8053025400c8001010609040078005002a13d404d80571109003600c8689000a0054014801d0e3a01cc016800c8053) (q (ReplayFast.packedGroup 3 0xc05781ab086e001455283a91f720b6c5c584ab098606743f7400d80060064000800700e60f340178001002a006400389a1000608141e6800506ee026443e40038006004428780190002001c0398015079a003c006817b0012002c045400d8006004428780190002001c1028073002a0f3400289a1001a3cc41bb809903e9004600c8001000e01cc00a83cd2fad003600c8001002a268400783d7079a00140368041001a0c2a001c0030032000400a83d7079a001400780870012268402081f5001b0264ab99173004201a40094003802a006400083cd000e04dc039800f000605ec0048c490017005c00884c31d0d) (ReplayFast.packedGroup 1 0x280030002006400a83cd026e00440554005803200040038073002a0f34006817b0012002c00c80010036001c03983cd002a00341b5800902f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40003 : (runProg 6 (evenMask 217) (s40003,get4 s40003 0) p40003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h72 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s40003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R (R Z7230 u18 18) u82 82),(R u1 Z3 1)⟩,⟨Z717,Z4368,Z717,Z717⟩,⟨Z1751,(R (R Z5086 u86 86) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2534 113),Z6052,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z176,Z3661,Z7584,Z176⟩,⟨Z1023,(R Z4742 u72 72),Z1023,Z1023⟩,⟨Z1894,(R Z5241 u84 84),Z1894,Z1894⟩,⟨Z2755,(R Z6612 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R Z7768 u118 118),(R u1 Z415 1)⟩,⟨Z1315,(R Z4862 u72 72),Z1315,Z1315⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5387 u86 86),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R Z2990 u42 42),(R Z6875 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z574,Z4144,Z574,Z574⟩,⟨Z1480,Z4970,Z1480,Z1480⟩,⟨(R Z2266 u42 42),(R Z5641 u124 124),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3210,(R (R Z7042 u18 18) u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,(R (R Z7248 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z746 79),Z4436,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1798,Z5149,Z1798,Z1798⟩,⟨(R (R Z2593 u82 82) u118 118),Z6168,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R Z7658 u118 118),(R u65 Z221 65)⟩,⟨Z1096,(R Z4765 u72 72),Z1096,Z1096⟩,⟨Z1924,(R Z5277 u84 84),Z1924,Z1924⟩,⟨(R u63 Z2811 63),(R (R Z6714 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z460,(R Z4016 u72 72),(R Z7852 u118 118),Z460⟩,⟨Z1341,(R Z4891 u72 72),Z1341,Z1341⟩,⟨(R u106 Z2113 106),Z5422,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3056 127),(R (R Z6911 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z612,(R Z4202 u84 84),Z612,Z612⟩,⟨Z1507,Z5012,Z1507,Z1507⟩,⟨Z2342,Z5760,Z2342,Z2342⟩,⟨(R u63 Z3240 63),(R Z7123 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,(R (R Z7268 u18 18) u82 82),(R u65 Z66 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4560,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u40 Z1823 40),Z5184,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2645,(R (R Z6232 u18 18) u82 82),Z2645,Z2645⟩⟩,⟨⟨Z267,Z3771,Z7696,Z267⟩,⟨Z1171,(R (R Z4785 u72 72) u86 86),Z1171,Z1171⟩,⟨(R u40 Z1940 40),(R Z5317 u86 86),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u40 Z2865 40),(R (R Z6753 u18 18) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z497,(R Z4060 u86 86),Z497,Z497⟩,⟨Z1383,(R Z4919 u124 124),Z1383,Z1383⟩,⟨(R (R u106 Z2184 106) u108 108),Z5542,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3094,Z6979,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z657 79),(R Z4256 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1542 96),(R Z5034 u124 124),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u106 Z2381 106),Z5790,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3266 63),(R (R Z7182 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u65 Z128 65)⟩,⟨Z960,(R Z4644 u124 124),Z960,Z960⟩,⟨Z1847,(R (R Z5207 u84 84) u86 86),Z1847,Z1847⟩,⟨(R (R Z2697 u84 84) u124 124),Z6464,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,Z7727,(R u15 Z315 15)⟩,⟨Z1283,(R Z4814 u72 72),Z1283,Z1283⟩,⟨(R u40 Z1978 40),(R Z5349 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2946 113),Z6812,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4113 u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1410,(R Z4939 u86 86),Z1410,Z1410⟩,⟨Z2230,(R Z5575 u124 124),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z7011 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R (R Z4306 u86 86) u124 124),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5064 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z5836,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R (R Z7235 u18 18) u82 82),(R u1 Z9 1)⟩,⟨Z721,Z4376,Z721,Z721⟩,⟨(R u106 Z1756 106),Z5106,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2538 113),Z6085,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3697,(R Z7623 u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨Z1063,(R Z4748 u72 72),Z1063,Z1063⟩,⟨Z1901,(R Z5248 u84 84),Z1901,Z1901⟩,⟨Z2768,(R Z6656 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z429,Z3922,(R Z7788 u108 108),Z429⟩,⟨Z1321,(R Z4867 u72 72),Z1321,Z1321⟩,⟨(R u40 Z2046 40),(R (R Z5395 u86 86) u124 124),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u106 Z3001 106),(R Z6883 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z581,Z4160,Z581,Z581⟩,⟨Z1490,Z4976,Z1490,Z1490⟩,⟨Z2313,Z5669,Z2313,Z2313⟩,⟨Z3219,(R (R Z7047 u18 18) u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z7253 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),(R Z4462 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R Z5155 u124 124),Z1809,Z1809⟩,⟨(R u49 Z2606 49),(R (R Z6185 u18 18) u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R Z7665 u118 118),(R u65 Z232 65)⟩,⟨Z1145,(R (R Z4770 u72 72) u84 84),Z1145,Z1145⟩,⟨(R u40 Z1928 40),(R Z5289 u84 84),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z2826 63),Z6721,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4038 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1363,(R (R Z4901 u72 72) u124 124),Z1363,Z1363⟩,⟨Z2135,Z5467,Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4220 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1517,Z5018,Z1517,Z1517⟩,⟨Z2347,(R Z5766 u124 124),Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z7150 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z88,Z3557,(R (R (R Z7278 u18 18) u82 82) u108 108),Z88⟩,⟨(R u113 (R u65 Z853 65) 113),Z4579,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1827,(R Z5192 u124 124),Z1827,Z1827⟩,⟨Z2662,(R Z6276 u108 108),Z2662,Z2662⟩⟩,⟨⟨Z282,Z3794,Z7702,Z282⟩,⟨Z1235,(R (R Z4790 u72 72) u86 86),Z1235,Z1235⟩,⟨Z1944,(R (R Z5325 u86 86) u124 124),Z1944,Z1944⟩,⟨(R u88 Z2903 88),(R (R Z6758 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u106 Z501 106),Z4068,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1390 u95 95),(R Z4923 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5549 u124 124),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3124,Z6988,Z3124,Z3124⟩⟩,⟨⟨Z669,(R Z4264 u86 86),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5046,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u106 Z2391 106),Z5795,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3292 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3620,(R Z7375 u118 118),Z141⟩,⟨(R Z964 u84 84),Z4692,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5223 u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2701 49),Z6500,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R Z7736 u108 108),(R u79 Z341 79)⟩,⟨Z1288,(R Z4820 u72 72),Z1288,Z1288⟩,⟨Z2015,(R Z5360 u86 86),Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6833,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4118,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1423,(R Z4944 u86 86),Z1423,Z1423⟩,⟨(R Z2237 u108 108),Z5585,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,(R Z7025 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z704,Z4314,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5071 u84 84) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),Z5861,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3370,(R (R Z7217 u18 18) u82 82),Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3449,(R (R Z7239 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u15 Z731 15),Z4401,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1770,Z5118,Z1770,Z1770⟩,⟨(R u49 Z2543 49),Z6108,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z194,Z3704,(R Z7641 u118 118),Z194⟩,⟨(R Z1070 u86 86),(R (R Z4752 u72 72) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1911,(R Z5257 u84 84),Z1911,Z1911⟩,⟨Z2774,Z6672,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3986 u72 72) u86 86),(R (R Z7810 u108 108) u118 118),(R u65 Z441 65)⟩,⟨Z1330,(R Z4873 u72 72),Z1330,Z1330⟩,⟨(R u40 Z2053 40),(R Z5407 u86 86),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u106 Z3011 106),(R (R Z6901 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z590,Z4186,Z590,Z590⟩,⟨(R Z1494 u95 95),Z4983,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2327,Z5695,Z2327,Z2327⟩,⟨Z3226,(R (R (R Z7051 u18 18) u82 82) u118 118),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,(R (R Z7257 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4480,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,Z5160,Z1814,Z1814⟩,⟨(R u113 Z2622 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R Z7683 u118 118),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R (R Z4775 u72 72) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1932,(R Z5302 u84 84),Z1932,Z1932⟩,⟨(R u127 Z2841 127),(R (R Z6731 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4048 u72 72),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1369,(R Z4905 u86 86),Z1369,Z1369⟩,⟨(R u106 Z2170 106),(R Z5508 u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3083,Z6921,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z622 15),(R Z4236 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1527 96),Z5023,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u48 Z2352 48),(R Z5777 u124 124),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3254 127),Z7171,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R (R (R Z7284 u18 18) u82 82) u108 108),(R u1 Z103 1)⟩,⟨Z922,Z4592,Z922,Z922⟩,⟨(R u40 Z1831 40),(R (R Z5196 u84 84) u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2667,Z6328,Z2667,Z2667⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3813,(R Z7707 u108 108),(R (R Z296 u72 72) u86 86)⟩,⟨Z1262,(R (R Z4796 u72 72) u86 86),Z1262,Z1262⟩,⟨Z1968,(R Z5332 u86 86),Z1968,Z1968⟩,⟨(R u49 Z2917 49),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4076,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1396,(R Z4928 u84 84),Z1396,Z1396⟩,⟨Z2193,Z5554,Z2193,Z2193⟩,⟨(R u63 Z3136 63),(R Z6996 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z682,(R Z4280 u86 86),Z682,Z682⟩,⟨(R u96 Z1645 96),(R Z5054 u124 124),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2398 u112 112),(R Z5809 u124 124),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3318,(R (R Z7191 u18 18) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3637,Z7425,Z159⟩,⟨Z969,(R Z4733 u72 72),Z969,Z969⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5229 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2717 49),Z6556,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3873,(R Z7743 u108 108),(R Z349 u72 72)⟩,⟨Z1294,(R Z4825 u72 72),Z1294,Z1294⟩,⟨(R Z2027 u104 104),(R Z5376 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,Z6838,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),(R Z4126 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z4951 u86 86),Z1447,Z1447⟩,⟨(R u48 Z2247 48),Z5608,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3195,(R Z7030 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z708,Z4336,Z708,Z708⟩,⟨Z1712,(R Z5075 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2526 113),(R Z5872 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R (R Z7244 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4416 u124 124),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1788,Z5128,Z1788,Z1788⟩,⟨(R u49 Z2549 49),Z6148,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,Z7648,(R u1 Z206 1)⟩,⟨Z1075,(R Z4758 u72 72),Z1075,Z1075⟩,⟨Z1919,(R Z5272 u84 84),Z1919,Z1919⟩,⟨Z2778,(R Z6688 u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z450 65),(R Z3996 u72 72),(R Z7836 u108 108),(R u65 Z450 65)⟩,⟨Z1337,(R Z4878 u72 72),Z1337,Z1337⟩,⟨(R Z2107 u42 42),(R (R Z5415 u86 86) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z6906 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z602,(R (R Z4191 u84 84) u86 86),Z602,Z602⟩,⟨(R Z1499 u95 95),Z4993,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2331,Z5753,Z2331,Z2331⟩,⟨(R u63 Z3233 63),(R Z7102 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,(R (R (R Z7263 u18 18) u82 82) u118 118),(R u1 Z44 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4506 u124 124),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1819 40),Z5169,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2633 113),(R (R Z6220 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z258,Z3762,Z7688,Z258⟩,⟨(R u88 Z1159 88),(R (R Z4781 u72 72) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1936 40),(R (R Z5310 u84 84) u124 124),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2850 127),(R (R Z6748 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z491,(R Z4056 u84 84),Z491,Z491⟩,⟨Z1376,Z4913,Z1376,Z1376⟩,⟨(R u106 Z2180 106),Z5522,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3088,Z6972,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4248 u84 84) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1533,Z5028,Z1533,Z1533⟩,⟨(R u48 Z2364 48),Z5782,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3260 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3587,(R (R (R Z7288 u18 18) u82 82) u118 118),(R u65 Z117 65)⟩,⟨Z935,Z4620,Z935,Z935⟩,⟨(R u40 Z1835 40),(R (R Z5202 u84 84) u86 86),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2679,Z6420,Z2679,Z2679⟩⟩,⟨⟨Z300,Z3830,(R Z7723 u108 108),Z300⟩,⟨Z1268,(R Z4804 u72 72),Z1268,Z1268⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5339 u86 86),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2930 49),Z6776,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z517 15),Z4092,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1403,(R Z4934 u84 84),Z1403,Z1403⟩,⟨(R Z2212 u47 47),Z5563,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3153 127),Z7000,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,(R Z4294 u86 86),Z691,Z691⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5059 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z5825,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3325,(R (R Z7196 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z164,Z3644,(R Z7479 u108 108),Z164⟩,⟨Z990,(R Z4737 u72 72),Z990,Z990⟩,⟨Z1879,(R Z5235 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2743 113),(R Z6584 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z406,Z3878,(R Z7760 u108 108),Z406⟩,⟨Z1301,(R Z4841 u72 72),Z1301,Z1301⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5381 u86 86),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2978,(R Z6846 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z562,Z4136,Z562,Z562⟩,⟨Z1470,Z4963,Z1470,Z1470⟩,⟨(R u48 Z2259 48),Z5617,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3200,(R (R Z7037 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z712,Z4358,Z712,Z712⟩,⟨(R Z1736 u42 42),(R Z5080 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2530 113),Z5992,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3403,(R (R Z7226 u18 18) u82 82),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R (R Z7232 u18 18) u82 82),(R u1 Z4 1)⟩,⟨Z718,Z4370,Z718,Z718⟩,⟨(R u106 Z1752 106),(R Z5087 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2535 113),Z6068,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z182,Z3663,Z7587,Z182⟩,⟨Z1025,(R Z4743 u72 72),Z1025,Z1025⟩,⟨Z1896,(R Z5244 u84 84),Z1896,Z1896⟩,⟨Z2762,Z6616,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z421 1),Z3883,(R Z7774 u118 118),(R u1 Z421 1)⟩,⟨Z1317,(R Z4863 u72 72),Z1317,Z1317⟩,⟨(R u40 Z2043 40),(R (R Z5388 u86 86) u124 124),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2991 u42 42),(R (R Z6876 u108 108) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z578,Z4153,Z578,Z578⟩,⟨Z1481,Z4971,Z1481,Z1481⟩,⟨Z2295,(R Z5650 u124 124),Z2295,Z2295⟩,⟨Z3213,(R (R Z7043 u18 18) u82 82),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R (R Z7249 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z747 79),Z4448,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,Z5151,Z1799,Z1799⟩,⟨(R u49 Z2595 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,(R Z7662 u108 108),(R u65 Z225 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z4766 u72 72) u124 124),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u40 Z1925 40),(R Z5282 u84 84),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2814 63),Z6715,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z470,(R Z4018 u72 72),Z470,Z470⟩,⟨Z1343,(R (R Z4892 u72 72) u124 124),Z1343,Z1343⟩,⟨(R u106 Z2115 106),(R Z5429 u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4204 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1508,Z5013,Z1508,Z1508⟩,⟨Z2343,Z5762,Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z7124,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,(R (R Z7269 u18 18) u82 82),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4565,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1824 40),Z5186,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2647,Z6236,Z2647,Z2647⟩⟩,⟨⟨Z269,Z3773,Z7697,Z269⟩,⟨(R Z1181 u95 95),(R (R Z4786 u72 72) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1941,(R Z5318 u86 86),Z1941,Z1941⟩,⟨(R u40 Z2871 40),(R (R Z6754 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u106 Z498 106),Z4062,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1387,Z4920,Z1387,Z1387⟩,⟨(R (R u106 Z2185 106) u108 108),Z5543,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3095,(R Z6980 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z658 79),(R Z4258 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1545,Z5035,Z1545,Z1545⟩,⟨Z2382,Z5791,Z2382,Z2382⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,Z7326,(R u65 Z129 65)⟩,⟨Z961,Z4648,Z961,Z961⟩,⟨Z1848,(R Z5209 u84 84),Z1848,Z1848⟩,⟨(R (R Z2698 u84 84) u124 124),Z6472,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z318 15),Z3858,(R Z7728 u118 118),(R u15 Z318 15)⟩,⟨Z1285,(R Z4816 u72 72),Z1285,Z1285⟩,⟨(R u40 Z1983 40),(R (R Z5350 u86 86) u124 124),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2947 113),Z6819,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4114 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,(R Z4940 u86 86),Z1414,Z1414⟩,⟨Z2231,Z5578,Z2231,Z2231⟩,⟨(R u127 Z3165 127),Z7012,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,(R (R Z4308 u86 86) u124 124),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5067 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),(R Z5837 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,(R (R Z7201 u18 18) u82 82),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R (R (R Z7236 u18 18) u82 82) u118 118),(R u1 Z12 1)⟩,⟨Z722,Z4392,Z722,Z722⟩,⟨(R u106 Z1758 106),Z5112,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2540 113),(R Z6096 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3699,(R Z7638 u108 108),(R Z191 u84 84)⟩,⟨Z1064,(R (R Z4749 u72 72) u124 124),Z1064,Z1064⟩,⟨Z1905,(R Z5249 u84 84),Z1905,Z1905⟩,⟨Z2769,Z6660,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z434 65),(R Z3976 u72 72),(R (R Z7789 u108 108) u118 118),(R u65 Z434 65)⟩,⟨Z1324,(R Z4868 u72 72),Z1324,Z1324⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5396 u86 86),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u106 Z3008 106),(R (R Z6884 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z585,Z4168,Z585,Z585⟩,⟨Z1491,(R Z4977 u124 124),Z1491,Z1491⟩,⟨(R Z2318 u47 47),(R Z5670 u124 124),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3222,(R (R (R Z7048 u18 18) u82 82) u108 108),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R (R Z7254 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z753 79),(R Z4464 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1810,Z5156,Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3745,Z7666,(R u65 Z233 65)⟩,⟨Z1148,(R (R Z4771 u72 72) u84 84),Z1148,Z1148⟩,⟨Z1929,(R (R Z5290 u84 84) u124 124),Z1929,Z1929⟩,⟨(R u127 Z2834 127),(R Z6726 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4040 u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1364,(R Z4902 u72 72),Z1364,Z1364⟩,⟨(R u106 Z2167 106),Z5470,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3068 u124 124),(R (R Z6916 u18 18) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4230 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1518,(R Z5019 u124 124),Z1518,Z1518⟩,⟨Z2348,Z5767,Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z7163 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R (R (R Z7281 u18 18) u82 82) u118 118),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4580,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,(R (R Z5193 u84 84) u86 86),Z1828,Z1828⟩,⟨Z2664,(R Z6288 u118 118),Z2664,Z2664⟩⟩,⟨⟨Z291,Z3797,(R Z7703 u118 118),Z291⟩,⟨Z1236,(R (R Z4791 u72 72) u86 86),Z1236,Z1236⟩,⟨Z1955,(R Z5327 u86 86),Z1955,Z1955⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z6759 u18 18) u82 82) u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z502,Z4070,Z502,Z502⟩,⟨(R Z1392 u95 95),(R Z4924 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2189,Z5550,Z2189,Z2189⟩,⟨(R u63 Z3125 63),(R Z6990 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,(R Z4266 u86 86),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5048,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u106 Z2392 106),Z5802,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7187 u18 18) u82 82),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨Z153,Z3632,(R Z7388 u108 108),Z153⟩,⟨(R Z965 u84 84),(R Z4704 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5225 u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2706 49),Z6540,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,Z7738,(R u79 Z343 79)⟩,⟨Z1289,(R Z4821 u72 72),Z1289,Z1289⟩,⟨Z2016,(R (R Z5361 u86 86) u124 124),Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z6834 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4120,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1426 96),(R Z4946 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2238 u108 108),(R Z5586 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3182,(R Z7027 u108 108),Z3182,Z3182⟩⟩,⟨⟨Z705,Z4316,Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2520 49),(R Z5862 u124 124),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3372,(R (R Z7218 u18 18) u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R (R Z7240 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),Z4402,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,Z5124,Z1783,Z1783⟩,⟨(R u49 Z2544 49),Z6132,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3706,Z7642,(R u1 Z195 1)⟩,⟨(R Z1071 u86 86),(R Z4753 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1913,(R Z5268 u84 84),Z1913,Z1913⟩,⟨Z2775,(R Z6676 u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3988 u72 72) u86 86),(R Z7813 u118 118),(R u65 Z446 65)⟩,⟨Z1333,(R (R Z4874 u72 72) u124 124),Z1333,Z1333⟩,⟨Z2083,(R Z5409 u86 86),Z2083,Z2083⟩,⟨(R Z3013 u124 124),(R (R Z6902 u18 18) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z593,Z4188,Z593,Z593⟩,⟨(R Z1495 u95 95),Z4988,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2328,(R Z5696 u124 124),Z2328,Z2328⟩,⟨(R Z3227 u118 118),(R (R Z7052 u18 18) u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3515,(R (R Z7259 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4490,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5162,Z1815,Z1815⟩,⟨(R u113 Z2623 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z244,Z3759,Z7684,Z244⟩,⟨Z1155,(R (R Z4776 u72 72) u84 84),Z1155,Z1155⟩,⟨Z1933,(R Z5304 u84 84),Z1933,Z1933⟩,⟨(R u127 Z2846 127),Z6737,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z486,Z4050,Z486,Z486⟩,⟨Z1370,Z4906,Z1370,Z1370⟩,⟨(R u106 Z2171 106),Z5511,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3085,Z6929,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z634 15),(R Z4241 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1529 96),Z5024,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2358,Z5778,Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R Z7173 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u1 Z104 1)⟩,⟨Z924,Z4600,Z924,Z924⟩,⟨Z1832,(R (R Z5198 u84 84) u86 86),Z1832,Z1832⟩,⟨Z2668,(R Z6332 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3814,Z7711,(R (R Z297 u72 72) u86 86)⟩,⟨Z1264,(R (R (R Z4797 u72 72) u86 86) u124 124),Z1264,Z1264⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5334 u86 86),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R (R Z6763 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z506,Z4082,Z506,Z506⟩,⟨Z1397,(R Z4929 u84 84),Z1397,Z1397⟩,⟨Z2198,Z5556,Z2198,Z2198⟩,⟨(R u63 Z3140 63),Z6997,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,(R Z4284 u86 86),Z688,Z688⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5055,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5810,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R (R Z7192 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z7433,Z160⟩,⟨Z978,(R (R Z4734 u72 72) u84 84),Z978,Z978⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5232 u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2719 49),(R Z6564 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u40 Z360 40),Z3874,(R Z7746 u118 118),(R u40 Z360 40)⟩,⟨Z1295,(R Z4829 u72 72),Z1295,Z1295⟩,⟨(R Z2028 u104 104),(R Z5377 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2966,Z6839,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z555 79),(R Z4128 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z4957,Z1452,Z1452⟩,⟨(R u48 Z2248 48),Z5611,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3196,(R Z7032 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z709,Z4346,Z709,Z709⟩,⟨(R Z1733 u42 42),(R Z5076 u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2527 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,(R (R Z7223 u18 18) u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R (R Z7245 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z4418,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,Z5135,Z1789,Z1789⟩,⟨(R u113 Z2569 113),(R Z6152 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3722,Z7649,(R u1 Z207 1)⟩,⟨Z1084,(R Z4759 u72 72),Z1084,Z1084⟩,⟨Z1920,(R Z5274 u84 84),Z1920,Z1920⟩,⟨Z2779,(R Z6696 u118 118),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z452 65),(R Z3998 u72 72),(R (R Z7844 u108 108) u118 118),(R u65 Z452 65)⟩,⟨(R Z1338 u82 82),(R Z4880 u72 72),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2108 u42 42),(R Z5416 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3030 63),(R (R Z6907 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z603,(R Z4194 u84 84),Z603,Z603⟩,⟨Z1500,Z4994,Z1500,Z1500⟩,⟨Z2338,Z5755,Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z7107,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R (R Z7264 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4508 u124 124),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1820,(R Z5170 u124 124),Z1820,Z1820⟩,⟨(R u113 Z2634 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3763,Z7691,Z261⟩,⟨(R u88 Z1161 88),(R (R (R Z4782 u72 72) u84 84) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z1937 40),(R Z5311 u84 84),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2852 127),(R (R Z6749 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4057 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1377,Z4915,Z1377,Z1377⟩,⟨(R u106 Z2181 106),Z5523,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3091,Z6974,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z647 79),(R Z4250 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,Z5030,Z1536,Z1536⟩,⟨(R Z2373 u42 42),(R Z5786 u124 124),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7178 u18 18) u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R (R Z7289 u18 18) u82 82),(R u65 Z118 65)⟩,⟨Z937,Z4628,Z937,Z937⟩,⟨(R u40 Z1836 40),(R (R Z5203 u84 84) u86 86),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2685,Z6428,Z2685,Z2685⟩⟩,⟨⟨(R u15 Z302 15),Z3842,(R Z7724 u108 108),(R u15 Z302 15)⟩,⟨Z1271,(R Z4805 u72 72),Z1271,Z1271⟩,⟨(R Z1975 u118 118),(R Z5342 u86 86),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2932 49),Z6781,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z518 15),Z4098,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R (R Z4935 u84 84) u124 124),Z1404,Z1404⟩,⟨(R Z2214 u47 47),(R Z5564 u124 124),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3154 127),Z7001,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,(R Z4296 u86 86),Z692,Z692⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5060 u84 84),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u48 (R u40 Z2471 40) 48),(R Z5826 u124 124),(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨Z3327,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z165,Z3645,Z7567,Z165⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4738 u72 72),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1885,(R Z5237 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2744 113),(R Z6596 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R (R Z7761 u108 108) u118 118),(R u1 Z408 1)⟩,⟨Z1304,(R Z4848 u72 72),Z1304,Z1304⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5382 u86 86),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z2986 u42 42),Z6847,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,⟨Z1471,(R Z4964 u124 124),Z1471,Z1471⟩,⟨(R u48 Z2260 48),(R Z5623 u124 124),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3201,(R (R Z7038 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z714,(R Z4362 u124 124),Z714,Z714⟩,⟨(R Z1737 u42 42),(R Z5082 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2531 113),Z6008,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z7227 u18 18) u82 82),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R (R (R Z7233 u18 18) u82 82) u108 108),(R u1 Z5 1)⟩,⟨Z719,Z4372,Z719,Z719⟩,⟨(R u106 Z1753 106),Z5093,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2536 113),Z6080,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3665,Z7604,(R (R Z188 u72 72) u84 84)⟩,⟨Z1046,(R Z4745 u72 72),Z1046,Z1046⟩,⟨Z1899,(R (R Z5245 u84 84) u124 124),Z1899,Z1899⟩,⟨Z2766,(R Z6624 u118 118),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z424 1),Z3885,(R Z7785 u118 118),(R u1 Z424 1)⟩,⟨Z1318,(R Z4865 u72 72),Z1318,Z1318⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5389 u86 86),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u106 Z2997 106),(R Z6877 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z579,Z4155,Z579,Z579⟩,⟨Z1482,Z4973,Z1482,Z1482⟩,⟨Z2300,(R Z5652 u124 124),Z2300,Z2300⟩,⟨Z3215,(R (R Z7044 u18 18) u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R (R Z7251 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z748 79),Z4450,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1800,Z5152,Z1800,Z1800⟩,⟨(R u49 Z2597 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,Z7663,(R u65 Z226 65)⟩,⟨Z1129,(R Z4767 u72 72),Z1129,Z1129⟩,⟨(R u40 Z1926 40),(R (R Z5283 u84 84) u124 124),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z2821 63),Z6719,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z471,(R Z4020 u72 72),Z471,Z471⟩,⟨Z1355,(R Z4893 u72 72),Z1355,Z1355⟩,⟨(R u106 Z2116 106),Z5433,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3061 127),(R (R Z6913 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4206 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1509,Z5015,Z1509,Z1509⟩,⟨Z2344,Z5763,Z2344,Z2344⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7126 u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R (R (R Z7270 u18 18) u82 82) u118 118),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4568,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1825 40),(R Z5190 u124 124),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2654,Z6264,Z2654,Z2654⟩⟩,⟨⟨Z270,Z3791,Z7699,Z270⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z4787 u72 72) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z1942,(R Z5319 u86 86),Z1942,Z1942⟩,⟨(R u40 Z2876 40),(R (R Z6755 u18 18) u82 82),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z499,Z4064,Z499,Z499⟩,⟨(R Z1388 u95 95),(R (R Z4921 u84 84) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5545,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3096,Z6981,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z659 79),(R Z4260 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1551 u86 86),Z5044,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2383,Z5793,Z2383,Z2383⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7184 u18 18) u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,Z7342,(R u65 Z130 65)⟩,⟨Z962,Z4676,Z962,Z962⟩,⟨Z1854,(R (R Z5220 u84 84) u124 124),Z1854,Z1854⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6488 u118 118),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,Z7731,(R u15 Z320 15)⟩,⟨Z1286,(R Z4817 u72 72),Z1286,Z1286⟩,⟨Z1989,(R Z5353 u86 86),Z1989,Z1989⟩,⟨(R u113 Z2952 113),(R Z6824 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z536,(R Z4115 u124 124),Z536,Z536⟩,⟨(R Z1415 u32 32),(R Z4942 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2235,(R Z5579 u124 124),Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R Z7014 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R Z4310 u86 86),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5068 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R Z5855 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R (R Z7215 u18 18) u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,(R (R Z7237 u18 18) u82 82),(R u1 Z18 1)⟩,⟨Z723,Z4398,Z723,Z723⟩,⟨Z1761,(R Z5113 u124 124),Z1761,Z1761⟩,⟨Z2541,Z6100,Z2541,Z2541⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3701,Z7639,(R (R Z192 u72 72) u84 84)⟩,⟨Z1065,(R Z4750 u72 72),Z1065,Z1065⟩,⟨Z1906,(R Z5255 u84 84),Z1906,Z1906⟩,⟨Z2771,(R Z6668 u118 118),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z437 65),(R Z3978 u72 72),(R Z7806 u118 118),(R u65 Z437 65)⟩,⟨Z1326,(R Z4870 u72 72),Z1326,Z1326⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5405 u86 86),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3009,(R Z6896 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z586,Z4172,Z586,Z586⟩,⟨Z1492,Z4979,Z1492,Z1492⟩,⟨(R Z2319 u47 47),Z5671,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3224 u118 118),(R (R Z7049 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3508,(R (R (R Z7255 u18 18) u82 82) u118 118),Z35⟩,⟨(R (R u79 Z757 79) u95 95),Z4466,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1812,Z5157,Z1812,Z1812⟩,⟨Z2619,(R (R Z6192 u18 18) u82 82),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z237 65),Z3747,(R Z7679 u108 108),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),(R (R Z4772 u72 72) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1930,(R Z5300 u84 84),Z1930,Z1930⟩,⟨(R u127 Z2837 127),Z6727,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4044 u72 72) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1366,(R (R Z4903 u72 72) u124 124),Z1366,Z1366⟩,⟨(R u106 Z2168 106),Z5473,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3074,Z6917,Z3074,Z3074⟩⟩,⟨⟨Z618,(R Z4232 u84 84),Z618,Z618⟩,⟨Z1519,Z5020,Z1519,Z1519⟩,⟨(R u48 Z2350 48),Z5774,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3251 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3561,(R (R Z7282 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4582 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1829 40),(R (R Z5194 u84 84) u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2665,Z6292,Z2665,Z2665⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3799,Z7704,(R (R Z294 u72 72) u86 86)⟩,⟨Z1259,(R (R Z4793 u72 72) u86 86),Z1259,Z1259⟩,⟨Z1957,(R Z5330 u86 86),Z1957,Z1957⟩,⟨Z2912,(R (R Z6760 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z503 106),Z4072,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1393 u95 95),(R Z4925 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2191,Z5551,Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z6992,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,(R Z4277 u86 86),Z676,Z676⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5049 u124 124),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u106 Z2393 106),Z5804,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7189 u18 18) u82 82),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z155,Z3633,(R (R Z7390 u108 108) u118 118),Z155⟩,⟨(R Z966 u84 84),Z4708,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u104 104),(R Z5226 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2707 49),Z6548,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R Z7739 u118 118),(R u79 Z344 79)⟩,⟨Z1291,(R Z4823 u72 72),Z1291,Z1291⟩,⟨(R Z2024 u104 104),(R Z5373 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6835,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4122 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1432 96),(R Z4949 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2240 u108 108),Z5593,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3188,(R Z7028 u108 108),Z3188,Z3188⟩⟩,⟨⟨Z706,Z4318,Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5073 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z5867,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R (R Z7219 u18 18) u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R (R Z7242 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z735 15),Z4404,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1786,(R Z5125 u124 124),Z1786,Z1786⟩,⟨(R u49 Z2546 49),Z6136,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,Z7643,(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),(R Z4754 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1917,(R Z5269 u84 84),Z1917,Z1917⟩,⟨Z2776,(R Z6680 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),(R Z3990 u72 72),(R Z7815 u118 118),(R u65 Z447 65)⟩,⟨(R Z1335 u82 82),(R Z4875 u72 72),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2096,(R (R Z5410 u86 86) u124 124),Z2096,Z2096⟩,⟨Z3018,(R (R Z6904 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z594,(R (R Z4189 u84 84) u86 86),Z594,Z594⟩,⟨(R Z1496 u95 95),(R Z4989 u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2329,(R Z5700 u124 124),Z2329,Z2329⟩,⟨(R Z3228 u118 118),Z7071,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R (R (R Z7260 u18 18) u82 82) u108 108),(R u1 Z40 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4492,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1817,(R Z5163 u124 124),Z1817,Z1817⟩,⟨(R u113 Z2624 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3760,(R Z7685 u118 118),Z247⟩,⟨(R u88 Z1156 88),(R (R Z4778 u72 72) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1934,(R (R Z5305 u84 84) u124 124),Z1934,Z1934⟩,⟨(R u127 Z2847 127),Z6744,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,⟨Z1371,Z4911,Z1371,Z1371⟩,⟨(R u106 Z2172 106),Z5518,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,Z6933,Z3086,Z3086⟩⟩,⟨⟨Z643,(R Z4243 u84 84),Z643,Z643⟩,⟨(R u96 Z1530 96),Z5026,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2362 48),Z5780,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3257 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R (R (R Z7286 u18 18) u82 82) u108 108),(R u65 Z115 65)⟩,⟨Z925,Z4604,Z925,Z925⟩,⟨Z1833,(R (R Z5199 u84 84) u86 86),Z1833,Z1833⟩,⟨Z2670,Z6348,Z2670,Z2670⟩⟩,⟨⟨(R Z298 u86 86),Z3816,(R Z7718 u108 108),(R Z298 u86 86)⟩,⟨Z1265,(R (R Z4798 u72 72) u86 86),Z1265,Z1265⟩,⟨(R Z1972 u104 104),(R Z5337 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2921 49),Z6764,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,⟨Z1398,(R Z4931 u84 84),Z1398,Z1398⟩,⟨Z2203,(R Z5557 u124 124),Z2203,Z2203⟩,⟨(R u127 Z3151 127),Z6998,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R Z4290 u86 86),Z689,Z689⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5056 u124 124),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5814 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R (R Z7193 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R Z7463 u108 108),Z161⟩,⟨Z979,(R (R Z4735 u72 72) u86 86),Z979,Z979⟩,⟨Z1871,(R (R Z5233 u84 84) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6572,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3875,Z7747,(R u40 Z366 40)⟩,⟨Z1298,(R (R Z4836 u72 72) u124 124),Z1298,Z1298⟩,⟨Z2029,(R Z5379 u86 86),Z2029,Z2029⟩,⟨Z2972,(R Z6843 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z556 79),Z4130,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1456,Z4958,Z1456,Z1456⟩,⟨(R u48 Z2249 48),Z5614,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3197,Z7035,Z3197,Z3197⟩⟩,⟨⟨Z710,Z4350,Z710,Z710⟩,⟨(R Z1734 u42 42),(R Z5078 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2528 113),Z5960,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R (R Z7224 u18 18) u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R (R (R Z7246 u18 18) u82 82) u118 118),(R u65 Z26 65)⟩,⟨(R u79 Z743 79),Z4420,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,(R Z5136 u124 124),Z1796,Z1796⟩,⟨(R u113 Z2570 113),Z6156,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3726,(R Z7650 u118 118),(R u1 Z213 1)⟩,⟨Z1085,(R Z4760 u72 72),Z1085,Z1085⟩,⟨Z1922,(R (R Z5275 u84 84) u124 124),Z1922,Z1922⟩,⟨Z2806,(R Z6712 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z455,(R Z4002 u72 72),(R Z7849 u118 118),Z455⟩,⟨(R Z1339 u82 82),(R (R Z4881 u72 72) u124 124),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2110 106),(R (R Z5417 u86 86) u124 124),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3036 63),(R (R Z6908 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z605,(R Z4198 u84 84),Z605,Z605⟩,⟨Z1505,Z4999,Z1505,Z1505⟩,⟨Z2340,Z5758,Z2340,Z2340⟩,⟨(R u63 Z3237 63),Z7118,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R (R Z7266 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u79 Z785 79),Z4510,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1821,Z5178,Z1821,Z1821⟩,⟨(R u113 Z2635 113),(R (R (R Z6225 u18 18) u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3764,(R Z7692 u108 108),Z262⟩,⟨(R u88 Z1162 88),(R (R Z4783 u72 72) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1938 40),(R (R Z5312 u84 84) u124 124),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2855,(R (R Z6751 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u106 Z495 106),(R Z4058 u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1381,Z4916,Z1381,Z1381⟩,⟨(R u106 Z2182 106),Z5529,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3092,(R Z6977 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z648 79),(R Z4252 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1538 96),Z5031,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u106 Z2379 106),Z5787,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3264,(R (R Z7179 u18 18) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u65 Z126 65)⟩,⟨Z940,Z4638,Z940,Z940⟩,⟨(R u40 Z1837 40),(R (R Z5205 u84 84) u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6444 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z3847,(R (R Z7725 u108 108) u118 118),(R u15 Z308 15)⟩,⟨Z1280,(R (R Z4811 u72 72) u124 124),Z1280,Z1280⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5343 u86 86),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2940 113),Z6782,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4100,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1408,(R Z4936 u84 84),Z1408,Z1408⟩,⟨(R Z2215 u47 47),Z5572,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3162 127),(R Z7007 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,(R Z4301 u86 86),Z693,Z693⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5061 u84 84),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5830 u124 124),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3328,(R (R Z7198 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z166,Z3647,Z7577,Z166⟩,⟨(R Z995 u24 24),(R Z4739 u72 72),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1886,(R Z5238 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2745 113),Z6600,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3880,(R Z7762 u108 108),(R u1 Z411 1)⟩,⟨Z1307,(R Z4859 u72 72),Z1307,Z1307⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5384 u86 86),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R Z2988 u42 42),(R Z6851 u108 108),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z569,Z4140,Z569,Z569⟩,⟨Z1478,Z4966,Z1478,Z1478⟩,⟨(R u48 Z2261 48),Z5629,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3203,(R (R Z7040 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z715,(R Z4364 u124 124),Z715,Z715⟩,⟨(R u106 Z1749 106),(R Z5083 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2532 113),(R Z6012 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,(R (R Z7228 u18 18) u82 82),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R (R Z7234 u18 18) u82 82),(R u1 Z8 1)⟩,⟨Z720,Z4374,Z720,Z720⟩,⟨(R u106 Z1755 106),Z5105,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2537 113),(R Z6084 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3690,Z7622,(R Z189 u72 72)⟩,⟨Z1048,(R Z4746 u72 72),Z1048,Z1048⟩,⟨Z1900,(R Z5246 u84 84),Z1900,Z1900⟩,⟨Z2767,Z6628,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z426 1),Z3915,(R Z7787 u108 108),(R u1 Z426 1)⟩,⟨Z1320,(R (R Z4866 u72 72) u124 124),Z1320,Z1320⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5394 u86 86),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2998,Z6880,Z2998,Z2998⟩⟩,⟨⟨Z580,Z4156,Z580,Z580⟩,⟨Z1483,Z4974,Z1483,Z1483⟩,⟨Z2302,Z5664,Z2302,Z2302⟩,⟨Z3216,(R (R Z7045 u18 18) u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R (R (R Z7252 u18 18) u82 82) u108 108),(R u65 Z31 65)⟩,⟨(R u79 Z750 79),Z4452,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,Z5154,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3739,Z7664,(R u65 Z227 65)⟩,⟨Z1141,(R (R (R Z4768 u72 72) u84 84) u86 86),Z1141,Z1141⟩,⟨(R u40 Z1927 40),(R Z5284 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z2824 63),Z6720,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z476,(R Z4028 u72 72),Z476,Z476⟩,⟨Z1362,(R Z4897 u72 72),Z1362,Z1362⟩,⟨(R u106 Z2119 106),Z5464,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3062 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4216 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1510,Z5016,Z1510,Z1510⟩,⟨Z2345,Z5765,Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7127,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3553,(R (R Z7271 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4577,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1826,Z5191,Z1826,Z1826⟩,⟨Z2656,Z6272,Z2656,Z2656⟩⟩,⟨⟨Z272,Z3793,Z7701,Z272⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R (R Z4789 u72 72) u86 86),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z1943,(R Z5324 u86 86),Z1943,Z1943⟩,⟨(R u88 Z2892 88),(R (R Z6756 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z500 106),Z4066,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1389 u95 95),(R Z4922 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2187 106),Z5548,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3097,(R Z6987 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z660 79),(R Z4262 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5045 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,(R Z5794 u124 124),Z2384,Z2384⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7185 u18 18) u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z7349,Z139⟩,⟨Z963,(R Z4688 u124 124),Z963,Z963⟩,⟨Z1860,(R Z5222 u84 84),Z1860,Z1860⟩,⟨Z2700,Z6497,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z340 79),Z3861,Z7733,(R u79 Z340 79)⟩,⟨Z1287,(R Z4818 u72 72),Z1287,Z1287⟩,⟨Z1990,(R Z5354 u86 86),Z1990,Z1990⟩,⟨(R u113 Z2953 113),Z6829,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4116 u124 124),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1421 96),(R Z4943 u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2236 u108 108),(R Z5584 u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3175,Z7015,Z3175,Z3175⟩⟩,⟨⟨Z703,(R Z4312 u86 86),Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z5860 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R (R Z7216 u18 18) u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R (R Z7238 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u15 Z729 15),Z4400,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1765,Z5114,Z1765,Z1765⟩,⟨(R u49 Z2542 49),(R (R Z6104 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3703,Z7640,(R (R Z193 u72 72) u84 84)⟩,⟨Z1069,(R (R Z4751 u72 72) u84 84),Z1069,Z1069⟩,⟨Z1907,(R (R Z5256 u84 84) u124 124),Z1907,Z1907⟩,⟨Z2773,Z6669,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3982 u72 72) u84 84),(R Z7808 u108 108),(R u65 Z440 65)⟩,⟨Z1327,(R Z4871 u72 72),Z1327,Z1327⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5406 u86 86) u124 124),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u106 Z3010 106),(R Z6899 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z588,(R Z4184 u124 124),Z588,Z588⟩,⟨Z1493,Z4982,Z1493,Z1493⟩,⟨Z2326,Z5679,Z2326,Z2326⟩,⟨(R Z3225 u118 118),(R (R Z7050 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3510,(R (R Z7256 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z758,Z4468,Z758,Z758⟩,⟨Z1813,Z5159,Z1813,Z1813⟩,⟨(R u113 Z2621 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3756,(R (R Z7680 u108 108) u118 118),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R (R Z4774 u72 72) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1931,(R (R Z5301 u84 84) u124 124),Z1931,Z1931⟩,⟨(R u127 Z2840 127),Z6728,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4046 u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1367,(R Z4904 u84 84),Z1367,Z1367⟩,⟨(R u106 Z2169 106),(R Z5497 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3079,Z6920,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z621 15),(R Z4234 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,Z5021,Z1520,Z1520⟩,⟨(R u48 Z2351 48),Z5776,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3253 127),(R Z7168 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R (R (R Z7283 u18 18) u82 82) u108 108),(R u1 Z100 1)⟩,⟨Z917,(R Z4584 u124 124),Z917,Z917⟩,⟨(R u40 Z1830 40),(R (R Z5195 u84 84) u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2666,Z6300,Z2666,Z2666⟩⟩,⟨⟨(R Z295 u72 72),Z3810,Z7706,(R Z295 u72 72)⟩,⟨Z1260,(R (R Z4794 u72 72) u86 86),Z1260,Z1260⟩,⟨Z1959,(R Z5331 u86 86),Z1959,Z1959⟩,⟨(R u49 Z2914 49),(R (R Z6761 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u106 Z504 106),Z4074,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1394,(R Z4927 u84 84),Z1394,Z1394⟩,⟨Z2192,Z5553,Z2192,Z2192⟩,⟨(R u63 Z3128 63),Z6995,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z679,(R Z4279 u86 86),Z679,Z679⟩,⟨(R u96 Z1644 96),Z5050,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2394,(R Z5805 u124 124),Z2394,Z2394⟩,⟨Z3317,(R (R Z7190 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3635,Z7412,Z158⟩,⟨(R Z967 u84 84),(R Z4732 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1868 u108 108),(R Z5227 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2712 49),(R Z6552 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,Z7742,(R u79 Z346 79)⟩,⟨Z1292,(R (R Z4824 u72 72) u124 124),Z1292,Z1292⟩,⟨(R Z2025 u104 104),(R Z5374 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,Z6836,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),(R Z4124 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1444 u84 84) u124 124),(R (R Z4950 u86 86) u124 124),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨Z2241,Z5595,Z2241,Z2241⟩,⟨Z3194,(R (R Z7029 u108 108) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z707,Z4322,Z707,Z707⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5074 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),(R Z5868 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R (R Z7221 u18 18) u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R (R (R Z7243 u18 18) u82 82) u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z736 15),(R Z4414 u124 124),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1787,Z5126,Z1787,Z1787⟩,⟨(R u49 Z2547 49),Z6140,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,Z7644,(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),(R Z4755 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1918,(R Z5271 u84 84),Z1918,Z1918⟩,⟨Z2777,(R (R Z6684 u108 108) u118 118),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z449 65),(R Z3994 u72 72),(R Z7817 u118 118),(R u65 Z449 65)⟩,⟨(R Z1336 u82 82),(R Z4877 u72 72),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2102,(R Z5411 u86 86),Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R (R Z6905 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z599,(R (R Z4190 u84 84) u86 86),Z599,Z599⟩,⟨(R Z1497 u95 95),Z4990,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2330,(R Z5707 u124 124),Z2330,Z2330⟩,⟨(R Z3229 u118 118),Z7096,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R (R Z7262 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),Z4496,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1818,Z5164,Z1818,Z1818⟩,⟨(R u113 Z2632 113),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z250,Z3761,(R Z7687 u118 118),Z250⟩,⟨(R u88 Z1158 88),(R (R Z4779 u72 72) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1935 40),(R Z5306 u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2849 127),(R Z6746 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4054 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1375,Z4912,Z1375,Z1375⟩,⟨(R u106 Z2179 106),(R Z5519 u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3087,Z6934,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4246 u84 84) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1532,(R Z5027 u124 124),Z1532,Z1532⟩,⟨(R u48 Z2363 48),(R Z5781 u124 124),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3258 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R (R Z7287 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z926,(R Z4616 u124 124),Z926,Z926⟩,⟨Z1834,(R (R Z5200 u84 84) u86 86),Z1834,Z1834⟩,⟨Z2671,Z6416,Z2671,Z2671⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3823,Z7719,(R (R Z299 u72 72) u86 86)⟩,⟨Z1267,(R Z4799 u72 72),Z1267,Z1267⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5338 u86 86) u124 124),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2926 49),Z6767,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z513 15),Z4088,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1402,(R Z4932 u84 84),Z1402,Z1402⟩,⟨Z2204,Z5558,Z2204,Z2204⟩,⟨(R u127 Z3152 127),(R Z6999 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,(R Z4292 u86 86),Z690,Z690⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5057 u84 84) u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5816 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R (R Z7194 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z163,Z3642,(R Z7474 u108 108),Z163⟩,⟨Z980,(R Z4736 u72 72),Z980,Z980⟩,⟨Z1873,(R Z5234 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2739 113),Z6580,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3876,(R Z7757 u118 118),(R Z374 u24 24)⟩,⟨Z1300,(R Z4839 u72 72),Z1300,Z1300⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z5380 u86 86) u124 124),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2976,Z6845,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),Z4134,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1469,Z4960,Z1469,Z1469⟩,⟨Z2252,(R Z5615 u124 124),Z2252,Z2252⟩,⟨Z3198,(R Z7036 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z711,Z4352,Z711,Z711⟩,⟨Z1735,(R Z5079 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2529 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R (R Z7247 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z4422,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1797,Z5148,Z1797,Z1797⟩,⟨(R u113 Z2575 113),(R Z6164 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z218,Z3729,Z7657,Z218⟩,⟨Z1086,(R Z4763 u72 72),Z1086,Z1086⟩,⟨Z1923,(R Z5276 u84 84),Z1923,Z1923⟩,⟨(R u63 Z2808 63),Z6713,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z459,(R Z4012 u72 72),(R Z7851 u118 118),Z459⟩,⟨(R Z1340 u82 82),(R Z4882 u72 72),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2112 106),Z5421,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3037 63),(R (R Z6909 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z608,(R Z4200 u84 84),Z608,Z608⟩,⟨Z1506,(R Z5000 u124 124),Z1506,Z1506⟩,⟨Z2341,(R Z5759 u124 124),Z2341,Z2341⟩,⟨(R u63 Z3238 63),Z7119,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R (R (R Z7267 u18 18) u82 82) u108 108),(R u65 Z65 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4512,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1822,(R Z5181 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2636 113),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z263,Z3765,Z7694,Z263⟩,⟨Z1167,(R (R Z4784 u72 72) u86 86),Z1167,Z1167⟩,⟨(R u40 Z1939 40),(R Z5313 u86 86),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2859,(R (R Z6752 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z496,(R Z4059 u86 86),Z496,Z496⟩,⟨Z1382,Z4918,Z1382,Z1382⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5530 u124 124),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3093,Z6978,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z656 79),(R Z4254 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1539 96),Z5033,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2380 106),(R Z5788 u124 124),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3265 63),(R (R Z7180 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R (R Z7291 u18 18) u82 82),(R u65 Z127 65)⟩,⟨Z941,Z4640,Z941,Z941⟩,⟨Z1838,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1838,Z1838⟩,⟨(R Z2696 u84 84),Z6448,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3848,(R Z7726 u108 108),(R u15 Z309 15)⟩,⟨Z1282,(R Z4813 u72 72),Z1282,Z1282⟩,⟨Z1977,(R Z5346 u86 86),Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6807,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z529 15),Z4104,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1409,(R Z4938 u86 86),Z1409,Z1409⟩,⟨Z2229,Z5574,Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z7010,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R Z4304 u86 86),Z694,Z694⟩,⟨Z1659,(R Z5063 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2509 49),(R Z5835 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R (R Z7199 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z167,Z3649,(R Z7583 u108 108),Z167⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4741 u72 72),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1893,(R Z5239 u84 84),Z1893,Z1893⟩,⟨(R Z2750 u118 118),Z6608,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R Z7764 u118 118),(R u1 Z414 1)⟩,⟨(R Z1310 u18 18),(R Z4860 u72 72),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u40 Z2040 40),(R Z5385 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2989 u42 42),Z6853,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z573,Z4142,Z573,Z573⟩,⟨Z1479,Z4969,Z1479,Z1479⟩,⟨Z2262,Z5640,Z2262,Z2262⟩,⟨Z3209,(R (R Z7041 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨Z716,Z4366,Z716,Z716⟩,⟨Z1750,(R Z5085 u86 86),Z1750,Z1750⟩,⟨(R u113 Z2533 113),(R (R Z6036 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R (R Z7229 u18 18) u82 82),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40003 ok40003)
